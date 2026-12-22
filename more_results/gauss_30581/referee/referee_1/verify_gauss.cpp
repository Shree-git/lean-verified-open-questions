#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <numeric>
#include <vector>

using i64 = long long;

// Exact representation of an element of Z[zeta_n] in the standard power basis
// {zeta_n^r : 0 <= r < phi(n)}, reduced modulo Phi_n(X) (computed explicitly
// from first principles via Phi_n(X) = (X^n - 1) / prod_{d|n, d<n} Phi_d(X)).
// Completely independent of CRT-fibre reduction!
struct CycloField {
    int n;
    int phi;
    std::vector<i64> poly; // monic Phi_n of degree phi (size phi+1)
    // Precomputed reduced basis vectors: power_red[r] = zeta_n^r in basis 0..phi-1
    std::vector<std::vector<i64>> power_red;

    static std::vector<i64> poly_div(std::vector<i64> a, const std::vector<i64>& b) {
        int da = (int)a.size() - 1;
        int db = (int)b.size() - 1;
        assert(b[db] == 1);
        std::vector<i64> q(std::max(0, da - db + 1), 0);
        for (int i = da; i >= db; --i) {
            i64 c = a[i];
            if (c == 0) continue;
            q[i - db] = c;
            for (int j = 0; j <= db; ++j) a[i - db + j] -= c * b[j];
        }
        for (i64 v : a) assert(v == 0);
        return q;
    }

    explicit CycloField(int n_) : n(n_) {
        std::vector<int> divs;
        for (int d = 1; d * d <= n; ++d) {
            if (n % d == 0) {
                divs.push_back(d);
                if (d * d != n) divs.push_back(n / d);
            }
        }
        std::sort(divs.begin(), divs.end());
        std::vector<std::vector<i64>> phis(divs.size());
        for (size_t idx = 0; idx < divs.size(); ++idx) {
            int d = divs[idx];
            std::vector<i64> p(d + 1, 0);
            p[0] = -1;
            p[d] = 1;
            for (size_t j = 0; j < idx; ++j) {
                if (d % divs[j] == 0) p = poly_div(p, phis[j]);
            }
            phis[idx] = std::move(p);
        }
        poly = phis.back();
        phi = (int)poly.size() - 1;
        power_red.assign(n, std::vector<i64>(phi, 0));
        for (int r = 0; r < phi; ++r) power_red[r][r] = 1;
        for (int r = phi; r < n; ++r) {
            // zeta^r = zeta * zeta^{r-1}
            std::vector<i64> v(phi + 1, 0);
            for (int j = 0; j < phi; ++j) v[j + 1] = power_red[r - 1][j];
            i64 top = v[phi];
            if (top != 0) {
                for (int j = 0; j < phi; ++j) v[j] -= top * poly[j];
            }
            v.resize(phi);
            power_red[r] = std::move(v);
        }
    }

    bool is_zero_hist(const std::vector<i64>& hist) const {
        assert((int)hist.size() == n);
        std::vector<i64> acc(phi, 0);
        for (int r = 0; r < n; ++r) {
            i64 c = hist[r];
            if (c == 0) continue;
            const auto& pr = power_red[r];
            for (int j = 0; j < phi; ++j) acc[j] += c * pr[j];
        }
        for (i64 x : acc) if (x != 0) return false;
        return true;
    }
};

// Fast exact zero test via prime-power CRT fibre reduction (cross-checked against CycloField!)
struct FastCyclo {
    int n;
    struct Factor { int p, pe, h; };
    std::vector<Factor> fac;
    std::vector<int> stride;
    std::vector<int> basis_idx; // indices surviving after subtracting last fibre entry

    explicit FastCyclo(int n_) : n(n_) {
        int t = n;
        for (int p = 2; p * p <= t; ++p) {
            if (t % p == 0) {
                int pe = 1;
                while (t % p == 0) { t /= p; pe *= p; }
                fac.push_back({p, pe, pe / p});
            }
        }
        if (t > 1) fac.push_back({t, t, 1});
    }

    // Exact test whether sum_{r=0}^{n-1} hist[r] * zeta_n^r == 0
    // Uses CRT decomposition Z/nZ -> prod Z/p^e Z and reduces each prime-power fibre!
    bool is_zero_hist(const std::vector<i64>& hist) const {
        if (n == 1) return hist[0] == 0;
        // Build multi-dimensional array of size prod p^e
        int k = (int)fac.size();
        // Map r in [0, n) to CRT coords: since we want sum hist[r] zeta_n^r,
        // write 1/n = sum c_i / p_i^{e_i} mod 1, so zeta_n^r = prod zeta_{p_i^{e_i}}^{c_i r}.
        // Since c_i is a unit mod p_i^{e_i}, the map r -> (c_i r mod p_i^{e_i}) is a bijection!
        std::vector<int> mult(k);
        for (int i = 0; i < k; ++i) {
            int pe = fac[i].pe;
            int m = n / pe;
            // find c_i such that c_i * m == 1 mod pe
            int c = 1;
            while ((1LL * c * m) % pe != 1 % pe) ++c;
            mult[i] = c;
        }
        std::vector<i64> arr(n, 0);
        for (int r = 0; r < n; ++r) {
            if (hist[r] == 0) continue;
            int idx = 0;
            for (int i = 0; i < k; ++i) {
                int coord = (int)((1LL * r * mult[i]) % fac[i].pe);
                idx = idx * fac[i].pe + coord;
            }
            arr[idx] += hist[r];
        }
        // Reduce along each prime-power dimension: for each residue mod h, subtract the
        // (p-1)-th lift from lifts 0..p-2, then zero out the (p-1)-th lift.
        int post = 1;
        for (int i = k - 1; i >= 0; --i) {
            int p = fac[i].p, pe = fac[i].pe, h = fac[i].h;
            int block = pe * post;
            int pre = n / block;
            for (int a = 0; a < pre; ++a) {
                int base = a * block;
                for (int r = 0; r < h; ++r) {
                    for (int b = 0; b < post; ++b) {
                        i64 last = arr[base + ((p - 1) * h + r) * post + b];
                        if (last != 0) {
                            for (int l = 0; l < p - 1; ++l) {
                                arr[base + (l * h + r) * post + b] -= last;
                            }
                            arr[base + ((p - 1) * h + r) * post + b] = 0;
                        }
                    }
                }
            }
            post *= pe;
        }
        for (i64 v : arr) if (v != 0) return false;
        return true;
    }
};

static int T_of_W(int W, int b) {
    int a = 0, t = W;
    while (t % 2 == 0) { t /= 2; ++a; }
    if ((a == 1 && (b & 1)) || (a >= 2 && !(b & 1))) return W / 2;
    return W;
}

static int centre_d(int W, int u, int b) {
    int a = 0, n = W;
    while (n % 2 == 0) { n /= 2; ++a; }
    for (int d = 1; d < W; d += 2) {
        if ((((1LL * u * d + b) % W) + W) % W == W / 2) return d;
    }
    assert(false);
    return -1;
}

static i64 mod_pos(i64 x, i64 m) {
    i64 r = x % m;
    return r < 0 ? r + m : r;
}

// Test Assertion A for given (W, P, u, b) over starts A in [-W, W-1] (includes negative integers!)
// and lengths L in [0, P * T(W)] (includes empty interval L=0!).
static i64 test_A(int W, int P, int u, int b, bool use_poly_check) {
    assert(std::gcd(W, P) == 1);
    assert(std::gcd(u, W) == 1);
    int N = W * P;
    int TW = T_of_W(W, b);
    int period = P * TW;
    FastCyclo fc(N);
    std::unique_ptr<CycloField> cf;
    if (use_poly_check) cf = std::make_unique<CycloField>(N);

    // Precompute exponent e(k) in [0, N) for k mod N:
    // theta^k * e(Q(k)/W) = zeta_N^{W*k + P*(u k^2 + b k)}
    std::vector<int> exp_mod(N);
    for (int k = 0; k < N; ++k) {
        i64 q = (1LL * u * k % W * k + 1LL * b * k) % W;
        exp_mod[k] = (int)mod_pos(1LL * W * k + 1LL * P * q, N);
    }

    i64 mismatches = 0;
    // Test starts from -W to W-1 (covers negative intervals and all starts mod W)
    for (int A = -W; A < W; ++A) {
        std::vector<i64> hist(N, 0);
        // L = 0 (empty interval)
        bool z0 = fc.is_zero_hist(hist);
        if (!z0) ++mismatches;
        for (int L = 1; L <= period; ++L) {
            int k = A + L - 1;
            int e = exp_mod[(int)mod_pos(k, N)];
            hist[e] += 1;
            bool pred = (L % period == 0);
            // Fast double-precision prefilter ONLY to skip obvious nonzeros? NO!
            // Prompt requires exact arithmetic, no floats for a zero test.
            // We do 100% exact check on every single (A, L)!
            // Actually for N=900, 2*W*period is big; let's check every L using exact incremental hash?
            // Even better: for moderate W, full exact FastCyclo on every (A, L) takes milliseconds!
            bool z = fc.is_zero_hist(hist);
            if (cf && L <= 30 && A == -1) assert(z == cf->is_zero_hist(hist));
            if (z != pred) {
                ++mismatches;
                printf("MISMATCH A: W=%d P=%d u=%d b=%d A=%d L=%d z=%d pred=%d\n",
                       W, P, u, b, A, L, (int)z, (int)pred);
            }
        }
    }
    return mismatches;
}

// Fast exact incremental coordinate table for large W (e.g. W=225, 450, 900):
// Precompute the exact integer reduced vector for each exponent r in [0, N),
// and maintain the exact sum vector incrementally in O(phi(N)) per step!
// Zero floats, 100% exact!
static i64 test_A_incremental(int W, int P, int u, int b, int num_starts) {
    assert(std::gcd(W, P) == 1);
    assert(std::gcd(u, W) == 1);
    int N = W * P;
    int TW = T_of_W(W, b);
    int period = P * TW;
    CycloField cf(N);

    std::vector<int> exp_mod(N);
    for (int k = 0; k < N; ++k) {
        i64 q = (1LL * u * k % W * k + 1LL * b * k) % W;
        exp_mod[k] = (int)mod_pos(1LL * W * k + 1LL * P * q, N);
    }

    i64 mismatches = 0;
    for (int sidx = 0; sidx < num_starts; ++sidx) {
        int A = -W + sidx; // starts negative!
        std::vector<i64> acc(cf.phi, 0);
        int nz = 0;
        for (int L = 1; L <= period; ++L) {
            int k = A + L - 1;
            const auto& v = cf.power_red[exp_mod[(int)mod_pos(k, N)]];
            for (int j = 0; j < cf.phi; ++j) {
                i64 prev = acc[j];
                i64 cur = prev + v[j];
                acc[j] = cur;
                if (prev == 0 && cur != 0) ++nz;
                else if (prev != 0 && cur == 0) --nz;
            }
            bool z = (nz == 0);
            bool pred = (L % period == 0);
            if (z != pred) {
                ++mismatches;
                printf("MISMATCH A_inc: W=%d P=%d u=%d b=%d A=%d L=%d z=%d pred=%d\n",
                       W, P, u, b, A, L, (int)z, (int)pred);
            }
        }
    }
    return mismatches;
}

static i64 test_B_incremental(int W, int u, int b, int num_starts) {
    int d = centre_d(W, u, b);
    CycloField cf(W);
    std::vector<int> exp_mod(W);
    for (int k = 0; k < W; ++k) {
        exp_mod[k] = (int)mod_pos(1LL * u * k * k + 1LL * b * k, W);
    }

    i64 mismatches = 0;
    for (int sidx = 0; sidx < num_starts; ++sidx) {
        int A = -W + sidx;
        std::vector<i64> acc(cf.phi, 0);
        int nz = 0;
        for (int L = 1; L <= W; ++L) {
            int B = A + L - 1;
            int D = A + B;
            const auto& v = cf.power_red[exp_mod[(int)mod_pos(B, W)]];
            for (int j = 0; j < cf.phi; ++j) {
                i64 prev = acc[j];
                i64 cur = prev + v[j];
                acc[j] = cur;
                if (prev == 0 && cur != 0) ++nz;
                else if (prev != 0 && cur == 0) --nz;
            }
            bool z = (nz == 0);
            bool pred = (L % W == 0) || (mod_pos(D - d, W) == 0);
            if (z != pred) {
                ++mismatches;
                printf("MISMATCH B_inc: W=%d u=%d b=%d d=%d A=%d L=%d z=%d pred=%d\n",
                       W, u, b, d, A, L, (int)z, (int)pred);
            }
        }
    }
    return mismatches;
}

// Intermediate lemma check:
// For one-prime box lemma (7) of B: test all (N=p^e, j in 1..p-1, a0 even, b0 odd)
// for p^e in {9, 25, 27, 49}, verifying directly that if U(t) is supported on a single
// residue class c mod p, then either 2N | a0, or (p | a0 and b0 == +-1 mod 2N)!
static i64 test_box_lemma_7() {
    i64 mismatches = 0;
    for (auto [p, e] : std::vector<std::pair<int,int>>{{3,2},{3,3},{5,2},{7,2}}) {
        int N = 1;
        for (int i = 0; i < e; ++i) N *= p;
        int h = N / p;
        int twoN = 2 * N;
        for (int j = 1; j < p; ++j) {
            int l = 2 * j * h;
            std::vector<int> B(twoN, 0);
            for (int t = 0; t < twoN; ++t) {
                int in0 = (t < l) ? 1 : 0;
                int in1 = (((t + N) % twoN) < l) ? 1 : 0;
                B[t] = in0 - in1;
            }
            for (int a0 = 0; a0 < twoN; a0 += 2) {
                for (int b0 = 1; b0 < twoN; b0 += 2) {
                    int distinct_res = 0;
                    int seen[16] = {0};
                    for (int t = 0; t < twoN; ++t) {
                        int U = B[t] - B[(t + a0) % twoN] - B[(t + b0) % twoN] + B[(t + a0 + b0) % twoN];
                        if (U != 0) {
                            int r = t % p;
                            if (!seen[r]) { seen[r] = 1; ++distinct_res; }
                            if (distinct_res > 1) break;
                        }
                    }
                    if (distinct_res <= 1) {
                        bool cond = (a0 == 0) || ((a0 % p == 0) && (b0 == 1 || b0 == twoN - 1));
                        if (!cond) {
                            ++mismatches;
                            printf("MISMATCH BoxLemma7: N=%d j=%d a0=%d b0=%d distinct=%d\n",
                                   N, j, a0, b0, distinct_res);
                        }
                    }
                }
            }
        }
    }
    return mismatches;
}

int main() {
    i64 total_mm = 0;

    // 1. Assertion A: base cases W=1,2,4,8,16 (both parities of b), W=9,18,27,36, P=3,4,5
    std::vector<std::tuple<int,int,int,int>> cases_A = {
        {1, 3, 1, 0}, {1, 4, 1, 0}, {1, 5, 1, 0},
        {2, 3, 1, 0}, {2, 3, 1, 1}, {2, 5, 1, 0}, {2, 5, 1, 1},
        {4, 3, 1, 0}, {4, 3, 1, 1}, {4, 3, 3, 1}, {4, 5, 1, 0}, {4, 5, 1, 1},
        {8, 3, 1, 0}, {8, 3, 1, 1}, {8, 3, 3, 2}, {8, 5, 1, 0}, {8, 5, 5, 1},
        {16, 3, 1, 0}, {16, 3, 1, 1},
        {9, 4, 1, 0}, {9, 4, 2, 1}, {9, 5, 1, 0}, {9, 5, 2, 3},
        {18, 5, 1, 0}, {18, 5, 1, 1}, {18, 5, 5, 3},
        {27, 4, 1, 0}, {27, 5, 2, 1},
        {36, 5, 1, 0}, {36, 5, 1, 1},
        {25, 3, 1, 0}, {25, 4, 2, 1},
    };
    for (auto [W, P, u, b] : cases_A) {
        total_mm += test_A(W, P, u, b, W * P <= 60);
    }
    printf("Assertion A (base/small, %zu tuples, all starts -W..W-1, all L=0..P*T(W)): mismatches=%lld\n",
           cases_A.size(), total_mm);

    // 2. Assertion A at W=225 (two repeated odd primes 3^2 * 5^2), P=4, all 225 starts!
    i64 mm_225 = test_A_incremental(225, 4, 1, 0, 225);
    mm_225 += test_A_incremental(225, 4, 7, 3, 50);
    printf("Assertion A (W=225=3^2*5^2, P=4, 275 starts x 900 lengths, exact Phi_900): mismatches=%lld\n", mm_225);
    total_mm += mm_225;

    // 3. Assertion B: powers of 2, one repeated odd prime, two repeated odd primes (W=450, 900)
    i64 mm_B = 0;
    std::vector<std::tuple<int,int,int,int>> cases_B = {
        {2, 2, 1, 2}, {4, 1, 1, 4}, {4, 3, 1, 4}, {8, 1, 1, 8}, {8, 3, 5, 8}, {16, 1, 1, 16},
        {18, 2, 1, 18}, {18, 4, 3, 18}, {36, 1, 1, 36}, {36, 5, 3, 36}, {72, 1, 1, 72},
        {50, 2, 1, 50}, {100, 1, 1, 100}, {150, 2, 1, 150}, {300, 1, 1, 300},
        {450, 2, 1, 450}, {900, 1, 1, 900},
    };
    for (auto [W, u, b, ns] : cases_B) {
        mm_B += test_B_incremental(W, u, b, ns);
    }
    printf("Assertion B (%zu moduli up to W=450=2*3^2*5^2 and W=900=4*3^2*5^2, all starts mod W, exact Phi_W): mismatches=%lld\n",
           cases_B.size(), mm_B);
    total_mm += mm_B;

    // 4. Intermediate lemma: exhaustive test of one-prime box lemma (7) for N in {9, 25, 27, 49}
    i64 mm_box = test_box_lemma_7();
    printf("Intermediate Lemma (one-prime box lemma (7), N in {9,25,27,49}, exhaustive): mismatches=%lld\n", mm_box);
    total_mm += mm_box;

    return total_mm == 0 ? 0 : 1;
}
