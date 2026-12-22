// Independent verification for CUTS_EXACT_ALL_v1:
// (3a) Exact C(n), D, facts (2), and k <= 4D list for all odd n in [23, 10^6]
// (3b) Independent residual exhaustion and tuple counts per order
// (3c) Independent Landau score-sequence enumeration for odd n = 3..19
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

using I = int64_t;
using U128 = __uint128_t;

// (3a) Exact C(n) for all odd n up to Nmax = 1,000,001 via two-sided sweep over odd products
static vector<int> compute_all_C(int Nmax) {
    // Upper bound on C(n) for n <= 10^6: Hmax = ceil(sqrt(Nmax)) + 2*ceil(sqrt(2*sqrt(Nmax)+1)) + 10
    int R = (int)ceil(sqrt((double)Nmax)) + 2;
    int Hmax = R + 2 * ((int)ceil(sqrt(2.0 * R + 2.0)) + 2) + 10;
    int Q = Nmax + 2 * Hmax + 10;
    int sz = (Q + 1) / 2; // odd p = 2*idx + 1
    const int INF = 1e9;
    vector<int> best_h(sz, INF);
    for (int a = 1; (I)a * a <= Q; a += 2) {
        int b_hi = min(2 * Hmax - a, Q / a);
        for (int b = a; b <= b_hi; b += 2) {
            int p = a * b;
            int h = (a + b) / 2;
            int idx = (p - 1) / 2;
            if (h < best_h[idx]) best_h[idx] = h;
        }
    }
    vector<int> left_c = best_h, right_c = best_h;
    for (int i = 1; i < sz; ++i)
        if (left_c[i - 1] + 1 < left_c[i]) left_c[i] = left_c[i - 1] + 1;
    for (int i = sz - 2; i >= 0; --i)
        if (right_c[i + 1] + 1 < right_c[i]) right_c[i] = right_c[i + 1] + 1;

    vector<int> C_all((Nmax + 1) / 2, INF);
    for (int n = 1; n <= Nmax; n += 2) {
        int idx = (n - 1) / 2;
        C_all[idx] = min(left_c[idx], right_c[idx]);
    }
    return C_all;
}

// (3b) Independent balancing function f(r, A, t)
static I bal_min(I r, I A, I t) {
    if (r == 0) return 0;
    // Floor division for possibly negative A
    I v = A / r;
    I rem = A - v * r;
    if (rem < 0) {
        --v;
        rem += r;
    }
    return t * v + max<I>(0, t - (r - rem));
}

static void run_residual_order(int n, int C, I &grand_total, I &grand_excl) {
    int k = n / 2;
    int D = C - 3;
    I tuples = 0, excl = 0;
    for (int a = 1; a <= 2 * D + 1; ++a) {
        for (int b = 0; b < a; ++b) {
            if (((a - b) & 1) == 0) continue;
            int s = (a - b - 1) / 2;
            int m = n - a - b;
            for (int L0 = a * (a - 1) / 2; L0 <= a * D; ++L0) {
                for (int H0 = b * (b - 1) / 2; H0 <= b * D; ++H0) {
                    ++tuples;
                    I M0 = (I)(a - b) * k - L0 + H0;
                    bool ok = false;
                    for (int q = 0; q <= b && !ok; ++q) {
                        for (int i = 0; i <= 1 && !ok; ++i) {
                            int t = k + i - s - 2 * q;
                            if (t < 0 || t > m) continue;
                            I Z = -(I)s * k + bal_min(a, L0, s + q) + bal_min(b, H0, b - q) - H0 + bal_min(m, M0, t);
                            if (2 * Z < k - D) ok = true;
                        }
                    }
                    if (ok) ++excl;
                }
            }
        }
    }
    grand_total += tuples;
    grand_excl += excl;
    cout << "  n=" << n << " C=" << C << " D=" << D
         << " tuples=" << tuples << " excluded=" << excl << "\n";
}

// (3c) Independent Landau score-sequence enumeration for odd n <= 19
static I l_memo[20][20][400];
static U128 l_dp[20][20];
static int l_n, l_k, l_best;
static I l_seen, l_pruned;

static I l_count(int pos, int prev, int sum) {
    if (pos == l_n) return sum == l_n * l_k ? 1 : 0;
    I &res = l_memo[pos][prev][sum];
    if (res != -1) return res;
    res = 0;
    int lo = max(prev, (pos + 1) * pos / 2 - sum);
    int hi = min(l_n - 1, (l_n * l_k - sum) / (l_n - pos));
    for (int x = lo; x <= hi; ++x) res += l_count(pos + 1, x, sum + x);
    return res;
}

static U128 l_mask(int b) {
    return (((U128)1 << (2 * b + 1)) - 1) << (l_k * l_k - b);
}

static void l_dfs(int pos, int prev, int sum) {
    if (l_best >= 0 && (l_dp[pos][l_k] & l_mask(l_best))) {
        l_pruned += l_count(pos, prev, sum);
        return;
    }
    if (pos == l_n) {
        if (sum == l_n * l_k) {
            ++l_seen;
            int mu = 0;
            while (mu <= l_k / 2 && !(l_dp[pos][l_k] & l_mask(mu))) ++mu;
            if (mu > l_best) l_best = mu;
        }
        return;
    }
    int lo = max(prev, (pos + 1) * pos / 2 - sum);
    int hi = min(l_n - 1, (l_n * l_k - sum) / (l_n - pos));
    for (int x = lo; x <= hi; ++x) {
        if (!l_count(pos + 1, x, sum + x)) continue;
        l_dp[pos + 1][0] = 1;
        int lim = min(l_k, pos + 1);
        for (int j = 1; j <= lim; ++j)
            l_dp[pos + 1][j] = l_dp[pos][j] | (l_dp[pos][j - 1] << x);
        l_dfs(pos + 1, x, sum + x);
    }
}

int main() {
    cout << "=== (3a) Exact C(n), D, facts (2), and k <= 4D for all odd n in [23, 1000001] ===\n";
    const int Nmax = 1000001;
    vector<int> C_all = compute_all_C(Nmax);
    vector<pair<int, int>> residual_list;
    I checked_orders = 0;
    for (int n = 23; n <= Nmax; n += 2) {
        int k = n / 2;
        int C = C_all[(n - 1) / 2];
        int D = C - 3;
        if (D < 0 || k <= 2 * D || 5LL * k - 2LL * D < (I)(D + 1) * (D + 1)) {
            cerr << "FACT (2) FAILED at n=" << n << " C=" << C << " D=" << D << "\n";
            return 1;
        }
        if (((C - 1 - k) & 1) != 0) {
            cerr << "PARITY FAILED at n=" << n << "\n";
            return 2;
        }
        if (k <= 4 * D) residual_list.push_back({n, C});
        ++checked_orders;
    }
    cout << "Checked " << checked_orders << " odd orders in [23, " << Nmax << "]: facts (2) & parity hold for ALL.\n";
    cout << "Residual orders (k <= 4D) [" << residual_list.size() << " total]:";
    for (auto [n, C] : residual_list) cout << " " << n;
    cout << "\n";

    cout << "\n=== (3b) Independent residual exhaustion ===\n";
    I grand_total = 0, grand_excl = 0;
    for (auto [n, C] : residual_list) run_residual_order(n, C, grand_total, grand_excl);
    cout << "Total summaries=" << grand_total << ", strict exclusions=" << grand_excl << "\n";
    if (grand_total != 106845 || grand_excl != 106845) {
        cerr << "RESIDUAL MISMATCH\n";
        return 3;
    }

    cout << "\n=== (3c) Independent Landau score-sequence enumeration for odd n = 3..19 ===\n";
    for (l_n = 3; l_n <= 19; l_n += 2) {
        l_k = l_n / 2;
        for (int i = 0; i <= l_n; ++i)
            for (int j = 0; j <= l_n; ++j)
                for (int s = 0; s <= l_n * l_n; ++s) l_memo[i][j][s] = -1;
        for (int i = 0; i <= l_n; ++i)
            for (int j = 0; j <= l_k; ++j) l_dp[i][j] = 0;
        l_dp[0][0] = 1;
        l_best = -1;
        l_seen = l_pruned = 0;
        I total = l_count(0, 0, 0);
        l_dfs(0, 0, 0);
        int B_exact = l_k * (l_k + 1) / 2 - l_best;
        int C = C_all[(l_n - 1) / 2];
        int B_formula = (l_k * l_k + C - 1) / 2;
        if (l_seen + l_pruned != total || B_exact != B_formula) {
            cerr << "SMALL ORDER MISMATCH at n=" << l_n << "\n";
            return 4;
        }
        cout << "  n=" << l_n << " total=" << total << " seen=" << l_seen
             << " mu=" << l_best << " B=" << B_exact << " formula=" << B_formula << " MATCH\n";
    }
    cout << "\nALL C++ INDEPENDENT CHECKS (3a, 3b, 3c) PASSED.\n";
    return 0;
}
