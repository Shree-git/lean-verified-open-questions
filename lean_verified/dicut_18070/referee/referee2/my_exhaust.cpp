// Independent referee2 summary exhaustion for 2 <= k <= 100, written from PROOF.md Section 7.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using i64 = int64_t;

static i64 exact_E(i64 k) {
    i64 best = (1LL << 60);
    for (i64 s = 0; s * s <= k + 1; ++s) {
        i64 rem = k - s;
        i64 d = 2 * s + 1;
        i64 q = rem / d;
        i64 r = rem % d;
        if (r < 0) { r += d; --q; }
        // Check t = q and t = q + 1 (and t = 0 if q < 0)
        for (i64 t : {std::max<i64>(0, q), std::max<i64>(0, q + 1)}) {
            i64 val = s * s + t + std::llabs(k - 2 * s * t - s - t);
            if (val < best) best = val;
        }
    }
    return best;
}

static i64 floor_div(i64 num, i64 den) {
    // den > 0
    i64 q = num / den;
    i64 r = num % den;
    if (r < 0) --q;
    return q;
}

// Upper bound on sum of t smallest of r integers summing to A
static i64 bound_smallest(i64 r, i64 A, i64 t) {
    if (t == 0) return 0;
    i64 v = floor_div(A, r);
    i64 u = A - r * v; // 0 <= u < r
    i64 extra = t - r + u;
    return t * v + (extra > 0 ? extra : 0);
}

int main(int argc, char** argv) {
    i64 klo = (argc > 1) ? std::atoll(argv[1]) : 2;
    i64 khi = (argc > 2) ? std::atoll(argv[2]) : 100;

    i64 total_left = 0;
    i64 precond_fails = 0;
    i64 global_max_h = 0;

    for (i64 k = klo; k <= khi; ++k) {
        i64 n = 2 * k + 1;
        i64 E = exact_E(k);
        i64 D = E - 2;
        if (D < 0 || k < 2 * D + 1) {
            std::printf("k=%lld D=%lld PRECOND_FAIL\n", (long long)k, (long long)D);
            ++precond_fails;
            continue;
        }
        i64 tuples = 0, left = 0, max_h_used = 0;
        for (i64 a = 1; a <= 2 * D + 1; ++a) {
            for (i64 b = 0; b < a; ++b) {
                if (((a - b) & 1) == 0) continue;
                i64 s = (a - b - 1) / 2;
                i64 m = n - a - b;
                // Compute largest H >= 0 such that Lemma B holds for all 1 <= h <= H
                i64 H = 0;
                if (b == 0 || k >= s + 2 * b) {
                    for (i64 h = 1; ; ++h) {
                        i64 Dh = D + h * h + h;
                        if (!(k > D + Dh)) break;
                        if (b == 0 && !((k - s) * (k - Dh) > (s + 1) * k)) break;
                        H = h;
                    }
                }
                i64 L0_min = a * (a - 1) / 2, L0_max = a * D;
                i64 H0_min = b * (b - 1) / 2, H0_max = b * D;
                for (i64 L0 = L0_min; L0 <= L0_max; ++L0) {
                    for (i64 H0 = H0_min; H0 <= H0_max; ++H0) {
                        ++tuples;
                        i64 M0 = (a - b) * k - L0 + H0;
                        bool excluded = false;
                        for (i64 h = 0; h <= H && !excluded; ++h) {
                            i64 Dh = D + h * h + h;
                            i64 rhs = k - Dh;
                            i64 sizes[2] = {k - h, k + 1 + h};
                            for (int si = 0; si < 2 && !excluded; ++si) {
                                i64 x = sizes[si];
                                for (i64 q = 0; q <= b && !excluded; ++q) {
                                    i64 lcnt = s + q;
                                    i64 c = x - s - 2 * q;
                                    if (lcnt > a || c < 0 || c > m) continue;
                                    i64 Z = -s * k
                                            + bound_smallest(a, L0, lcnt)
                                            + bound_smallest(b, H0, b - q) - H0
                                            + bound_smallest(m, M0, c);
                                    if (2 * Z < rhs) {
                                        excluded = true;
                                        if (h > max_h_used) max_h_used = h;
                                    }
                                }
                            }
                        }
                        if (!excluded) ++left;
                    }
                }
            }
        }
        total_left += left;
        if (max_h_used > global_max_h) global_max_h = max_h_used;
        if (k <= 10 || k % 10 == 0 || left > 0) {
            std::printf("k=%lld D=%lld tuples=%lld left=%lld maxh=%lld\n",
                        (long long)k, (long long)D, (long long)tuples,
                        (long long)left, (long long)max_h_used);
        }
    }
    std::printf("SUMMARY k=%lld..%lld precond_fails=%lld total_left=%lld global_max_h=%lld\n",
                (long long)klo, (long long)khi, (long long)precond_fails,
                (long long)total_left, (long long)global_max_h);
    return (precond_fails == 0 && total_left == 0) ? 0 : 1;
}
