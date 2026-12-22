#include <cmath>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <limits>

using i64 = long long;
using i128 = __int128_t;

// Exact direct minimum of E(k) = min_{s,t>=0} s^2 + t + |N - (2s+1)(2t+1)|/2
static i64 exact_E(i64 k) {
    i64 N = 2 * k + 1;
    i64 best = k; // s=0, t=0 gives F(0,0) = k
    // Scan s = 0, 1, ... while exact lower bound s^2 + (N/(2s+1) - 1)/2 <= best
    // Even simpler: scan all s with s^2 <= best (guaranteed exact, no pruning assumptions!)
    // Actually for k <= 300000, best ~ 3 kappa^2 ~ 5000, so sqrt(best) ~ 72 — tiny!
    for (i64 s = 0; s * s <= best; ++s) {
        i64 d = 2 * s + 1;
        // Optimal t minimizes t + |N - d(2t+1)|/2 = (e-1)/2 + |N - de|/2 over odd e >= 1
        // Since d >= 1, slope in e is (1 - d)/2 <= 0 for e < N/d and (1 + d)/2 > 0 for e > N/d,
        // so the exact minimum over odd e >= 1 is achieved at one of the two odd integers bracketing N/d (clamped >= 1).
        i64 q = N / d;
        i64 e_lo = (q % 2 == 1) ? q : (q - 1);
        if (e_lo < 1) e_lo = 1;
        i64 e_hi = e_lo + 2;
        for (i64 e : {e_lo, e_hi}) {
            i64 t = (e - 1) / 2;
            i64 diff = N - d * e;
            if (diff < 0) diff = -diff;
            i64 val = s * s + t + diff / 2;
            if (val < best) best = val;
        }
    }
    return best;
}

int main() {
    const i64 KMAX = 300000;
    i64 fail_t2 = 0, fail_t3 = 0;
    long double min_R = 1e30L;
    i64 argmin_R = -1;
    long double min_kR = 1e30L;
    i64 argmin_kR = -1;
    long double min_margin_t2 = 1e30L;
    long double min_margin_t3 = 1e30L;

    // Cross-check exact_E against pure brute-force double loop for k = 1..500
    i64 brute_mismatch = 0;
    for (i64 k = 1; k <= 500; ++k) {
        i64 N = 2 * k + 1;
        i64 bf = k;
        for (i64 s = 0; s * s <= bf; ++s) {
            for (i64 t = 0; s * s + t <= bf; ++t) {
                i64 diff = N - (2 * s + 1) * (2 * t + 1);
                if (diff < 0) diff = -diff;
                i64 val = s * s + t + diff / 2;
                if (val < bf) bf = val;
            }
        }
        if (bf != exact_E(k)) ++brute_mismatch;
    }

    for (i64 k = 1; k <= KMAX; ++k) {
        i64 E = exact_E(k);
        long double kappa = cbrtl((long double)k / 4.0L);
        long double R = (long double)E - (3.0L * kappa * kappa - kappa);
        if (R < min_R) { min_R = R; argmin_R = k; }

        // Theorem 2(i) margin
        long double rhs_t2 = -1.0L / 3.0L - 1.0L / (18.0L * kappa + 6.0L) + 1.0L / (4.0L * kappa + 4.0L);
        long double bound_t2 = (rhs_t2 < -0.25L) ? rhs_t2 : -0.25L;
        if (R <= -1.0L / 3.0L || R < bound_t2 - 1e-13L) ++fail_t2;
        if (R - bound_t2 < min_margin_t2) min_margin_t2 = R - bound_t2;

        if (k >= 108) {
            long double lhs_t3 = kappa * (R + 1.0L / 3.0L);
            if (lhs_t3 < min_kR) { min_kR = lhs_t3; argmin_kR = k; }
            long double rhs_t3 = 13.0L / 54.0L - 1.0L / (432.0L * (kappa - 1.0L)) - 1.0L / (4.0L * (kappa + 1.0L));
            if (lhs_t3 < rhs_t3 - 1e-12L) ++fail_t3;
            if (lhs_t3 - rhs_t3 < min_margin_t3) min_margin_t3 = lhs_t3 - rhs_t3;
        }
    }

    printf("brute_mismatch (k=1..500): %lld\n", brute_mismatch);
    printf("kscan 1..%lld: fail_t2=%lld, min_R=%.12Lf at k=%lld, min_margin_t2=%.12Le\n",
           KMAX, fail_t2, min_R, argmin_R, min_margin_t2);
    printf("kscan 108..%lld: fail_t3=%lld, min_kappa*(R+1/3)=%.12Lf at k=%lld, min_margin_t3=%.12Le\n",
           KMAX, fail_t3, min_kR, argmin_kR, min_margin_t3);
    return (brute_mismatch == 0 && fail_t2 == 0 && fail_t3 == 0) ? 0 : 1;
}
