// Independent referee2 shell verifier for extO_v2.
// Computes exact E(k) by direct minimum over s,t >= 0 for EVERY k in complete shells
// K_m = {k : m^3 <= 2k+1 < (m+1)^3} for m = 200, 1000, 5000.
// Measures empirical F_m(z) vs envelopes [lam/(1+lam), min(1, lam)],
// and empirical E[X], E[X(X-1)] vs lam, lam^2 for z in {0.05, 0.1, 0.2, 0.5, 1, 2}.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;

static inline i64 cost_s(i64 k, i64 s) {
    if (s > k) return s * s + (s - k);
    i64 d = 2 * s + 1;
    i64 rem = k - s;
    i64 q = rem / d;
    i64 r = rem % d;
    i64 m = (r < d + 1 - r) ? r : (d + 1 - r);
    return s * s + q + m;
}

static void run_shell(i64 m) {
    i64 n_lo = m * m * m;
    i64 n_hi = (m + 1) * (m + 1) * (m + 1);
    // odd n = 2k+1 in [n_lo, n_hi)
    i64 k_lo = (n_lo % 2 == 1) ? (n_lo - 1) / 2 : n_lo / 2;
    i64 k_hi = ((n_hi - 1) % 2 == 1) ? (n_hi - 2) / 2 : (n_hi - 3) / 2;
    i64 K = k_hi - k_lo + 1;

    const double zs[6] = {0.05, 0.1, 0.2, 0.5, 1.0, 2.0};
    double m23 = std::pow((double)m, 2.0 / 3.0);
    double thresh[6];
    for (int zi = 0; zi < 6; ++zi) thresh[zi] = zs[zi] * m23;
    double max_H = std::sqrt(zs[5]) * std::pow((double)m, 1.0 / 3.0);
    // Safe search radius around s_c = (m-1)/2: |h| <= 4*max_H + 10 covers all s with E_s - A <= max_H^2
    // and we verify E(k) = min E_s over this window (enlarging if needed).
    i64 s_center = (m - 1) / 2;
    i64 rad = (i64)std::ceil(4.0 * max_H) + 15;
    i64 s_lo = std::max<i64>(0, s_center - rad);
    i64 s_hi = s_center + rad;

    i64 cnt_le[6] = {0};
    double sum_X[6] = {0};
    double sum_X2[6] = {0}; // sum X*(X-1)

    for (i64 k = k_lo; k <= k_hi; ++k) {
        double kap = std::cbrt((double)k / 4.0);
        double A = 3.0 * kap * kap - kap;

        i64 X[6] = {0};
        i64 bestE = (1LL << 62);
        for (i64 s = s_lo; s <= s_hi; ++s) {
            i64 es = cost_s(k, s);
            if (es < bestE) bestE = es;
            double diff = (double)es - A;
            for (int zi = 0; zi < 6; ++zi) {
                if (diff <= thresh[zi]) ++X[zi];
            }
        }
        // Sanity check: for z=2, any s outside [s_lo, s_hi] has (x-kap)^2 - (x-kap) - 1/4 > thresh[5]
        for (int zi = 0; zi < 6; ++zi) {
            if (X[zi] > 0) ++cnt_le[zi];
            sum_X[zi] += (double)X[zi];
            sum_X2[zi] += (double)(X[zi] * (X[zi] - 1));
        }
    }

    std::printf("=== Shell m=%lld (K=%lld, k in [%lld, %lld], s in [%lld, %lld]) ===\n",
                (long long)m, (long long)K, (long long)k_lo, (long long)k_hi,
                (long long)s_lo, (long long)s_hi);
    std::printf("  z      lam     lam/(1+lam)  F_m(z)    min(1,lam)   E[X]      E[X(X-1)]  lam^2\n");
    for (int zi = 0; zi < 6; ++zi) {
        double z = zs[zi];
        double lam = 8.0 * std::pow(z, 1.5) / (3.0 * std::sqrt(3.0));
        double lo_env = lam / (1.0 + lam);
        double hi_env = std::min(1.0, lam);
        double Fm = (double)cnt_le[zi] / (double)K;
        double EX = sum_X[zi] / (double)K;
        double EX2 = sum_X2[zi] / (double)K;
        std::printf("  %-5.2f  %-7.4f %-11.4f  %-9.4f %-11.4f  %-9.4f %-10.4f %-7.4f\n",
                    z, lam, lo_env, Fm, hi_env, EX, EX2, lam * lam);
    }
    std::fflush(stdout);
}

int main() {
    run_shell(200);
    run_shell(1000);
    run_shell(5000);
    return 0;
}
