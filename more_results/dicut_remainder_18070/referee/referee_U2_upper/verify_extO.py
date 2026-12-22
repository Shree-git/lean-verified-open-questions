#!/usr/bin/env python3
"""Independent referee2 verification for extO_v1 (R(k) = O(k^{1/4})).
1. Symbolically verifies all identities in PROOF.md via SymPy.
2. Computes exact E(k) directly from the definition and tests the stated bound
   R(k) <= 48(c/q)^(2/3) + 2c(||3qc|| + 108(q/c)^(1/3)) across edge cases
   (including right at c = 64, k = 131072) and adversarial larger k.
"""
import math
import sympy as sp
import mpmath as mp

mp.mp.dps = 50

# --- 1. Symbolic verification of identities ---
c_s, y_s, L_s, k_s, x_s, kap_s = sp.symbols("c y L k x kappa", positive=True)
sc_s = (c_s - 1) / 2
def F_sym(s):
    return c_s**3 / (2 * (2 * s + 1)) - sp.Rational(1, 2) - 2 * s**2

id1 = sp.simplify(F_sym(sc_s + y_s) - (F_sym(sc_s) + (2 - 3 * c_s) * y_s - 4 * y_s**3 / (c_s + 2 * y_s)))
assert id1 == 0, f"F identity failed: {id1}"

h_sym = -4 * y_s**3 / (c_s + 2 * y_s)
id2 = sp.simplify((h_sym.subs(y_s, 2 * L_s) - 2 * h_sym.subs(y_s, L_s) + h_sym.subs(y_s, 0))
                  + (24 * c_s + 32 * L_s) * L_s**3 / ((c_s + 4 * L_s) * (c_s + 2 * L_s)))
assert id2 == 0, f"Second difference identity failed: {id2}"

dh = sp.simplify(sp.diff(-h_sym, y_s))
id3 = sp.simplify(12 * y_s**2 / c_s - dh)
# Numerator should be 4*y^2*(8*c*y + 12*y^2) >= 0
num3, den3 = sp.fraction(sp.together(id3))
assert sp.simplify(num3 - 4 * y_s**2 * (8 * c_s * y_s + 12 * y_s**2)) == 0, f"Derivative bound mismatch: {num3}"

g_sym = (x_s - sp.Rational(1, 2))**2 + (4 * kap_s**3 - (x_s - sp.Rational(1, 2))) / (2 * x_s)
id4 = sp.simplify((g_sym - 3 * kap_s**2 + kap_s)
                  - ((x_s - kap_s)**2 * (x_s + 2 * kap_s) / x_s - (x_s - kap_s) - sp.Rational(1, 4) + 1 / (4 * x_s)))
assert id4 == 0, f"g(s) identity failed: {id4}"

print("SYMBOLIC IDENTITIES: ALL 4 VERIFIED EXACT (0 residual)")

# --- 2. Independent exact E(k) ---
def exact_E(k: int) -> int:
    """Exact E(k) = min_{s, t >= 0} (s^2 + t + |k - 2st - s - t|).
    Uses the proved lower bound g(s) - 3*kappa^2 + kappa >= (x-kappa)^2 - (x-kappa) - 1/4
    by searching outward from s0 = round((k/4)^(1/3) - 1/2) until safe to stop.
    """
    # Initial upper bound from s0
    kap = (k / 4.0) ** (1.0 / 3.0)
    s0 = max(0, int(round(kap - 0.5)))

    def cost_s(s: int) -> int:
        if s > k:
            return s * s + (s - k)
        d = 2 * s + 1
        q, r = divmod(k - s, d)
        return s * s + q + min(r, d + 1 - r)

    best = min(cost_s(0), cost_s(s0))
    # Safe window: s^2 + (k-s)/(2s+1) <= best.
    # For |s - s0| >= R, (x - kappa)^2 - (x - kappa) - 1/2 > best - (3*kap^2 - kap)
    # Use conservative integer radius:
    trend_lo = int(3 * (kap ** 2) - kap) - 5
    rem_hi = max(1, best - trend_lo)
    rad = int(math.isqrt(rem_hi)) + 10
    lo = max(0, s0 - rad)
    hi = min(k, s0 + rad)
    for s in range(lo, hi + 1):
        c_val = cost_s(s)
        if c_val < best:
            best = c_val
    # Double-check boundary of [lo, hi] really exceeds best via continuous lower bound
    for s_edge in (lo - 1, hi + 1):
        if s_edge >= 0:
            d = 2 * s_edge + 1
            # floor(s^2 + (k-s)/d)
            lb = s_edge * s_edge + (k - s_edge) // d
            assert lb >= best, f"Window too narrow at k={k}, s_edge={s_edge}: lb={lb} < best={best}"
    return best

# Cross-check exact_E against brute-force 0..k for small k
for k_small in [1, 2, 5, 10, 50, 100, 500, 1000]:
    bf = min(s * s + (k_small - s) // (2 * s + 1) + min((k_small - s) % (2 * s + 1), 2 * s + 2 - ((k_small - s) % (2 * s + 1)))
             for s in range(k_small + 1))
    assert exact_E(k_small) == bf, f"Mismatch at k={k_small}"
print("EXACT_E CROSS-CHECK (k <= 1000): OK")

# --- 3. Test the stated bound across edge cases and larger k ---
def frac_dist(x):
    return abs(x - mp.nint(x))

test_ks = []
# Threshold c = 64 => n = 262144 => smallest odd n with c >= 64 is n = 262145, k = 131072
test_ks.extend(range(131072, 131122))
# Near c = 81 (Q jumps to 3), c = 256 (Q jumps to 4), c = 625 (Q jumps to 5)
for c_int in [81, 256, 625, 1000, 10000]:
    k_base = (c_int**3) // 2
    test_ks.extend(range(k_base - 3, k_base + 5))
# Also test some huge k up to 10^15
for exp in [9, 12, 15]:
    k_base = 10**exp
    test_ks.extend([k_base, k_base + 1, k_base + 7, k_base + 12345])

total_pairs = 0
min_margin = mp.mpf("inf")
min_R = mp.mpf("inf")
max_ratio_q14 = mp.mpf("-inf")

for k in sorted(set(test_ks)):
    n = 2 * k + 1
    c = mp.mpf(n) ** (mp.mpf(1) / 3)
    kap = (mp.mpf(k) / 4) ** (mp.mpf(1) / 3)
    E = exact_E(k)
    R = mp.mpf(E) - 3 * kap**2 + kap
    assert R >= mp.mpf("-0.5") - mp.mpf("1e-30"), f"Lower bound fail at k={k}: R={R}"
    if R < min_R:
        min_R = R
    ratio = R / (mp.mpf(k) ** (mp.mpf(1) / 4))
    if ratio > max_ratio_q14:
        max_ratio_q14 = ratio
    if c >= 64:
        Q = int(mp.floor(c ** (mp.mpf(1) / 4)))
        # Test all q <= min(Q, 40) plus Q itself
        qs = list(range(1, min(Q, 40) + 1))
        if Q > 40:
            qs.extend([Q - 1, Q])
        for q in qs:
            rhs = 48 * (c / q) ** (mp.mpf(2) / 3) + 2 * c * (frac_dist(3 * q * c) + 108 * (mp.mpf(q) / c) ** (mp.mpf(1) / 3))
            margin = rhs - R
            assert margin >= 0, f"BOUND FAIL at k={k}, q={q}: R={R} > rhs={rhs}"
            if margin < min_margin:
                min_margin = margin
            total_pairs += 1

print(f"TESTED {len(set(test_ks))} k values, {total_pairs} (k, q) pairs:")
print(f"  min R(k)          = {mp.nstr(min_R, 10)} (lower bound -0.5)")
print(f"  max R(k)/k^(1/4)  = {mp.nstr(max_ratio_q14, 10)}")
print(f"  min (RHS - R(k))  = {mp.nstr(min_margin, 10)} (all >= 0, 0 failures)")
