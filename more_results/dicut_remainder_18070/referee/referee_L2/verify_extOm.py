#!/usr/bin/env python3
"""Independent referee2 verification for extOm_v1 (lower-side behaviour of R(k)).
1. Symbolically verifies all algebraic identities and polynomial positivity in PROOF.md via SymPy.
2. Computes exact E(k) independently and tests Theorem 1, Corollary 1, and Theorem 2(i),(ii)
   across threshold cases and small k.
"""
import math
import sympy as sp
import mpmath as mp

mp.mp.dps = 50

# --- 1. Symbolic verification ---
x, kap, w, m, u, J, j = sp.symbols("x kappa w m u J j", real=True)

# Lemma 2
lhs_l2 = (x - sp.Rational(1, 2))**2 + (8 * kap**3 + 1) / (4 * x) - sp.Rational(1, 2) - (3 * kap**2 - kap)
rhs_l2 = (x - kap)**2 * (x + 2 * kap) / x - (x - kap) - sp.Rational(1, 4) + 1 / (4 * x)
assert sp.simplify(lhs_l2 - rhs_l2) == 0

# Lemma 3(c)
assert sp.simplify(2 * kap / (kap + w) - (2 - 2 * w / kap) - 2 * w**2 / (kap * (kap + w))) == 0

# Theorem 2(i)
a_sym = (3 * kap + 1) / (kap + 1)
assert sp.simplify(-sp.Rational(1, 4) - 1 / (4 * a_sym) - (-sp.Rational(1, 3) - 1 / (18 * kap + 6))) == 0

# Theorem 2(ii) polynomial positivity
y0 = m - sp.Rational(1, 3) + sp.Rational(2, 9) / m - sp.Rational(1, 3) / m**2
P_m = sp.expand(729 * m**6 * ((m - 1) * (m**2 + 1) - y0**3))
expected_P = 351*m**6 - 648*m**5 + 441*m**4 - 359*m**3 + 117*m**2 - 54*m + 27
assert sp.expand(P_m - expected_P) == 0, f"P_m mismatch: {P_m}"
P_u = sp.Poly(sp.expand(P_m.subs(m, 3 + u)), u)
coeffs_u = P_u.all_coeffs()
assert coeffs_u == [351, 5670, 38106, 136153, 272205, 287901, 125361], f"P_u coeffs mismatch: {coeffs_u}"
assert all(c > 0 for c in coeffs_u)

# Theorem 2(ii) R(k) bound
R_rhs = sp.simplify((3 * m**2 - 4 * m + 1) / 4 - sp.Rational(3, 4) * y0**2 + y0 / 2)
R_exp = -sp.Rational(1, 3) + sp.Rational(13, 18) / m - (40 * m**2 - 12 * m + 9) / (108 * m**4)
assert sp.simplify(R_rhs - R_exp) == 0

# Theorem 1 Step 1, 2, 3, 5 identities
assert sp.expand((m + 2 * j) * (m**2 - 2 * m * j + 4 * j**2) - (m**3 + 8 * j**3)) == 0
r_sym = (2 * J + 1)**3 + 1
assert sp.expand(r_sym - 8 * J**3 - (12 * J**2 + 6 * J + 2)) == 0
assert sp.expand(8 * (J + 1)**3 - r_sym - (12 * J**2 + 18 * J + 6)) == 0
M_J = 31 * J**3 + 60 * J**2 + 43 * J + 12
assert sp.expand(M_J - (3 * J + 1)**3 - (4 * J**3 + 33 * J**2 + 34 * J + 11)) == 0
diff_neg = sp.expand(M_J - (r_sym + 8 * (sp.sqrt(2) * J + 1)**3 + 2 * (sp.sqrt(2) * J + 1)))
assert sp.simplify(diff_neg - ((23 - 16 * sp.sqrt(2)) * J**3 + (37 - 26 * sp.sqrt(2)) * J)) == 0
w0 = sp.Rational(3, 2) * J + sp.Rational(5, 6)
assert sp.expand(3 * w0**2 - w0 - sp.Rational(1, 4) - (sp.Rational(27, 4) * J**2 + 6 * J + 1)) == 0

# Corollary 1 constants
c_24 = mp.mpf(24) ** mp.mpf("4.5")
c_asym = 6 * (mp.mpf(2) ** (mp.mpf(2) / 9)) / (mp.mpf(31) ** (mp.mpf(2) / 3))
assert 147**3 + 27 == 3176550
assert 3176550 // 2 == 1588275
assert mp.mpf(1588275) < c_24
assert c_asym > mp.mpf("0.70926")
print(f"ALL SYMBOLIC IDENTITIES & CONSTANTS VERIFIED: 24^(9/2)={mp.nstr(c_24, 10)}, asym={mp.nstr(c_asym, 10)}")

# --- 2. Independent exact E(k) ---
def exact_E(k: int) -> int:
    kap = (mp.mpf(k) / 4) ** (mp.mpf(1) / 3)
    s0 = max(0, int(mp.nint(kap - mp.mpf("0.5"))))

    def cost_s(s: int) -> int:
        if s > k:
            return s * s + (s - k)
        d = 2 * s + 1
        q, r = divmod(k - s, d)
        return s * s + q + min(r, d + 1 - r)

    best = min(cost_s(0), cost_s(s0))
    trend_lo = int(mp.floor(3 * kap**2 - kap)) - 5
    rem_hi = max(1, best - trend_lo)
    rad = int(math.isqrt(rem_hi)) + 20
    lo = max(0, s0 - rad)
    hi = min(k, s0 + rad)
    for s in range(lo, hi + 1):
        val = cost_s(s)
        if val < best:
            best = val
    for s_edge in (lo - 1, hi + 1):
        if s_edge >= 0:
            d = 2 * s_edge + 1
            lb = s_edge * s_edge + (k - s_edge) // d
            assert lb >= best, f"Window too narrow at k={k}, s_edge={s_edge}"
    return best

# --- 3. Test Theorem 1 & Corollary 1 for J = 1..15 ---
min_ratio_cor1 = mp.mpf("inf")
for J_val in range(1, 16):
    MJ = 31 * J_val**3 + 60 * J_val**2 + 43 * J_val + 12
    m_J = MJ if MJ % 2 == 1 else MJ + 1
    G = 6 * J_val**2 + 3 * J_val
    for m_val in (m_J, m_J + 2, m_J + 4):
        k = (m_val**3 + (2 * J_val + 1)**3) // 2
        E = exact_E(k)
        kap = (mp.mpf(k) / 4) ** (mp.mpf(1) / 3)
        R = mp.mpf(E) - 3 * kap**2 + kap
        assert R >= G, f"Thm 1 FAIL at J={J_val}, m={m_val}: R={R} < G={G}"
        if m_val == m_J:
            rat = R / (mp.mpf(k) ** (mp.mpf(2) / 9))
            assert rat >= mp.mpf("0.25"), f"Cor 1 FAIL at J={J_val}: rat={rat}"
            if rat < min_ratio_cor1:
                min_ratio_cor1 = rat
print(f"THEOREM 1 & COR 1 (J=1..15, 45 cases): 0 failures, min R(k_J)/k_J^(2/9) = {mp.nstr(min_ratio_cor1, 8)}")

# --- 4. Test Theorem 2(i),(ii) on odd m = 3..1001 and m = 100001, plus k = 1..5000 ---
min_R_small = mp.mpf("inf")
for k in range(1, 5001):
    E = exact_E(k)
    kap = (mp.mpf(k) / 4) ** (mp.mpf(1) / 3)
    R = mp.mpf(E) - 3 * kap**2 + kap
    lb = -mp.mpf(1) / 3 - 1 / (18 * kap + 6)
    assert R >= lb, f"Thm 2(i) FAIL at k={k}: R={R} < {lb}"
    if R < min_R_small:
        min_R_small = R

for m_val in list(range(3, 1002, 2)) + [100001]:
    N_val = m_val * (m_val**2 - m_val + 1)
    k = (N_val - 1) // 2
    E = exact_E(k)
    kap = (mp.mpf(k) / 4) ** (mp.mpf(1) / 3)
    R = mp.mpf(E) - 3 * kap**2 + kap
    lb = -mp.mpf(1) / 3 - 1 / (18 * kap + 6)
    ub = -mp.mpf(1) / 3 + mp.mpf(13) / (18 * m_val)
    assert lb <= R <= ub, f"Thm 2(ii) FAIL at m={m_val}: R={R} not in [{lb}, {ub}]"
print(f"THEOREM 2(i),(ii) (k=1..5000 & odd m=3..1001, 100001): 0 failures, min R(1..5000)={mp.nstr(min_R_small, 8)}")
