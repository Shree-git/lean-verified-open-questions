import math
from mpmath import mp

mp.dps = 60

def exact_E_int(k):
    """Exact direct minimum of E(k) in arbitrary-precision Python integers."""
    N = 2 * k + 1
    # Start near s0 = round((N/2)^(1/3)/2) to get a tight initial upper bound fast
    s0 = max(0, int(round((k / 4.0) ** (1.0 / 3.0) - 0.5)))
    best = k
    for s in range(max(0, s0 - 50), s0 + 51):
        d = 2 * s + 1
        q = N // d
        e_lo = q if (q & 1) else max(1, q - 1)
        for e in (e_lo, e_lo + 2):
            val = s * s + (e - 1) // 2 + abs(N - d * e) // 2
            if val < best:
                best = val
    # Now certify globally: exact lower bound for fixed s is s^2 + (N/d - 1)/2
    # Scan outward from s0 until 2*s^2 + (N - d)//d > 2*best (wait: strict lower bound is
    # s^2 + (N // d - 1) // 2; even simpler, for every s with s^2 <= best, check exact lower bound
    # 2*s^2*d + N - d <= 2*best*d)
    # Since s^2 + N/(2d) - 1/2 is convex in d > 0 with minimum near d = (N/2)^(1/3), scanning outward
    # from s0 in both directions until 2*s^2*d + N - d > 2*best*d is 100% exact!
    for direction in (-1, 1):
        s = s0 + direction
        while s >= 0:
            d = 2 * s + 1
            if 2 * s * s * d + N - d > 2 * best * d:
                break
            q = N // d
            e_lo = q if (q & 1) else max(1, q - 1)
            for e in (e_lo, e_lo + 2):
                val = s * s + (e - 1) // 2 + abs(N - d * e) // 2
                if val < best:
                    best = val
            s += direction
    return best

def M_of_J(J):
    return 31 * J**3 + 60 * J**2 + 43 * J + 12

# 1. Family A: J = 1..15, first 10 odd m >= M(J) each
fail_A = 0
count_A = 0
min_cor1_off = mp.mpf('1e30')
max_cor1_off = mp.mpf('-1e30')
min_cor1_ratio = mp.mpf('1e30')
for J in range(1, 16):
    m0 = M_of_J(J) + 1
    assert m0 % 2 == 1
    for idx in range(10):
        m = m0 + 2 * idx
        k = (m**3 + (2 * J + 1)**3) // 2
        E = exact_E_int(k)
        E_pred = (3 * m * m - 2 * m + 3) // 4 + 9 * J * J + 2 * J
        if E != E_pred:
            fail_A += 1
            print(f"FAIL A: J={J} m={m} E={E} E_pred={E_pred}")
        kappa = mp.root(mp.mpf(k) / 4, 3)
        R = mp.mpf(E) - (3 * kappa * kappa - kappa)
        eps = kappa - mp.mpf(m) / 2
        R_pred = 9 * J * J + 2 * J + mp.mpf(3) / 4 - (3 * m - 1) * eps - 3 * eps * eps
        assert abs(R - R_pred) < mp.mpf('1e-40')
        if not (9 * J * J + 2 * J + mp.mpf(1) / 4 < R < 9 * J * J + 2 * J + mp.mpf(3) / 4):
            fail_A += 1
        if idx == 0:
            off = R - 9 * J * J - 2 * J
            min_cor1_off = min(min_cor1_off, off)
            max_cor1_off = max(max_cor1_off, off)
            if not (mp.mpf('0.62') < off < mp.mpf('0.66')):
                fail_A += 1
            ratio = R / (mp.mpf(k) ** (mp.mpf(2) / 9))
            min_cor1_ratio = min(min_cor1_ratio, ratio)
            if not (ratio > mp.mpf(3) / 8):
                fail_A += 1
        count_A += 1

lim_val = 9 * (mp.mpf(2) ** (mp.mpf(2) / 9)) / (mp.mpf(31) ** (mp.mpf(2) / 3))
print(f"Family A ({count_A} tests, J=1..15, 10 odd m each): fail={fail_A}")
print(f"  Cor 1 offset R(k_J)-9J^2-2J in [{mp.nstr(min_cor1_off, 10)}, {mp.nstr(max_cor1_off, 10)}] (claimed (0.62, 0.66))")
print(f"  Cor 1 min R(k_J)/k_J^(2/9) = {mp.nstr(min_cor1_ratio, 10)} (> 0.375), limit = {mp.nstr(lim_val, 10)}")

# 2. Family B: all odd m = 3..2001 (1000 values)
fail_B = 0
count_B = 0
min_mR = mp.mpf('1e30')
max_mR = mp.mpf('-1e30')
for m in range(3, 2002, 2):
    k = (m * (m * m - m + 1) - 1) // 2
    E = exact_E_int(k)
    E_pred = (3 * m * m - 4 * m + 1) // 4
    if E != E_pred:
        fail_B += 1
        print(f"FAIL B: m={m} E={E} E_pred={E_pred}")
    kappa = mp.root(mp.mpf(k) / 4, 3)
    R = mp.mpf(E) - (3 * kappa * kappa - kappa)
    lhs = kappa * (R + mp.mpf(1) / 3)
    rhs = mp.mpf(13) / 54 + mp.mpf(1) / (27 * m) - mp.mpf(1) / (81 * m * m) + mp.mpf(2) / (729 * m**3)
    if lhs > rhs:
        fail_B += 1
        print(f"FAIL Thm3(ii): m={m} lhs={lhs} rhs={rhs}")
    mR = m * (R + mp.mpf(1) / 3)
    min_mR = min(min_mR, mR)
    max_mR = max(max_mR, mR)
    count_B += 1

print(f"Family B ({count_B} tests, odd m=3..2001): fail={fail_B}")
print(f"  m*(R+1/3) in [{mp.nstr(min_mR, 10)}, {mp.nstr(max_mR, 10)}] (limit 13/27 = {mp.nstr(mp.mpf(13)/27, 10)})")

# Spot check k = 143 and k = 1007 mentioned in STATEMENT.md / REVISIONS.md
for k_spot in (143, 1007):
    E = exact_E_int(k_spot)
    kappa = mp.root(mp.mpf(k_spot) / 4, 3)
    R = mp.mpf(E) - (3 * kappa * kappa - kappa)
    print(f"Spot k={k_spot}: E={E}, kappa*(R+1/3)={mp.nstr(kappa*(R+mp.mpf(1)/3), 10)}")
