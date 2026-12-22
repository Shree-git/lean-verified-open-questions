from mpmath import mp

mp.dps = 50

def exact_E(k):
    N = 2 * k + 1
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

ks = [1, 2, 3, 10, 131072, 131586]  # 131072 gives n=262145 = 64^3 + 1; 131586 is near a family B member (m=65 -> k=135232)
print("k         n        E(k)     P(n)         E_gt_lhs      E_gt_slack   P_lo_lhs       P_lo_slack   E_le_rhs       E_le_slack   P_up_rhs       P_up_slack")
for k in ks:
    n = 2 * k + 1
    E = exact_E(k)
    assert (k * k + E) % 2 == 0
    P = (k * k + E) // 2
    kap = mp.root(mp.mpf(k) / 4, 3)
    main_E = 3 * kap * kap - kap
    ft = mp.mpf(n * n) / 8 - mp.mpf(n) / 4 + mp.mpf(1) / 8 + mp.mpf(3) / 8 * mp.power(2 * k, mp.mpf(2) / 3) - mp.mpf(1) / 4 * mp.power(2 * k, mp.mpf(1) / 3)
    # Verify algebraic identity ft == k^2/2 + main_E/2
    assert abs(ft - (mp.mpf(k * k) / 2 + main_E / 2)) < mp.mpf('1e-35')

    E_gt_lhs = main_E - mp.mpf(1) / 3
    E_gt_slack = mp.mpf(E) - E_gt_lhs
    P_lo_lhs = ft - mp.mpf(1) / 6
    P_lo_slack = mp.mpf(P) - P_lo_lhs
    assert E_gt_slack > 0 and P_lo_slack > 0

    if n >= 64**3:
        n14 = mp.power(n, mp.mpf(1) / 4)
        E_le_rhs = main_E + 268 * n14
        E_le_slack = E_le_rhs - mp.mpf(E)
        P_up_rhs = ft + 134 * n14
        P_up_slack = P_up_rhs - mp.mpf(P)
        assert E_le_slack >= 0 and P_up_slack >= 0
        print(f"{k:<9d} {n:<8d} {E:<8d} {P:<12d} {mp.nstr(E_gt_lhs,9):<13s} {mp.nstr(E_gt_slack,8):<12s} {mp.nstr(P_lo_lhs,10):<14s} {mp.nstr(P_lo_slack,8):<12s} {mp.nstr(E_le_rhs,10):<14s} {mp.nstr(E_le_slack,9):<12s} {mp.nstr(P_up_rhs,12):<14s} {mp.nstr(P_up_slack,9)}")
    else:
        print(f"{k:<9d} {n:<8d} {E:<8d} {P:<12d} {mp.nstr(E_gt_lhs,9):<13s} {mp.nstr(E_gt_slack,8):<12s} {mp.nstr(P_lo_lhs,10):<14s} {mp.nstr(P_lo_slack,8):<12s} (n < 64^3)")
