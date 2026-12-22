#!/usr/bin/env python3
"""Check strictly non-circular pre-Lemma-D hypotheses BEFORE skipping l* < s
for 101 <= k <= 33000 (and inspect skipped s cases).
"""
from check_sec6 import exact_E, test_U_exact, test_V_exact
import time

def check_noncircular(k: int):
    E = exact_E(k)
    D = E - 2
    if D < 0:
        return ("D<0", None)
    if not (k >= 2 * D + 1):
        return ("N1_FAIL", None)
    # (N2)
    s_star = D
    h = 1
    while True:
        Dh = D + h * h + h
        if not (k > 2 * D + h * h + h and k >= 4 * D + h):
            break
        if (k - D) * (k - Dh) > (D + 1) * k:
            s_star = min(s_star, (D + h * h) // (2 * h))
        h += 1

    skipped_s = 0
    for s in range(0, s_star + 1):
        Ds = D + s * s + s
        if s == 0:
            if not (k > D + Ds and (k - 0) * (k - Ds) > 1 * k and k >= 4 * D):
                return ("PRE_S0_FAIL", (s,))
            l_num, l_den = D, 1
            b_star = 2 * D
        else:
            # STRICTLY BEFORE Lemma D (for ALL actual b <= 2D - 2s):
            # Need Lemma B at level s: k > D + Ds, (k-s)(k-Ds) > (s+1)k, k >= s + 2(2D - 2s) = 4D - 3s
            # Need Lemma D: k >= 2s + 2(2D - 2s) = 4D - 2s, k - 2s^2 - 2s > 0
            if not (k > D + Ds):
                return ("PRE_B1_FAIL", (s,))
            if not ((k - s) * (k - Ds) > (s + 1) * k):
                return ("PRE_B2_0_FAIL", (s,))
            if not (k >= 4 * D - 2 * s):
                return ("PRE_D_B_FAIL", (s,))
            denom = k - 2 * s * s - 2 * s
            if denom <= 0:
                return ("PRE_DENOM_FAIL", (s,))
            # NOW Lemma D validly applies to the actual (s, b, l)!
            num = k * (D - s * s) - s * Ds
            if num < D * denom:
                l_num, l_den = num, denom
            else:
                l_num, l_den = D, 1
            if l_num < s * l_den:
                skipped_s += 1
                continue
            b_star = min(2 * D - 2 * s, (2 * (l_num - s * l_den)) // l_den)

        # Now check (U) and (V) on [0, b*] x [s+b/2, l*]
        rect_ok = True
        for b in (0, b_star):
            for (ln, ld) in ((s, 1), (l_num, l_den)):
                if not test_U_exact(k, s, Ds, b, ln, ld):
                    rect_ok = False
                if s >= 1 and not test_V_exact(k, s, Ds, b, ln, ld):
                    rect_ok = False
        if not rect_ok:
            for b in range(0, b_star + 1):
                for (ln, ld) in ((2 * s + b, 2), (l_num, l_den)):
                    if not test_U_exact(k, s, Ds, b, ln, ld):
                        return ("U_FAIL", (s, b))
                    if s >= 1 and not test_V_exact(k, s, Ds, b, ln, ld):
                        return ("V_FAIL", (s, b))
    return ("OK", skipped_s)

t0 = time.time()
fails = []
total_skipped = 0
for k in range(101, 33001):
    res, info = check_noncircular(k)
    if res != "OK":
        fails.append((k, res, info))
    else:
        total_skipped += info
print(f"Non-circular check 101..33000 in {time.time()-t0:.2f}s: fails={len(fails)}, total_skipped_s={total_skipped}")
if fails:
    print("First 10 fails:", fails[:10])
