#!/usr/bin/env python3
"""Independent exact-integer/rational checker for PROOF.md Section 6 (N1)-(N6),
written from PROOF.md text BEFORE reading code/conds4.py.
Checks both (N1)-(N6) as written AND the non-circular pre-Lemma-D condition
k >= 4D - 2s (which is k >= 2s + 2(2D - 2s)) for all 101 <= k <= 33000.
"""
from fractions import Fraction
import time

def exact_E(k: int) -> int:
    best = k
    s = 1
    while s * s <= best and s <= k:
        q, r = divmod(k - s, 2 * s + 1)
        val = s * s + q + min(r, 2 * s + 2 - r)
        if val < best:
            best = val
        s += 1
    return best

def test_U_exact(k, s, Ds, b, l_num, l_den):
    """Test (U): 2s(s+1) + ((k-2s-2b)/k)*((s+1)*l + (k-Ds)/2) > Ds - l
    Multiply by 2*k*l_den > 0:
    4*k*l_den*s*(s+1) + (k-2s-2b)*(2*(s+1)*l_num + (k-Ds)*l_den) > 2*k*(Ds*l_den - l_num)
    """
    lhs = 4 * k * l_den * s * (s + 1) + (k - 2 * s - 2 * b) * (2 * (s + 1) * l_num + (k - Ds) * l_den)
    rhs = 2 * k * (Ds * l_den - l_num)
    return lhs > rhs

def test_V_exact(k, s, Ds, b, l_num, l_den):
    """Test (V) for s >= 1: (k-2b)*((k-Ds)/2 + s*(k-l))/p - (k-2s-2b)*(s-1) > Ds - l
    where p = k - 2s > 0. Multiply by 2*p*l_den > 0:
    (k-2b)*((k-Ds)*l_den + 2*s*(k*l_den - l_num)) - 2*p*l_den*(k-2s-2b)*(s-1) > 2*p*(Ds*l_den - l_num)
    """
    p = k - 2 * s
    lhs = (k - 2 * b) * ((k - Ds) * l_den + 2 * s * (k * l_den - l_num)) - 2 * p * l_den * (k - 2 * s - 2 * b) * (s - 1)
    rhs = 2 * p * (Ds * l_den - l_num)
    return lhs > rhs

def check_k(k: int):
    E = exact_E(k)
    D = E - 2
    if D < 0:
        return ("D<0", None)
    # (N1)
    if not (k >= 2 * D + 1):
        return ("N1_FAIL", None)
    # (N2)
    s_star = D
    n2_h_found = False
    h = 1
    while True:
        Dh = D + h * h + h
        if not (k > 2 * D + h * h + h and k >= 4 * D + h):
            break
        if (k - D) * (k - Dh) > (D + 1) * k:
            n2_h_found = True
            cand = (D + h * h) // (2 * h)
            if cand < s_star:
                s_star = cand
        h += 1

    circular_risk = False
    rect_fallback_count = 0
    for s in range(0, s_star + 1):
        Ds = D + s * s + s
        if s == 0:
            l_num, l_den = D, 1
            b_star = 2 * D
        else:
            if k < 4 * D - 2 * s:
                circular_risk = True
            denom = k - 2 * s * s - 2 * s
            if denom <= 0:
                return ("N3_FAIL", (s,))
            num = k * (D - s * s) - s * Ds
            # l* = min(D, num/denom)
            if num < D * denom:
                l_num, l_den = num, denom
            else:
                l_num, l_den = D, 1
            # skip s if l* < s  <=>  l_num < s * l_den
            if l_num < s * l_den:
                continue
            # b* = min(2D - 2s, floor(2*(l* - s)))
            b_star = min(2 * D - 2 * s, (2 * (l_num - s * l_den)) // l_den)

        # (N4)
        if not (k >= 2 * s + 2 * b_star and k > D + Ds and (k - s) * (k - Ds) > (s + 1) * k and k >= s + 2 * b_star):
            return ("N4_FAIL", (s, b_star))

        # (N5)/(N6): fast check on 4 corners of rectangle [0, b*] x [s, l*]
        rect_ok = True
        for b in (0, b_star):
            for (ln, ld) in ((s, 1), (l_num, l_den)):
                if not test_U_exact(k, s, Ds, b, ln, ld):
                    rect_ok = False
                if s >= 1 and not test_V_exact(k, s, Ds, b, ln, ld):
                    rect_ok = False
        if not rect_ok:
            rect_fallback_count += 1
            # Exact check over all integers 0 <= b <= b* at both endpoints l in {s + b/2, l*}
            for b in range(0, b_star + 1):
                for (ln, ld) in ((2 * s + b, 2), (l_num, l_den)):
                    if not test_U_exact(k, s, Ds, b, ln, ld):
                        return ("N5_U_FAIL", (s, b, Fraction(ln, ld)))
                    if s >= 1 and not test_V_exact(k, s, Ds, b, ln, ld):
                        return ("N6_V_FAIL", (s, b, Fraction(ln, ld)))

    return ("OK", (n2_h_found, circular_risk, rect_fallback_count))

def main():
    t0 = time.time()
    fails = []
    no_n2_h = []
    circ_ks = []
    fallbacks = []
    for k in range(101, 33001):
        res, info = check_k(k)
        if res != "OK":
            fails.append((k, res, info))
        else:
            n2_h, circ, fb = info
            if not n2_h:
                no_n2_h.append(k)
            if circ:
                circ_ks.append(k)
            if fb > 0:
                fallbacks.append((k, fb))
    dt = time.time() - t0
    print(f"Checked 101 <= k <= 33000 in {dt:.2f}s")
    print(f"  N1-N6 fails: {len(fails)} {fails[:10]}")
    print(f"  k where N2 found NO h (fell back to s*=D): {len(no_n2_h)} {no_n2_h[:20]}")
    print(f"  k where k < 4D - 2s for some s in [1..s*] (circularity risk): {len(circ_ks)} {circ_ks[:20]}")
    print(f"  k needing trapezoid fallback (rectangle corner failed): {len(fallbacks)} {fallbacks[:20]}")
    if circ_ks:
        print(f"  max k with circularity risk: {max(circ_ks)}")
    if no_n2_h:
        print(f"  max k with no N2 h: {max(no_n2_h)}")

if __name__ == "__main__":
    main()
