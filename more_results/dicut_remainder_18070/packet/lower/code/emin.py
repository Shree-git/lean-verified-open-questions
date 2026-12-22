"""Exact E(k) by the direct minimum over (s, t), integers only.

E(k) = min over integers s, t >= 0 of s^2 + t + |N - (2s+1)(2t+1)|/2, N = 2k + 1.
We work with 2E = min 2s^2 + 2t + |N - d e| (d = 2s + 1, e = 2t + 1), an integer.

For fixed s the map t -> 2t + |N - d e| is convex piecewise linear in t (slopes 2 - 2d <= 0
below e = N/d and 2 + 2d > 0 above), so its minimum over t >= 0 is at the largest odd e <= N/d
or the smallest odd e >= N/d (clipped to e >= 1). Over s we use the exact lower bound
  2s^2 + 2t + |N - d e| >= 2s^2 + (N - d)/d     (all t >= 0),
whose right side is convex in s; scanning outward from its minimiser and stopping once it is
>= the best value found so far is exact. brute(k) is the plain double loop for small k.
"""


def best_t_term(N, d):
    """min over t >= 0 of 2t + |N - d(2t+1)| (integer)."""
    q = N // d  # floor(N/d)
    cands = []
    lo = q if q % 2 == 1 else q - 1  # largest odd <= N/d
    if lo >= 1:
        cands.append(lo)
    hi = q if (q % 2 == 1 and q * d == N) else (q + 1 if (q + 1) % 2 == 1 else q + 2)
    cands.append(max(hi, 1))
    cands.append(1)
    return min((e - 1) + abs(N - d * e) for e in cands)


def two_lb(N, s):
    """2s^2 + (N - d)/d as a fraction (num, den) with den = d."""
    d = 2 * s + 1
    return 2 * s * s * d + N - d, d


def lb_ge(N, s, val):
    """True iff 2s^2 + (N-d)/d >= val (val integer)."""
    num, den = two_lb(N, s)
    return num >= val * den


def icbrt(x):
    lo, hi = 0, 1
    while hi ** 3 <= x:
        hi *= 2
    while lo < hi - 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= x:
            lo = mid
        else:
            hi = mid
    return lo


def two_E(k):
    """Return (2E, a list of minimising s). The value 2E is exact; the list may omit tied
    minimisers, because the scan stops when the lower bound equals the best value."""
    N = 2 * k + 1
    # minimiser of the convex lower bound: compare consecutive values exactly
    s0 = max(0, (icbrt(N) - 1) // 2)

    def lbfrac(s):
        num, den = two_lb(N, s)
        return num, den

    def less(s1, s2):  # lb(s1) < lb(s2)
        a, b = lbfrac(s1)
        c, d = lbfrac(s2)
        return a * d < c * b

    while s0 > 0 and less(s0 - 1, s0):
        s0 -= 1
    while s0 < k and less(s0 + 1, s0):
        s0 += 1
    best = None
    arg = []

    def visit(s):
        nonlocal best, arg
        d = 2 * s + 1
        v = 2 * s * s + best_t_term(N, d)
        if best is None or v < best:
            best, arg = v, [s]
        elif v == best:
            arg.append(s)

    visit(s0)
    s = s0 + 1
    while s <= k and not lb_ge(N, s, best):
        visit(s)
        s += 1
    s = s0 - 1
    while s >= 0 and not lb_ge(N, s, best):
        visit(s)
        s -= 1
    return best, sorted(arg)


def brute(k):
    N = 2 * k + 1
    return min(2 * s * s + 2 * t + abs(N - (2 * s + 1) * (2 * t + 1))
               for s in range(k + 1) for t in range(k + 1))


if __name__ == "__main__":
    import sys
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    bad = 0
    for k in range(0, K + 1):
        a = two_E(k)[0]
        b = brute(k)
        if a != b:
            bad += 1
            print("MISMATCH", k, a, b)
    print("brute check k = 0 ..", K, "mismatches", bad)
    sys.exit(1 if bad else 0)
