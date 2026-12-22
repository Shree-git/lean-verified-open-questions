#!/usr/bin/env python3
"""Coordinator check for the note "exact value of the bisection number of tournaments for every
odd order" (arXiv 2612.18070). Independent of the packet's code (no packet file is read).
Claim: B(n) = (k^2 + C(n) - 1)/2 for every odd n = 2k+1 >= 3,
       C(n) = min over positive odd x, y of (x + y + |n - xy|)/2.
 A. Small orders: coord_bn.log (exhaustive enumeration of all score sequences by coord_bn.c,
    no pruning) against the formula, odd n <= 21 (and 23 if the row is present).
 B. Parameter facts for all odd n in [23, NMAX]: with D = C - 3: D >= 0, k > 2D,
    5k - 2D >= (D+1)^2; the orders with k <= 4D are exactly 23, 29, 31, 33, 39, 41, 71;
    parity C - 1 = k (mod 2). C(n) by two different exact methods on a subrange.
 C. The seven residual orders: own implementation of the exhaustion. For every (a, b, L0, H0)
    with 1 <= a <= 2D+1, 0 <= b < a, a - b odd, C(a,2) <= L0 <= aD, C(b,2) <= H0 <= bD, some
    profile (q, i) of index s = (a-b-1)/2 must have 2Z < k - D, where Z is the largest possible
    value of the least score of the profile (balanced lists). The balanced-list bound is
    cross-checked against brute force over all integer lists for small parameters (Part D).
 D. Balancing lemma: for all integer lists of length r <= 6 with entries in [-3, 3]: the sum of
    the t smallest entries is at most f(r, A, t).
 E. The structural lemmas on small cases by brute force: for every integer score list of length
    2k+1 (k <= 4, entries in [-k, k], sum 0, sorted) with mu >= 1, where mu = min over k-sets
    of |sum|: put B' = 2 mu (the largest gap value for which the sign argument applies); break
    the augmented sorted list at gaps >= B'; verify that the sign of every (k+1)-choice depends
    only on the block counts, and that there are one or two breaks.
Exit code 0 only if every part passes. No assert statements.
"""
import sys, re, itertools
from math import isqrt, comb

NMAX = 200001

def fail(msg):
    print("FAIL:", msg); sys.exit(1)

def C2_pairs(n):
    """2*C(n) by odd x <= y; for each x the best odd y is near n/x."""
    best = 1 + n
    x = 1
    while 2 * x <= best:
        q = n // x
        for y in (q - 2, q - 1, q, q + 1, q + 2):
            if y >= x and y % 2 == 1:
                v = x + y + abs(n - x * y)
                if v < best:
                    best = v
        x += 2
    return best

def C2_midpoints(n):
    """2*C(n) by midpoints H and half-differences u of opposite parity: x = H-u, y = H+u."""
    best = 1 + n
    H = 1
    while 2 * H <= best:
        # cost = 2H + |n - H^2 + u^2|; u in [0, H-1], parity opposite to H; best u near sqrt(H^2 - n)
        cands = set()
        if H * H >= n:
            r = isqrt(H * H - n)
            for u in range(max(0, r - 2), r + 3):
                cands.add(u)
        else:
            cands.update((0, 1))
        for u in cands:
            if 0 <= u < H and (u - H) % 2 == 1:
                v = 2 * H + abs(n - H * H + u * u)
                if v < best:
                    best = v
        H += 1
    return best

def C2_brute(n):
    best = None
    for x in range(1, n + 2, 2):
        for y in range(x, n + 2, 2):
            v = x + y + abs(n - x * y)
            if best is None or v < best:
                best = v
    return best

def part_a():
    rows = 0
    for line in open("coord_bn.log"):
        m = re.match(r"n=(\d+) sequences=(\d+) mu_max=(\d+) B=(\d+) d=(-?\d+)", line)
        if not m:
            continue
        n, _, mu, B, d = map(int, m.groups())
        k = (n - 1) // 2
        c2 = C2_brute(n)
        if 2 * B != k * k + d or 2 * B != k * k + c2 // 2 - 1 or c2 % 2 != 0:
            fail("Part A: n=%d exact B=%d differs from the formula (2C=%d)" % (n, B, c2))
        rows += 1
    if rows < 10:
        fail("Part A: fewer than 10 rows")
    return rows

def part_b():
    residual = []
    for n in range(23, NMAX + 1, 2):
        k = (n - 1) // 2
        c2 = C2_pairs(n)
        if n <= 2001 and (c2 != C2_brute(n) or c2 != C2_midpoints(n)):
            fail("Part B: C(n) methods differ at n=%d" % n)
        if n <= 40001 and c2 != C2_midpoints(n):
            fail("Part B: C(n) methods differ at n=%d" % n)
        if c2 % 2 != 0:
            fail("Part B: 2C odd")
        C = c2 // 2
        D = C - 3
        if (C - 1 - k) % 2 != 0:
            fail("Part B: parity at n=%d" % n)
        if not (D >= 0 and k > 2 * D and 5 * k - 2 * D >= (D + 1) ** 2):
            fail("Part B: facts (2) fail at n=%d (C=%d)" % (n, C))
        if k <= 4 * D:
            residual.append(n)
    if residual != [23, 29, 31, 33, 39, 41, 71]:
        fail("Part B: residual orders are %r" % residual)
    return residual

def f(r, A, t):
    """largest possible value of the sum of the t smallest entries of an integer list of length r, sum A"""
    if r == 0:
        if A != 0 or t != 0:
            fail("f: bad empty call")
        return 0
    v, u = divmod(A, r)          # floor division; 0 <= u < r
    return t * v + max(0, t - r + u)

def part_c(residual):
    out = []
    for n in residual:
        k = (n - 1) // 2
        C = C2_pairs(n) // 2
        D = C - 3
        tuples = 0
        for a in range(1, 2 * D + 2):
            for b in range(0, a):
                if (a - b) % 2 == 0:
                    continue
                s = (a - b - 1) // 2
                m = n - a - b
                if m < 1:
                    fail("Part C: m < 1")
                for L0 in range(comb(a, 2), a * D + 1):
                    for H0 in range(comb(b, 2), b * D + 1):
                        tuples += 1
                        M0 = (a - b) * k - L0 + H0
                        excluded = False
                        for q in range(0, b + 1):
                            for i in (0, 1):
                                t = k + i - s - 2 * q
                                if t < 0 or t > m or s + q > a:
                                    continue
                                # least score of the profile is at most Z
                                Z = -s * k + f(a, L0, s + q) + (f(b, H0, b - q) - H0) + f(m, M0, t)
                                if 2 * Z < k - D:
                                    excluded = True
                                    break
                            if excluded:
                                break
                        if not excluded:
                            fail("Part C: SURVIVOR at n=%d: a=%d b=%d L0=%d H0=%d" % (n, a, b, L0, H0))
        out.append((n, C, D, tuples, (k * k + C - 1) // 2))
    return out

def part_d():
    cnt = 0
    for r in range(1, 7):
        for lst in itertools.combinations_with_replacement(range(-3, 4), r):
            A = sum(lst)
            for t in range(0, r + 1):
                if sum(lst[:t]) > f(r, A, t):
                    fail("Part D: balancing lemma fails for %r t=%d" % (lst, t))
                cnt += 1
    # attained by the balanced list
    for r in range(1, 7):
        for A in range(-3 * r, 3 * r + 1):
            v, u = divmod(A, r)
            bal = [v] * (r - u) + [v + 1] * u
            for t in range(0, r + 1):
                if sum(bal[:t]) != f(r, A, t):
                    fail("Part D: balanced list does not attain f")
    return cnt

def part_e():
    lists = 0; with_mu = 0
    for k in range(1, 5):
        n = 2 * k + 1
        for lst in itertools.combinations_with_replacement(range(-k, k + 1), n):
            if sum(lst) != 0:
                continue
            lists += 1
            mu = min(abs(sum(c)) for c in itertools.combinations(lst, k))
            if mu < 1:
                continue
            with_mu += 1
            Bp = 2 * mu
            aug = sorted(list(lst) + [0])
            breaks = [i for i in range(1, len(aug)) if aug[i] - aug[i - 1] >= Bp]
            if len(breaks) not in (1, 2):
                fail("Part E: %d breaks for %r (mu=%d)" % (len(breaks), lst, mu))
            # one break at most on each side of zero
            neg = [i for i in breaks if aug[i] <= 0]; pos = [i for i in breaks if aug[i - 1] >= 0]
            if len(neg) > 1 or len(pos) > 1:
                fail("Part E: two breaks on one side for %r" % (lst,))
            block = []
            bi = 0
            for i in range(len(aug)):
                if i in breaks:
                    bi += 1
                block.append(bi)
            sign_of = {}
            for c in itertools.combinations(range(len(aug)), k + 1):
                sm = sum(aug[i] for i in c)
                if abs(sm) < mu:
                    fail("Part E: |sum| < mu in the augmented list")
                key = tuple(sum(1 for i in c if block[i] == j) for j in range(bi + 1))
                sg = 1 if sm > 0 else -1
                if sign_of.setdefault(key, sg) != sg:
                    fail("Part E: sign not determined by block counts for %r" % (lst,))
    return lists, with_mu

def main():
    rows = part_a(); print("A: exact B(n) equals the formula for %d odd orders (coord_bn.log)" % rows)
    residual = part_b(); print("B: facts (2) and parity for all odd n in [23, %d]; orders with k <= 4D: %r" % (NMAX, residual))
    res = part_c(residual)
    for n, C, D, tuples, B in res:
        print("C: n=%d C=%d D=%d summaries=%d all excluded; B(n)=%d" % (n, C, D, tuples, B))
    print("C: total summaries %d" % sum(r[3] for r in res))
    cnt = part_d(); print("D: balancing lemma on %d (list, t) cases; balanced lists attain f" % cnt)
    lists, with_mu = part_e(); print("E: %d score-like lists (k <= 4), %d with mu >= 1: one or two breaks, sign determined by block counts" % (lists, with_mu))
    print("COORD EXACT ALL: PASS")
    sys.exit(0)

if __name__ == "__main__":
    main()
