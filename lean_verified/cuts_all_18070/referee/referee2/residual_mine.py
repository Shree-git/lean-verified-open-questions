#!/usr/bin/env python3
"""Independent re-implementation of the residual exhaustion (no packet code).
For each residual order, every summary (a,b,L0,H0) allowed by the necessary conditions
must have a feasible index-s profile (q,i) whose least score, maximised over all integer
lists with the given group totals, is < nu = (k-D)/2. Also brute-validates the balancing bound."""
import itertools, sys

def C_of(n):
    best = None
    for x in range(1, n + 2, 2):
        for y in range(x, n + 2, 2):
            if x + y > n + 1: break
            c = (x + y + abs(n - x * y)) // 2
            best = c if best is None else min(best, c)
    return best

def maxmin(r, A, t):
    """max over integer lists of length r with sum A of the sum of the t smallest: balanced list."""
    if r == 0:
        assert A == 0 and t == 0; return 0
    v, u = divmod(A, r)            # Python floor division also for negative A
    lst = [v] * (r - u) + [v + 1] * u
    return sum(lst[:t])

def brute_validate():
    bad = 0
    for r in range(1, 6):
        for A in range(-7, 12):
            vals = range(-6, 9)
            best = [None] * (r + 1)
            for lst in itertools.combinations_with_replacement(vals, r):
                if sum(lst) != A: continue
                for t in range(r + 1):
                    m = sum(lst[:t])
                    best[t] = m if best[t] is None else max(best[t], m)
            for t in range(r + 1):
                if best[t] is not None and best[t] != maxmin(r, A, t): bad += 1
    return bad

def residual(n):
    k = n // 2; C = C_of(n); D = C - 3
    assert D >= 0 and k > 2 * D and k <= 4 * D
    tuples = 0; excluded = 0; firsthits = {}
    for a in range(1, 2 * D + 2):
        for b in range(0, a):
            if (a - b) % 2 == 0: continue
            s = (a - b - 1) // 2; m = n - a - b
            for L0 in range(a * (a - 1) // 2, a * D + 1):
                for H0 in range(b * (b - 1) // 2, b * D + 1):
                    tuples += 1
                    M0 = (a - b) * k - L0 + H0
                    ok = False
                    for q in range(0, b + 1):
                        for i in (0, 1):
                            t = k + i - s - 2 * q
                            if not (0 <= t <= m): continue
                            # least score of a real choice with s+q lows, q highs, t middles:
                            low = maxmin(a, L0 - a * k, s + q)          # centred low scores l-k
                            high = maxmin(b, b * k - H0, q)              # centred high scores k-h
                            mid = maxmin(m, M0, t)
                            Z = low + high + mid
                            if 2 * Z < k - D:
                                ok = True; break
                        if ok: break
                    excluded += ok
                    if not ok: print("SURVIVOR", n, a, b, L0, H0)
    return C, D, tuples, excluded

if __name__ == "__main__":
    print("balancing bound brute-force mismatches (r<=5, sums -7..11, entries -6..8):", brute_validate())
    tot = 0
    for n in (23, 29, 31, 33, 39, 41, 71):
        C, D, T, E = residual(n); tot += T
        print(f"n={n} C={C} D={D} tuples={T} excluded={E}")
    print("total", tot)
