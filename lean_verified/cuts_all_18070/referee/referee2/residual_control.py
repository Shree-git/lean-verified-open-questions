#!/usr/bin/env python3
"""Negative control for the residual exhaustion: with D' = C-1 (a value actually attained by the
construction) the same necessary-condition search MUST leave survivors, and the summary of the
explicit extremal construction must be among them.  Also D' = C-3 must leave none."""
import importlib.util, sys
spec = importlib.util.spec_from_file_location("rm", "residual_mine.py"); rm = importlib.util.module_from_spec(spec); spec.loader.exec_module(rm)

def survivors(n, D):
    k = n // 2; out = []
    for a in range(1, 2 * D + 2):
        for b in range(0, a):
            if (a - b) % 2 == 0: continue
            s = (a - b - 1) // 2; m = n - a - b
            if m < 1: continue
            for L0 in range(a * (a - 1) // 2, a * D + 1):
                for H0 in range(b * (b - 1) // 2, b * D + 1):
                    M0 = (a - b) * k - L0 + H0; ok = False
                    for q in range(b + 1):
                        for i in (0, 1):
                            t = k + i - s - 2 * q
                            if not (0 <= t <= m): continue
                            Z = rm.maxmin(a, L0 - a * k, s + q) + rm.maxmin(b, b * k - H0, q) + rm.maxmin(m, M0, t)
                            if 2 * Z < k - D: ok = True; break
                        if ok: break
                    if not ok: out.append((a, b, L0, H0))
    return out

for n in (23, 29, 31, 33, 39, 41, 71):
    k = n // 2; C = rm.C_of(n)
    for D in (C - 3, C - 1):
        if not k > 2 * D: print(f"n={n} D={D}: k>2D fails, control not applicable"); continue
        sv = survivors(n, D)
        # summary of the explicit construction with a minimizing pair: lows = W block (a=2s+1, outdeg s+t)
        cons = []
        for s in range(0, n):
            for t in range(s, n):
                a, b = 2*s+1, 2*t+1
                if (a + b + abs(n - a*b)) // 2 == C and (n - a*b) % 2 == 0: cons.append((a, 0, a*(s+t), 0))
        print(f"n={n} C={C} D={D}: survivors={len(sv)}; construction summaries {cons} among survivors: {[c in sv for c in cons]}")
