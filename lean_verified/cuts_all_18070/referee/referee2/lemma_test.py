#!/usr/bin/env python3
"""Adversarial test of the gap and sign lemmas (NOTE.md 85-130) and of the order-statistic
chain (132-174) on real score sequences.  The lemmas only use: every (k+1)-choice of the
augmented list has |sum| >= nu, B = 2 nu = k - D > D.  For ANY tournament with k > 2d this
holds with D := d (nu = mu), so every near-extremal Landau sequence with k > 2d is a
non-vacuous test instance.  mu is computed exactly by a subset-sum bitset DP."""
import random, sys, math

def landau(seq):
    s = 0
    for i, x in enumerate(sorted(seq)):
        s += x
        if s < i * (i + 1) // 2: return False
    n = len(seq); return s == n * (n - 1) // 2

def mu_exact(deg, k):
    reach = [0] * (k + 1); reach[0] = 1
    for x in deg:
        for j in range(k, 0, -1):
            reach[j] |= reach[j - 1] << x
    r = reach[k]; t = k * k; best = None
    for dlt in range(0, k * k + 1):
        if (r >> (t + dlt)) & 1 or (t - dlt >= 0 and (r >> (t - dlt)) & 1): return dlt
    raise RuntimeError

def C_of(n):
    k = n // 2; C = k + 1; x = 1
    while x * x <= n + 2 * C:
        y0 = n // x
        if y0 % 2 == 0: y0 -= 1
        for y in (max(y0, 1), y0 + 2):
            C = min(C, (x + y + abs(n - x * y)) // 2)
        x += 2
    return C

def check_structure(deg, n):
    """Returns (status, info). status 'na' if k<=2d; otherwise verifies all conclusions."""
    k = n // 2; mu = mu_exact(deg, k); d = k - 2 * mu
    if not (k > 2 * d): return 'na', d
    D = d; B = k - D; nu = mu
    z = sorted(x - k for x in deg)
    # orientation: count breaks below / above zero in augmented list
    aug = sorted(z + [0])
    gaps = [(aug[i + 1] - aug[i], aug[i], aug[i + 1]) for i in range(len(aug) - 1)]
    br = [(g, lo, hi) for g, lo, hi in gaps if g >= B]
    below = [x for x in br if x[2] <= 0]; above = [x for x in br if x[1] >= 0]
    assert len(below) + len(above) == len(br), "a break straddles zero"
    if not (1 <= len(br) <= 2): return 'FAIL', ('breaks', len(br), d)
    if len(below) > 1 or len(above) > 1: return 'FAIL', ('two breaks one side', d)
    def blocks(zz):
        a2 = sorted(zz + [0])
        lowcut = max([hi for g, lo, hi in [(a2[i+1]-a2[i], a2[i], a2[i+1]) for i in range(len(a2)-1)] if g >= B and hi <= 0], default=None)
        highcut = min([lo for g, lo, hi in [(a2[i+1]-a2[i], a2[i], a2[i+1]) for i in range(len(a2)-1)] if g >= B and lo >= 0], default=None)
        L = [x for x in zz if lowcut is not None and x < lowcut]
        J = [x for x in zz if highcut is not None and x > highcut]
        M = [x for x in zz if not ((lowcut is not None and x < lowcut) or (highcut is not None and x > highcut))]
        return L, M, J
    L, M, J = blocks(z)
    # normalise orientation as in NOTE:91
    if (not J and not L) : return 'FAIL', ('no blocks', d)
    if (len(br) == 1 and not L) or (len(br) == 2 and len(J) > len(L)):
        z = sorted(-x for x in z); L, M, J = blocks(z)
    a, b, m = len(L), len(J), len(M)
    if (a - b) % 2 != 1: return 'FAIL', ('a-b even', a, b, d)
    s = (a - b - 1) // 2
    if any(x + k > D for x in L) or any(k - x > D for x in J): return 'FAIL', ('l or h > D', d)
    if a > 2 * D + 1 or b > 2 * D + 1 or m < 1 or m != 2 * (k - s - b): return 'FAIL', ('sizes', a, b, m, d)
    Ls, Ms, Js = sorted(L), sorted(M), sorted(J)
    pre = lambda lst, c: sum(lst[:c]); suf = lambda lst, c: sum(lst[len(lst) - c:]) if c else 0
    # exact extreme sums over every feasible profile of the two central layers, both real sizes
    for idx, sign in ((s, 1), (s + 1, -1)):
        for size in (k, k + 1):
            for q in range(0, b + 1):
                lo_c, hi_c, mid_c = idx + q, q, size - idx - 2 * q
                if not (0 <= lo_c <= a and 0 <= mid_c <= m): continue
                if sign == 1:
                    v = pre(Ls, lo_c) + pre(Js, hi_c) + pre(Ms, mid_c)
                    if v < nu: return 'FAIL', ('index s not >= nu', idx, size, q, v, nu, d)
                else:
                    v = suf(Ls, lo_c) + suf(Js, hi_c) + suf(Ms, mid_c)
                    if v > -nu: return 'FAIL', ('index s+1 not <= -nu', idx, size, q, v, nu, d)
    info = {'d': d, 'a': a, 'b': b, 's': s, 'breaks': len(br)}
    # order-statistic chain if k > 4D (and (2) with D=d)
    if k > 4 * D and 5 * k - 2 * D >= (D + 1) ** 2:
        p = k - s; y = m - p; l = sum(x + k for x in L) / a; delta = D - l
        U = sum(Ms[:p]) / p; V = sum(Ms[m - p:]) / p
        okc = (p >= y >= 4 * delta + 1 - 1e-9 and p * (V - U) <= delta + 1e-9 and
               s - 0.75 - 1e-9 <= U <= V <= s + 0.75 + 1e-9 and U <= s + 1e-9 and V >= s - 1e-9)
        lows = sorted(x + k for x in L); j = lows[s]; t = j - s
        if not okc: return 'FAIL', ('order-statistic chain', p, y, delta, U, V, s, d)
        if not (s > 0 and t > 0 and D >= j + abs(n - (2*s+1)*(2*t+1)) // 2 >= C_of(n) - 1):
            return 'FAIL', ('final inequality', s, t, j, d)
        info['chain'] = True
    return 'ok', info

def construction(n, s, t):
    a, b = 2*s+1, 2*t+1; k = n // 2
    diff = n - a*b
    if diff % 2: return None
    sig = 1 if diff >= 0 else -1; e = abs(diff)//2
    lam = a*t + sig*e
    if lam < e or lam < 0: return None
    deg = [s+t]*a + [k+s]*(2*lam - e) + [k+s+sig]*e
    return deg if len(deg) == n and landau(deg) else None

def two_sided(n, s, b, t, th, rnd):
    """Generic two-break candidate: a=b+2s+1 lows of outdegree about (a-1)/2+t, b highs of
    indegree about (b-1)/2+th, middles balanced to the Landau total."""
    k = n // 2; a = b + 2*s + 1; m = n - a - b
    if m < 1: return None
    lows = [(a - 1)//2 + t + (1 if (i < (a % 2 == 0)) else 0) for i in range(a)]
    highs = [n - 1 - ((b - 1)//2 + th) for _ in range(b)]
    rest = n*k - sum(lows) - sum(highs)
    if rest < 0: return None
    v, u = divmod(rest, m)
    deg = lows + highs + [v]*(m - u) + [v + 1]*u
    if max(deg) > n - 1 or min(deg) < 0: return None
    return deg if landau(deg) else None

def padded(n, b, rnd):
    """Construction on n-2b vertices plus b dominated and b dominating vertices (two breaks)."""
    n0 = n - 2*b
    if n0 < 3: return None
    best = None
    for s0 in range(0, int(math.isqrt(n0)) + 2):
        for t0 in range(s0, 2*int(math.isqrt(n0)) + 3):
            dg = construction(n0, s0, t0)
            if dg:
                c = (2*s0+2*t0+2 + abs(n0-(2*s0+1)*(2*t0+1)))//2
                if best is None or c < best[0] or (c == best[0] and rnd.random() < 0.5): best = (c, dg)
    if best is None: return None
    inner = [(b - 1)//2 + (1 if (b % 2 == 0 and i < b//2) else 0) for i in range(b)]
    deg = [x + b for x in best[1]] + inner + [n - 1 - x for x in inner]
    return deg if landau(deg) else None

def run(seed, ns, steps):
    rnd = random.Random(seed); tot = dict(ok=0, na=0, chain=0, two=0, one=0); fails = 0; near = {}
    for n in ns:
        k = n//2; C = C_of(n)
        cands = []
        for s in range(0, int(math.isqrt(n)) + 3):
            for t in range(s, int(math.isqrt(n)) * 2 + 3):
                dg = construction(n, s, t)
                if dg: cands.append(((2*s+1+2*t+1 + abs(n-(2*s+1)*(2*t+1)))//2, dg))
        cands.sort(key=lambda c: c[0])
        starts = [dg for _, dg in cands[:3]]
        w = int(math.isqrt(n))
        for _ in range(6):
            for _try in range(200):
                dg = two_sided(n, rnd.randint(0, w//2+1), rnd.randint(1, w//2+2), rnd.randint(0, w), rnd.randint(0, w), rnd)
                if dg: starts.append(dg); break
        for bb in range(1, 5):
            dg = padded(n, bb, rnd)
            if dg: starts.append(dg); starts.append(dg)
        for dg in starts:
            cur = sorted(dg)
            for st in range(steps):
                # random Landau-preserving move: 1-3 unit transfers
                new = cur[:]
                for _ in range(rnd.randint(1, 3)):
                    i, j = rnd.randrange(n), rnd.randrange(n)
                    if new[i] > 0 and new[j] < n - 1 and i != j: new[i] -= 1; new[j] += 1
                if not landau(new): continue
                status, info = check_structure(new, n)
                if status == 'FAIL':
                    fails += 1; print("FAIL", n, sorted(new), info, flush=True); continue
                if status == 'na': tot['na'] += 1
                else:
                    tot['ok'] += 1; tot['chain'] += 'chain' in info
                    g = info['d'] - (C - 1); near[g] = near.get(g, 0) + 1
                    tot['two' if info['breaks'] == 2 else 'one'] += 1
                # hill-climb on d with occasional acceptance of worse states
                dn = k - 2*mu_exact(new, k); dc = k - 2*mu_exact(cur, k)
                if dn <= dc or rnd.random() < 0.03: cur = sorted(new)
    print(f"seed={seed} orders={len(ns)} checked(k>2d)={tot['ok']} not-applicable={tot['na']} one-break={tot['one']} two-break={tot['two']} chain(k>4d)={tot['chain']} FAILS={fails} excess_hist(d-(C-1))={dict(sorted(near.items()))}", flush=True)

if __name__ == "__main__":
    seed = int(sys.argv[1]); steps = int(sys.argv[2]); ns = [int(x) for x in sys.argv[3:]]
    run(seed, ns, steps)
