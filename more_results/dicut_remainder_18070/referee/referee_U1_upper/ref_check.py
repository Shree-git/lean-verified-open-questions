# Independent numeric checks for the packet "R(k) = O(k^(1/4))" (written from PROOF.md, no packet code).
# E(k) is exact integer arithmetic; kappa, c are irrational and handled with mpmath
# (120 digits; tolerances 1e-40 are far above the rounding error, magnitudes are below 1e30).
import sys, random, math
from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 120

def cost(k, s, t): return s*s + t + abs(k - 2*s*t - s - t)
def E_brute(k):                       # direct double minimum; s,t <= k suffice (cost >= s^2, >= t)
    return min(cost(k, s, t) for s in range(k + 1) for t in range(k + 1))
def sterm(k, s):                      # direct minimum over t for fixed s (t = floor or ceil of f)
    b, r = divmod(k - s, 2*s + 1)
    return min(cost(k, s, b), cost(k, s, b + 1))
def E_direct(k):                      # direct minimum over all s with s^2 <= k (cost >= s^2 and E <= k)
    return min(sterm(k, s) for s in range(math.isqrt(k) + 1))
def kap(k): return mp.cbrt(mp.mpf(k)/4)
def E_window(k):
    """exact E via the proved lower bound cost(s,.) >= T + (x-kap)^2-(x-kap)-1/4 (T = 3kap^2-kap)."""
    K = kap(k); T = 3*K**2 - K; a = int(mp.floor(K)); best = sterm(k, a); j = 0
    while True:
        j += 1
        for s in (a - j, a + j):
            if 0 <= s and s*s <= k: best = min(best, sterm(k, s))
        z = j - mp.mpf(1)/2               # every unvisited s has |x - kap| >= j + 1/2 > z
        if T + z*z - z - mp.mpf(1)/4 > best + 1: return best
def R(k):
    K = kap(k); return E_window(k) - 3*K**2 + K
def dist(z): return abs(z - mp.nint(z))

def mesh_replay(k, q):
    """replay the construction of PROOF.md for given k and q (q <= c^(1/4), c >= 64)."""
    n = 2*k + 1; c = mp.cbrt(mp.mpf(n)); assert c >= 64 and q**4 <= c
    p = int(mp.nint(q*(2 - 3*c)))
    g = math.gcd(p, q); p1, q1 = p//g, q//g
    L = mp.cbrt(c/q1); assert q1 <= L <= mp.cbrt(c) and 6*L + 1 <= c
    sc = (c - 1)/2
    F = lambda S: (mp.mpf(k) - S)/(2*S + 1) - 2*S*S
    A = lambda Y: F(sc + Y) - mp.mpf(p1)/q1*(sc + Y)
    sd = A(2*L) - 2*A(L) + A(0)
    assert abs(sd) >= mp.mpf(6)/q1 - mp.mpf(10)**-40
    # A is concave on [0, 2L] (A'' = -4 h'' < 0): range = [min(A(0),A(2L)), max A]; locate j/q by sampling + bisection
    ys = [2*L*i/100 for i in range(101)]; vals = [A(Y) for Y in ys]
    hi_i = max(range(101), key=lambda i: vals[i]); lo_v = min(vals[0], vals[-1])
    j = int(mp.ceil(lo_v*q1)); assert mp.mpf(j)/q1 <= vals[hi_i]
    lo_y, hi_y = (ys[0], ys[hi_i]) if vals[0] <= vals[-1] else (ys[-1], ys[hi_i])
    for _ in range(330):                  # A crosses j/q between lo_y and hi_y
        mid = (lo_y + hi_y)/2
        if A(mid) < mp.mpf(j)/q1: lo_y = mid
        else: hi_y = mid
    ystar = (lo_y + hi_y)/2; assert 0 <= ystar <= 2*L
    s = int(mp.ceil(sc + ystar))
    while (p1*s + j) % q1: s += 1
    assert s - (sc + ystar) < q1
    y = s - sc; assert 0 <= y <= 3*L and 0 <= s <= k and 2*s + 1 <= 2*c
    fs = Fr(k - s, 2*s + 1); fl = fs.numerator // fs.denominator
    nf = min(fs - fl, fl + 1 - fs); nfm = mp.mpf(nf.numerator)/nf.denominator
    diffA = abs(A(y) - A(ystar))
    slope_err = abs(q1*(2 - 3*c) - p1)
    assert nfm <= diffA + mp.mpf(10)**-40
    assert diffA <= slope_err + 108*q1*L*L/c + mp.mpf(10)**-40
    K = kap(k); x = s + mp.mpf(1)/2
    assert x >= K and x - K <= 4*L
    srem = sterm(k, s) - 3*K**2 + K
    g_rem = (x-K)**2*(x+2*K)/x - (x-K) - mp.mpf(1)/4 + 1/(4*x)
    assert srem <= g_rem + (2*s + 2)*nfm + mp.mpf(10)**-40
    b_coprime = 48*L*L + 2*c*(slope_err + 108*mp.cbrt(q1/c))
    assert srem <= b_coprime
    b_stated = 48*mp.cbrt(c/q)**2 + 2*c*(dist(3*q*c) + 108*mp.cbrt(q/c))
    assert b_coprime <= b_stated*(1 + mp.mpf(10)**-40), (k, q, p, g, float(b_coprime), float(b_stated))
    return srem, b_stated, g > 1

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'brute':                   # E_brute == E_direct == E_window for small k
        N = int(sys.argv[2]); bad = 0
        for k in range(1, N + 1):
            e = E_brute(k)
            if not (e == E_direct(k) == E_window(k)): bad += 1; print("MISMATCH", k)
        print("brute 1..%d mismatches %d" % (N, bad))
    elif mode == 'lower':                 # R >= -1/2 exhaustive and E_direct == E_window
        lo, hi = int(sys.argv[2]), int(sys.argv[3]); mn = (mp.mpf(10), 0); mx = (mp.mpf(-10), 0); bad = 0
        for k in range(lo, hi + 1):
            K = kap(k); e = E_window(k)
            if k % 97 == 0 and e != E_direct(k): bad += 1; print("WINDOW MISMATCH", k)
            r = e - 3*K**2 + K
            if r < mn[0]: mn = (r, k)
            if r > mx[0]: mx = (r, k)
            if r < -mp.mpf(1)/2: print("LOWER BOUND FAILS", k, r)
        print("lower %d..%d min R %.9f at k=%d, max R %.6f at k=%d, max R/k^(1/4) n/a, window mismatches %d"
              % (lo, hi, float(mn[0]), mn[1], float(mx[0]), mx[1], bad))
    elif mode == 'mesh':                  # replay the construction for every q <= c^(1/4)
        random.seed(int(sys.argv[2])); cnt = 0; red = 0; worst = 0
        ks = [131072, 131073, 131074, 131075, 150000, 10**6, 2**27 - 1]
        for e10 in range(6, 40):
            for _ in range(6): ks.append(random.randrange(10**e10, 10**(e10 + 1)))
        for k in ks:
            c = mp.cbrt(mp.mpf(2*k + 1))
            Q = int(mp.floor(mp.root(c, 4)))
            while (Q + 1)**4 <= c: Q += 1
            while Q**4 > c: Q -= 1
            qs = sorted(set(range(1, min(Q, 12) + 1)) | {Q} | set(random.sample(range(1, Q + 1), min(Q, 8))))
            for q in qs:                  # all q when Q <= 12, else 1..12, Q and 8 random q
                srem, b, wasred = mesh_replay(k, q); cnt += 1; red += wasred
                worst = max(worst, float(srem/b))
        print("mesh replays %d (k values %d, reduced pairs %d), all assertions pass; max (remainder at s)/(stated bound) %.4f"
              % (cnt, len(ks), red, worst))
    elif mode == 'log':                   # recompute E at the logged maximizers of the packet's table
        import csv; bad = 0; rows = 0
        for row in csv.DictReader(open(sys.argv[2])):
            for col in ('2_9', '2_7', '1_4'):
                k = int(row['k_' + col]); e = int(row['E_' + col]); rows += 1
                if E_window(k) != e: bad += 1; print("LOG E MISMATCH", k, e, E_window(k))
                expo = {'2_9': mp.mpf(2)/9, '2_7': mp.mpf(2)/7, '1_4': mp.mpf(1)/4}[col]
                ratio = R(k)/mp.mpf(k)**expo
                if abs(ratio - mp.mpf(row['max_' + col])) > 6e-10: bad += 1; print("LOG RATIO MISMATCH", k, col, ratio, row['max_' + col])
        print("log entries %d, mismatches %d" % (rows, bad))
    elif mode == 'hunt':                  # search for large R/k^(1/4) and test R <= 268 c^(3/4) (c >= 64)
        lo, hi = int(sys.argv[2]), int(sys.argv[3]); best = (0, 0)
        for k in range(lo, hi + 1):
            r = R(k); c = mp.cbrt(mp.mpf(2*k + 1))
            if c >= 64 and r > 268*c**mp.mpf(0.75): print("UNIFORM BOUND FAILS", k)
            rr = r/mp.mpf(k)**mp.mpf(0.25)
            if rr > best[0]: best = (rr, k)
        print("hunt %d..%d max R/k^(1/4) %.6f at k=%d" % (lo, hi, float(best[0]), best[1]))
