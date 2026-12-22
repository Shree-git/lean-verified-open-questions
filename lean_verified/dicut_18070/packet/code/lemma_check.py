# AI checks only. NOT A PROOF: replays the construction of Lemma F (PROOF.md Section 8) for sampled k
# with u = n^(1/21) >= 6 (a = 3, beta = 3/4) and checks every inequality it asserts, exactly where possible.
import sys, random
from fractions import Fraction as Fr
from mpmath import mp, mpf, cbrt, sqrt, ceil, floor
mp.dps = 80
a, beta = 3, mpf(3)/4
def tom(fr): return mpf(fr.numerator)/fr.denominator
def dist(fr): return min(fr - (fr.numerator // fr.denominator), (fr.numerator // fr.denominator) + 1 - fr)
def run(k):
    n = 2*k + 1; c = cbrt(mpf(n)); u = mpf(n)**(mpf(1)/21); assert u >= 6
    delta = a/u; Y = beta*u**3; eta = 4*Y/c; e = (1 + eta)**3
    sc = (c - 1)/2
    fp = lambda s: -mpf(n)/(2*s + 1)**2 - 4*s          # f~'(s), f~(s) = f(s) - 2s^2
    wm = 24*Y/(c*e); wp = 48*Y/c; L0 = (Y/2)*wm
    q = int(ceil(1/L0)); hiv, lov = fp(sc + Y), fp(sc + 1.5*Y)
    p = int(ceil(q*lov)); assert mpf(p)/q <= hiv and hiv - lov >= mpf(1)/q
    A, B = sc + Y, sc + 1.5*Y                            # bisection for f~'(s*) = p/q (f~' decreasing)
    for _ in range(300):
        m = (A + B)/2
        if fp(m) > mpf(p)/q: A = m
        else: B = m
    sstar = A; s0 = int(ceil(sstar))
    T = 1 + int(ceil(sqrt(2/(q*q*wm))))
    assert q*T + 1 <= Y/2
    ft = lambda s: Fr(k - s, 2*s + 1) - 2*s*s
    At = [ft(s0 + q*t) - p*t for t in range(T + 1)]
    steps = [At[t+1] - At[t] for t in range(T)]
    assert all(x < 0 for x in steps)
    assert tom(max(-x for x in steps)) <= 2*delta
    assert At[0] - At[T] >= 1
    hit = [t for t in range(T + 1) if tom(dist(Fr(k - (s0 + q*t), 2*(s0 + q*t) + 1))) <= delta]
    assert hit
    s = s0 + q*hit[0]; y = s - sc
    assert Y <= y <= 2*Y
    kap = cbrt(mpf(k)/4); x = s + mpf(1)/2
    qs, r = divmod(k - s, 2*s + 1); cst = s*s + qs + min(r, 2*s + 2 - r)
    th_s = (cst - 3*kap**2 + kap)/kap
    assert th_s <= 15/u
    return q, T, float(u*th_s)
if __name__ == '__main__':
    j0, j1, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rnd = random.Random(7); worst = 0; cnt = 0
    for j in range(j0, j1):
        for _ in range(N):
            k = rnd.randrange(10**j, 10**(j+1)); q, T, ut = run(k); worst = max(worst, ut); cnt += 1
        print("k in 1e%d..1e%d: %d samples OK (last q=%d T=%d); max u*theta(s) so far %.3f (bound 15)" % (j, j+1, N, q, T, worst), flush=True)
    print("all", cnt, "samples OK")
