# Coordinator check of the mesh construction (independent code; exact rationals for f, mpmath for c).
import random, sys
from fractions import Fraction as Fr
from math import gcd, isqrt
import mpmath as mp
mp.mp.dps = 80
def E_direct(k):
    # exact E by direct minimum over s (each s: best t is floor or ceil of f); s range wide around kappa
    kap = int(mp.floor((mp.mpf(k)/4)**(mp.mpf(1)/3)))
    best = None
    lo = max(0, kap - 4000); hi = min(k, kap + 4000)
    for s in range(lo, hi+1):
        d = 2*s+1; b, r = divmod(k - s, d)
        v = s*s + b + min(r, d + 1 - r)
        if best is None or v < best: best = v
    return best
def E_brute(k):
    best = k
    for s in range(0, k+1):
        for t in range(0, k+1):
            v = s*s + t + abs(k - 2*s*t - s - t)
            if v < best: best = v
    return best
for k in range(1, 400):
    assert E_brute(k) == E_direct(k), k
random.seed(20261220)
bad = 0; worst = 0; cnt = 0
for trial in range(4000):
    e = random.uniform(6, 30)
    k = int(10**e) + random.randrange(1000)
    n = 2*k+1
    c = mp.mpf(n)**(mp.mpf(1)/3)
    if c < 64: continue
    Q = int(mp.floor(c**mp.mpf('0.25')))
    q0 = random.randrange(1, Q+1)
    p0 = int(mp.nint(q0*(2-3*c)))
    g = gcd(abs(p0), q0); p, q = p0//g, q0//g
    L = (c/q)**(mp.mpf(1)/3)
    sc = (c-1)/2
    def A(y):
        s = sc + y
        return (mp.mpf(n)/(2*(2*s+1)) - mp.mpf(1)/2) - 2*s*s - mp.mpf(p)/q*s
    # second difference
    sd = A(2*L) - 2*A(L) + A(0)
    assert abs(sd) >= 6/mp.mpf(q) - mp.mpf(10)**-40, (k, q)
    # find j/q in the range on [0,2L]: use endpoints 0, L, 2L (range of these three values >= 3/q)
    vals = [(A(0),0), (A(L),L), (A(2*L),2*L)]
    a, ya = min(vals); b, yb = max(vals)
    j = int(mp.ceil(a*q)); assert mp.mpf(j)/q <= b
    lo, hi = (ya, yb)
    # bisection on the segment between ya and yb for A = j/q
    fl = A(lo) - mp.mpf(j)/q
    for _ in range(300):
        mid = (lo+hi)/2
        fm = A(mid) - mp.mpf(j)/q
        if (fm <= 0) == (fl <= 0): lo = mid; fl = fm
        else: hi = mid
    ystar = (lo+hi)/2
    assert 0 <= ystar <= 2*L
    s = int(mp.ceil(sc + ystar))
    while (p*s + j) % q != 0: s += 1
    assert s - (sc + ystar) < q
    y = s - sc
    assert 0 <= y <= 3*L and 0 <= s <= k
    d = 2*s+1
    f = Fr(k - s, d)
    dist = abs(f - round(f))
    bound = abs(q*(2-3*c) - p) + 108*(mp.mpf(q)/c)**(mp.mpf(1)/3)
    assert mp.mpf(dist.numerator)/dist.denominator <= bound + mp.mpf(10)**-30, (k, q, dist, bound)
    # value at this s versus the stated bound for R
    b_, r_ = divmod(k - s, d)
    val = s*s + b_ + min(r_, d + 1 - r_)
    kap = (mp.mpf(k)/4)**(mp.mpf(1)/3)
    Rup = val - 3*kap**2 + kap
    stated = 48*(c/q)**(mp.mpf(2)/3) + 2*c*(abs(q*(2-3*c) - p) + 108*(mp.mpf(q)/c)**(mp.mpf(1)/3))
    assert Rup <= stated, (k, q)
    if k < 10**13:
        Ek = E_direct(k); R = Ek - 3*kap**2 + kap
        assert -0.5 <= R <= Rup + mp.mpf(10)**-30, (k, R, Rup)
        worst = max(worst, float(R/ mp.mpf(k)**mp.mpf('0.25')))
    cnt += 1
print("trials", cnt, "all assertions passed; max R/k^(1/4) over k<1e13 samples:", round(worst, 4))
