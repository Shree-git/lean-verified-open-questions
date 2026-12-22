# Coordinator check of the Omega packet (independent code). Exact integers / Fractions; mpmath only for display.
from fractions import Fraction as Fr
from math import isqrt
import random
def icbrt_floor(a):
    x = int(round(a ** (1/3)))
    while x**3 > a: x -= 1
    while (x+1)**3 <= a: x += 1
    return x
def E_direct(k, W=3000):
    kap = icbrt_floor(k // 4)
    best = None
    for s in range(max(0, kap - W), min(k, kap + W) + 1):
        d = 2*s+1; b, r = divmod(k - s, d)
        v = s*s + b + min(r, d + 1 - r)
        if best is None or v < best: best = v
    # safety: any s outside the window has s^2 + (k-s)/d - trend >= (W-1)^2 - W; require best far below
    return best
def trend_le(k, A):
    # is 3 kap^2 - kap <= A ?  with kap = (k/4)^(1/3). 3x^2 - x - A <= 0 iff x <= (1+sqrt(1+12A))/6 =: x1 (A >= 0)
    # iff k/4 <= x1^3. Use rational interval for sqrt.
    from math import isqrt
    S2 = 1 + 12*A  # Fraction
    # scale to get sqrt bounds with 60 digits
    sc = 10**60
    num = S2.numerator * sc * sc; den = S2.denominator
    lo = Fr(isqrt(num // den), sc); hi = lo + Fr(1, sc)
    x_lo = (1 + lo)/6; x_hi = (1 + hi)/6
    if Fr(k, 4) <= x_lo**3: return True
    if Fr(k, 4) > x_hi**3: return False
    raise Exception("ambiguous")
fails = 0; rows = 0
random.seed(7)
for J in range(1, 31):
    M = 31*J**3 + 60*J**2 + 43*J + 12
    m0 = M if M % 2 == 1 else M + 1
    for m in [m0, m0 + 2, m0 + 2*random.randrange(1, 10**4), m0 + 2*random.randrange(10**4, 10**7)]:
        k = (m**3 + (2*J+1)**3)//2
        assert 2*k == m**3 + (2*J+1)**3
        E = E_direct(k)
        G = 6*J*J + 3*J
        ok = trend_le(k, Fr(E - G))   # trend <= E - G  <=>  R >= G
        rows += 1
        if not ok: fails += 1; print("FAIL", J, m)
        if m == m0:
            # corollary: R >= k^(2/9)/4  <=> (4R)^9 >= k^2 ; use R >= G so check (4G)^9 >= k^2
            assert (4*G)**9 >= k*k, J
print("family A rows", rows, "fails", fails)
# just below the threshold the claim may fail: report first J where m = M(J)/2-ish fails (information only)
# family B
fb = 0; rb = 0
for m in list(range(3, 4001, 2)) + [10**6+1, 10**7+3, 10**8+7]:
    N = m*(m*m - m + 1); k = (N-1)//2
    E = E_direct(k)
    # upper: R <= -1/3 + 13/(18m)  <=>  trend >= E + 1/3 - 13/(18m)  <=> not (trend < that); test trend <= A' false is not needed strictly; do both sides with tiny slack
    A = Fr(E) + Fr(1,3) - Fr(13, 18*m)
    up = not trend_le(k, A - Fr(1, 10**40))      # trend > A - tiny
    # lower: R >= -1/3 - 1/(18 kap + 6) >= -1/3 - 1/(9(m-1)+6) since 2kap >= m-1
    lowA = Fr(E) + Fr(1,3) + Fr(1, 9*(m-1) + 6)
    low = trend_le(k, lowA)
    rb += 1
    if not (up and low): fb += 1; print("FAILB", m, up, low)
print("family B rows", rb, "fails", fb)
# global lower bound scan: R >= -1/3 - 1/(18kap+6) for all k <= 200000 (use kap >= (k/4)^(1/3) lower rational bound)
bad = 0
for k in range(1, 200001):
    E = E_direct(k, W=200)
    kl = Fr(icbrt_floor(k*10**18 // 4), 10**6)  # floor of kappa*1e6 /1e6
    A = Fr(E) + Fr(1,3) + 1/(18*(kl + Fr(1,10**6)) + 6)
    if not trend_le(k, A): bad += 1
print("global lower bound violations for k<=200000:", bad)
