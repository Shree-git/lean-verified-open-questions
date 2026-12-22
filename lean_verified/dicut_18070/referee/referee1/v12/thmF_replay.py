# Independent replay of Theorem F, Steps 1-6 (PROOF.md v1.2, Section 8), written from the text.
# Exact rationals for f(s) at integers, ||.||, E(k); mpmath (120 digits) only for irrational quantities.
import sys, random
from fractions import Fraction as Fr
from math import floor, ceil
import mpmath as mp
mp.mp.dps = 120
def nint_dist(x):  # exact ||x|| for Fraction
    fl = x.numerator // x.denominator
    return min(x - fl, fl + 1 - x)
def sterm(k, s):
    q, r = divmod(k - s, 2*s + 1); return s*s + q + min(r, 2*s + 2 - r)
def psi(k, s): return s*s + Fr(k - s, 2*s + 1)
def exactE(k, s_hint):
    best = sterm(k, s_hint)
    for direction in (1, -1):
        s = s_hint
        while 0 <= s <= k:
            if psi(k, s) > best and ((direction == 1 and psi(k, s+1) > psi(k, s)) or (direction == -1 and (s == 0 or psi(k, s-1) > psi(k, s)))):
                break   # psi convex: all further s have psi > best, and sterm >= psi
            best = min(best, sterm(k, s)); s += direction
    return best
def replay(n):
    k = (n - 1)//2
    N = mp.mpf(n); u = N**(mp.mpf(1)/21); c = u**7
    assert u >= 6
    delta = 3/u; beta = mp.mpf(3)/4; Y = beta*u**3; eta = 4*Y/c; e = (1+eta)**3
    assert abs(eta - 3/u**4) < mp.mpf(10)**-100
    sc = (c - 1)/2
    om_m = 24*Y/(c*e); om_p = 48*Y/c
    fp = lambda s: -N/(2*s+1)**2 - 4*s          # f~'
    fpp = lambda s: 4*N/(2*s+1)**3 - 4          # f~''
    # (F2) spot check on a grid of [sc+Y, sc+2Y]
    for i in range(201):
        s = sc + Y + Y*i/200
        assert om_m <= -fpp(s) <= om_p
    Lam0 = (Y/2)*om_m
    assert abs(Lam0 - 12*Y**2/(c*e)) < mp.mpf(10)**-90
    q = int(mp.ceil(1/Lam0))
    a, b = sc + Y, sc + 1.5*Y
    assert fp(a) - fp(b) >= Lam0 >= mp.mpf(1)/q
    p = int(mp.ceil(q*fp(b)))
    assert mp.mpf(p)/q <= fp(a)
    lo_, hi_ = a, b   # f~' decreasing on [a,b]; plain bisection
    for _ in range(400):
        mid = (lo_ + hi_)/2
        if fp(mid) > mp.mpf(p)/q: lo_ = mid
        else: hi_ = mid
    sstar = (lo_ + hi_)/2
    assert a <= sstar <= b and abs(fp(sstar) - mp.mpf(p)/q) < mp.mpf(10)**-80
    T = 1 + int(mp.ceil(mp.sqrt(2/(q*q*om_m))))
    s0 = int(mp.ceil(sstar))
    # (M1),(M2)
    assert q*T + 1 <= Y/2, "M1"
    assert q*(q*T+1)*om_p <= 2*delta, "M2"
    ft = lambda s: Fr(k - s, 2*s + 1) - 2*s*s          # exact f~ at integer s
    A = [ft(s0 + q*t) - p*t for t in range(T+1)]
    steps = [A[t+1] - A[t] for t in range(T)]
    # step bounds of Step 4: -q(qT+1)w+ <= A_{t+1}-A_t <= -q^2 t w-
    for t, dlt in enumerate(steps):
        assert -q*(q*T+1)*om_p <= mp.mpf(dlt.numerator)/dlt.denominator <= -q*q*t*om_m + mp.mpf(10)**-60
    assert A[0] - A[T] >= 1
    # pick t with ||A_t|| <= delta, exact test ||A||^21 * n <= 3^21
    good = [t for t in range(T+1) if nint_dist(A[t])**21 * n <= 3**21]
    assert good, "no t with ||A_t||<=delta"
    t = good[0]; s = s0 + q*t
    assert nint_dist(Fr(k - s, 2*s + 1)) == nint_dist(A[t])
    # Step 5 constants against the actual q, T
    Q = u*e/(12*beta**2) + 1; L = 2*Q + 1 + u**2*mp.sqrt(e)/3
    assert q <= Q and q*T + 1 <= L
    assert Q <= mp.mpf('0.31585')*u and L <= mp.mpf('0.46756')*u**2
    # Step 6
    kap = (mp.mpf(k)/4)**(mp.mpf(1)/3)
    y = s - sc; x = s + mp.mpf(1)/2; tau = c/2 - kap
    assert 0 <= tau <= mp.mpf(1)/6 and x >= kap and s <= k
    assert y <= 1.5*Y + L <= mp.mpf('1.20293')*u**3
    # (F1) for this s, with the exact s-term
    st = sterm(k, s)
    lhs = st - 3*kap**2 + kap
    fn = nint_dist(Fr(k - s, 2*s + 1)); fnm = mp.mpf(fn.numerator)/fn.denominator
    assert lhs <= 3*(x - kap)**2 + (2*x + 1)*fnm
    bound6 = 3*(mp.mpf('1.20293')*u**3 + mp.mpf(1)/6)**2 + 3*(u**7 + 2*mp.mpf('1.20293')*u**3 + 1)/u
    assert lhs <= bound6
    uth_s = u*lhs/kap
    assert uth_s < mp.mpf('14.71')
    # exact E (window by convexity of psi) and theta
    E = exactE(k, int(mp.floor(kap)))
    assert E <= st
    th = (E - 3*kap**2 + kap)/kap
    assert th <= 15/u and th >= -1/(2*kap)
    return dict(q=q, T=T, t=t, uth_at_s=float(uth_s), u_theta_exact=float(u*th), theta=float(th))
if __name__ == '__main__':
    random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    lo, hi, per = int(sys.argv[1]), int(sys.argv[2]), 10
    worst = 0; cnt = 0
    nmin = 6**21 if (6**21) % 2 else 6**21 + 1
    tests = [nmin, nmin + 2]
    for dec in range(lo, hi):
        for _ in range(per):
            n = random.randrange(max(10**dec, nmin), 10**(dec+1)) | 1
            tests.append(n)
    for n in tests:
        r = replay(n); cnt += 1; worst = max(worst, r['uth_at_s'])
        print(n.bit_length(), "bits q=%d T=%d t=%d u*theta(at s)=%.4f u*theta(exact E)=%.4f theta=%.3g" % (r['q'], r['T'], r['t'], r['uth_at_s'], r['u_theta_exact'], r['theta']), flush=True)
    print("samples", cnt, "all assertions pass; max u*theta at constructed s = %.4f (< 14.71)" % worst)
