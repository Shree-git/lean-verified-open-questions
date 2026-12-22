# Re-instantiate the Section 6 constants at kappa0 (rational upper/lower bounds; sqrt rounded up).
from fractions import Fraction as F
import math, sys
def sqrt_up(x, den=10**9):
    # rational y >= sqrt(x)
    n = math.isqrt(int(x*den*den)) + 1
    y = F(n, den)
    assert y*y >= x
    return y
def run(k0):
    K=F(k0)
    al = 3 + 3/K + 1/K**2                 # D < al*kappa^2
    sa = sqrt_up(al)
    be = sa + 1/K                          # h1 <= be*kappa
    si = sa + F(1,2)/K                     # s* <= si*kappa
    rho = si**2 + si/K                     # s^2+s <= rho*kappa^2
    r = 4*K/(4*K - 2*rho)                  # k/(k-2s^2-2s) <= r
    c = {}
    c['N1/N0: kappa>=al'] = K - al
    c['N2a: 4k>2al+be^2+be/k'] = 4*K - (2*al + be**2 + be/K)
    c['N2b: 4k>=4al+be/k'] = 4*K - (4*al + be/K)
    c['N2c'] = (4*K-al)*(4*K-al-be**2-be/K) - 4*(al+1/K**2)*K
    c['pos: 4k-2rho>0'] = 4*K - 2*rho
    c['N3a: 4k>2al+rho'] = 4*K - (2*al + rho)
    c['W: rho<=kappa'] = K - rho
    c['U'] = (1-al/K)*(4*K-al-rho)/2 - al
    # (V): 6k - 1.5(al+rho) - 8al - 2 (al/3)^{3/2} r k > 0 ; (al/3)^{3/2} <= (al/3)*sqrt_up(al/3)
    g = 2*(al/3)*sqrt_up(al/3)*r
    c['V slope 6-g>0'] = 6 - g
    c['V'] = (6-g)*K - F(3,2)*(al+rho) - 8*al
    return dict(al=al,be=be,si=si,rho=rho,r=r,g=g), c
for k0 in map(int, sys.argv[1:]):
    p,c = run(k0)
    print(f"kappa0={k0} k0=4kappa0^3={4*k0**3}", {a:float(b) for a,b in p.items()})
    for a,b in c.items(): print(f"   {a:28s} {float(b):12.4f} {'OK' if b>0 or (a.startswith('N2b') and b>=0) else 'FAIL'}")
