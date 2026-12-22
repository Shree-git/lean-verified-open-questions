# AI checks only. NOT A PROOF: exact theta_k = (E(k) - 3kappa^2 + kappa)/kappa, kappa = (k/4)^(1/3),
# for random k per decade (fixed seed). E(k) is exact: cost(s) = s^2 + q_s + min(r_s, 2s+2-r_s) in integers;
# s outside the window (x-kappa)^2 - (x-kappa) - 1/4 <= U - 3kappa^2 + kappa (x = s+1/2, U = an attained cost)
# are excluded, because cost(s) >= g(s) >= 3kappa^2 - kappa + (x-kappa)^2 - (x-kappa) - 1/4 (PROOF.md Section 8).
import sys, random
from mpmath import mp, mpf, cbrt, sqrt, floor, ceil
mp.dps = 60
def cost(k, s):
    q, r = divmod(k - s, 2*s + 1); return s*s + q + min(r, 2*s + 2 - r)
def E_exact(k):
    kap = cbrt(mpf(k)/4); s0 = int(floor(kap))
    w = int(kap**mpf('0.4')) + 5
    U = min(cost(k, s) for s in range(max(0, s0 - w), min(k, s0 + w) + 1))
    D = U - 3*kap**2 + kap
    rad = (1 + sqrt(2 + 4*D))/2            # |x - kappa| <= rad covers every s that can beat U
    lo = max(0, int(floor(kap - rad - 1))); hi = min(k, int(ceil(kap + rad + 1)))
    E = min(cost(k, s) for s in range(lo, hi + 1))
    return E, kap
if __name__ == '__main__':
    j0, j1, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rnd = random.Random(20261220)
    print("decade(k)  samples  min_theta (k)  max_theta (k)")
    for j in range(j0, j1):
        mn = mx = None
        for _ in range(N):
            k = rnd.randrange(10**j, 10**(j+1))
            E, kap = E_exact(k); th = (E - 3*kap**2 + kap)/kap
            if mn is None or th < mn[0]: mn = (th, k)
            if mx is None or th > mx[0]: mx = (th, k)
        print("1e%d..1e%d %d %s (%d) %s (%d)" % (j, j+1, N, mp.nstr(mn[0], 6), mn[1], mp.nstr(mx[0], 6), mx[1]), flush=True)
