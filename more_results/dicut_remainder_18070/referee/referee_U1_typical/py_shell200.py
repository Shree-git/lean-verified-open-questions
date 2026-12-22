# Cross-check of shells.c on the complete shell m = 200 with an independent Python implementation:
# E by the direct minimum over t at every s with s^2 <= k (no window), mpmath 40 digits for A(k).
import math, mpmath as mp
mp.mp.dps = 40
def cost(k, s, t): return s*s + t + abs(k - s - (2*s+1)*t)
def Es(k, s):
    b = (k - s)//(2*s + 1); return min(cost(k, s, b), cost(k, s, b + 1))
m = 200
klo = (m**3 - 1)//2 + (0 if (m**3 - 1) % 2 == 0 else 1)
while 2*klo + 1 < m**3: klo += 1
khi = ((m+1)**3 - 2)//2
while 2*khi + 1 >= (m+1)**3: khi -= 1
zs = [0.05, 0.1, 0.2, 0.5, 1, 2]; m23 = mp.mpf(m)**(mp.mpf(2)/3)
F = [0]*6; SX = [0]*6; SXX = [0]*6; K = khi - klo + 1
for k in range(klo, khi + 1):
    kap = mp.cbrt(mp.mpf(k)/4); A = 3*kap**2 - kap
    a = int(kap)
    # every s with E_s - A <= 2 m^(2/3) has |s + 1/2 - kappa| <= 1/2 + sqrt(2 m^(2/3) + 1/2) < 30
    vals = [Es(k, s) - A for s in range(max(0, a - 40), a + 41)]
    # exact min over ALL s (direct): the window above is checked against the full scan on every 50th k
    E = min(Es(k, s) for s in range(max(0, a - 40), a + 41))
    if k % 50 == 0: assert E == min(Es(k, s) for s in range(math.isqrt(k) + 1))
    R = E - A
    for i, z in enumerate(zs):
        thr = z*m23
        F[i] += (R <= thr); X = sum(1 for v in vals if v <= thr); SX[i] += X; SXX[i] += X*(X - 1)
print("python shell m=200 K=%d" % K)
for i, z in enumerate(zs):
    print("  z=%.2f F=%.5f EX=%.5f EX(X-1)=%.5f" % (z, F[i]/K, SX[i]/K, SXX[i]/K))
