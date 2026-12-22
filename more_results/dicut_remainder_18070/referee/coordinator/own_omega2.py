from fractions import Fraction as Fr
import mpmath as mp
mp.mp.dps = 60
def icbrt_floor(a):
    x = int(mp.floor(mp.mpf(a)**(mp.mpf(1)/3)))
    while x**3 > a: x -= 1
    while (x+1)**3 <= a: x += 1
    return x
def E_direct(k, W=3000):
    kap = icbrt_floor(k // 4); best = None
    for s in range(max(0, kap - W), min(k, kap + W) + 1):
        d = 2*s+1; b, r = divmod(k - s, d)
        v = s*s + b + min(r, d + 1 - r)
        if best is None or v < best: best = v
    return best
bad = 0; n = 0
for J in range(1, 41):
    M = 31*J**3 + 60*J**2 + 43*J + 12
    m0 = M if M % 2 else M + 1
    for m in (m0, m0+2, m0+1000, 3*m0+2*(J%2==0) if (3*m0)%2 else 3*m0+1):
        if m % 2 == 0: m += 1
        k = (m**3 + (2*J+1)**3)//2
        E = E_direct(k)
        # claimed exact: E = 3m^2/4 - m/2 + 9J^2 + 2J + 3/4
        if 4*E != 3*m*m - 2*m + 36*J*J + 8*J + 3: bad += 1; print("A mismatch", J, m, 4*E - (3*m*m - 2*m + 36*J*J + 8*J + 3))
        n += 1
print("family A exact E rows", n, "mismatch", bad)
bad = 0
for m in range(3, 3001, 2):
    N = m*(m*m - m + 1); k = (N-1)//2
    if 4*E_direct(k, W=300) != 3*m*m - 4*m + 1: bad += 1
print("family B exact E mismatches (m<=3001):", bad)
# liminf kappa (R + 1/3): family B values, and global min of kappa(R+1/3) for k <= 300000
for m in (101, 10001, 10**6+1):
    N = m*(m*m - m + 1); k = (N-1)//2
    kap = (mp.mpf(k)/4)**(mp.mpf(1)/3)
    R = mp.mpf(3*m*m - 4*m + 1)/4 - 3*kap**2 + kap
    print("B m", m, "kappa*(R+1/3) =", mp.nstr(kap*(R + mp.mpf(1)/3), 10), " 13/54 =", mp.nstr(mp.mpf(13)/54, 10))
mn = None
for k in range(1, 300001):
    E = E_direct(k, W=150)
    kap = (mp.mpf(k)/4)**(mp.mpf(1)/3)
    R = E - 3*kap**2 + kap
    assert R > -mp.mpf(1)/3
    v = kap*(R + mp.mpf(1)/3)
    if k > 1000 and (mn is None or v < mn[0]): mn = (v, k)
print("min kappa(R+1/3) for 1000<k<=300000:", mp.nstr(mn[0], 8), "at k", mn[1], "; R > -1/3 for all k <= 300000")
