# Coordinator: theta_k = (E(k) - 3 kappa^2 + kappa)/kappa for random k at several magnitudes (exact E by a window of s that provably contains a minimizer:
# for |x - kappa| > W the smooth part alone exceeds 3 kappa^2 + 1.5, the known upper bound, when 3 d^2 - |d| - 1 > 2 kappa... we take W = 2 sqrt(kappa) + 10 and also compare with the full scan for small k).
import random, sys
from math import isqrt
def icbrt(n):
    x=int(round(n**(1/3)))
    while x**3>n: x-=1
    while (x+1)**3<=n: x+=1
    return x
def E_window(k,W):
    kap=icbrt(k//4); best=None
    for s in range(max(0,kap-W),kap+W+1):
        q,r=divmod(k-s,2*s+1); c=s*s+q+min(r,2*s+2-r)
        if best is None or c<best: best=c
    return best
def E_full(k):
    best=None; s=0
    while s*s<=k+1:
        q,r=divmod(k-s,2*s+1); c=s*s+q+min(r,2*s+2-r)
        best=c if best is None or c<best else best; s+=1
    return best
random.seed(1)
for k in random.sample(range(1000,2000000),300):
    kap=(k/4)**(1/3); assert E_window(k,int(2*kap**0.5)+10)==E_full(k)
for ex in (5,7,9,11,13,15,17,19,21):
    N=int(sys.argv[1]) if ex<=15 else int(sys.argv[1])//4
    mx=-9; mn=9; tot=0
    for _ in range(N):
        k=random.randrange(10**ex,2*10**ex); kap=(k/4)**(1/3)
        E=E_window(k,int(2*kap**0.5)+10); th=(E-3*kap*kap+kap)/kap
        mx=max(mx,th); mn=min(mn,th); tot+=th
    print("k~1e%d kappa~%.0f samples %d theta min %.4f mean %.4f max %.4f"%(ex,(10**ex/4)**(1/3),N,mn,tot/N,mx)); sys.stdout.flush()
