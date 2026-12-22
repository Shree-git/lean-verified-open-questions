# Referee: exact E(k) on windows of k (integer arithmetic, numpy int64), max/min theta per window.
import sys, numpy as np
def scan(K,W):
    k=np.arange(K,K+W,dtype=np.int64)
    kap=(k/4.0)**(1/3)
    s0=int((K/4)**(1/3)); s1=int(((K+W)/4)**(1/3))+1; half=int(4*s1**0.5)+6
    best=np.full(W,1<<62,dtype=np.int64)
    for s in range(max(0,s0-half),s1+half+2):
        q,r=np.divmod(k-s,2*s+1)
        val=s*s+q+np.minimum(r,2*s+2-r)
        best=np.minimum(best,val)
    # safety: verify window is wide enough via psi lower bound outside window
    lo_s=max(0,s0-half); hi_s=s1+half+1
    for s in (lo_s-1,hi_s+1):
        if s>=0:
            psi=s*s+(k-s)/(2*s+1)
            assert np.all(psi>best+1e-9) or s<0, ("window too small",K,s)
    th=(best-3*kap**2+kap)/kap
    return th.min(),th.max(),best
for K in map(int,sys.argv[2:]):
    W=int(sys.argv[1])
    mn,mx,_=scan(K,W)
    print("k in [%d,%d): theta min %.4f max %.4f  kappa %.1f"%(K,K+W,mn,mx,(K/4)**(1/3)),flush=True)
