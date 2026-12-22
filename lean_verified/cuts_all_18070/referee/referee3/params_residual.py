#!/usr/bin/env python3
"""Referee 3 (own code, no packet code):
 (a) C(n) by two independent methods (brute over odd x<=y, and convex per-x formula), cross-checked n<=4001;
 (b) facts (2) for 23<=n<121 (the 10^6 scan is in scan4D.cpp);
 (c) residual exhaustion for the k<=4D orders from my own derivation of the necessary conditions:
     tuples (a,b,L0,H0): 1<=a<=2D+1, 0<=b<a, a-b odd, C(a,2)<=L0<=aD, C(b,2)<=H0<=bD;
     exclusion if some index-s profile (q low-extra, i in{0,1}) has 2*Zmax < k-D, where Zmax is the
     maximal possible minimum (computed by the direct order-statistic bound, NOT the packet's f).
"""
import math, sys
def C_brute(n):
    b=10**18
    for x in range(1,n+2,2):
        for y in range(x,n+2-x+1,2):
            b=min(b,(x+y+abs(n-x*y))//2)
    return b
def C_fast(n):
    b=10**18; X=math.isqrt(2*n+1)+3
    for x in range(1,X+1,2):
        q=n//x; cands={q-2,q-1,q,q+1,q+2,q+3}
        for y in cands:
            if y>=1 and y%2==1: b=min(b,(x+y+abs(n-x*y))//2)
    return b
bad=[n for n in range(3,4002,2) if C_brute(n)!=C_fast(n)]
print("C cross-check n<=4001 mismatches:",bad)
# (b)
fails=[]; resid=[]
for n in range(23,121,2):
    k=(n-1)//2; C=C_fast(n); D=C-3
    if n<121 and not (D>=0 and k>2*D and 5*k-2*D>=(D+1)**2): fails.append(n)
    if n>=121 and not (D>=0 and k>2*D and 5*k-2*D>=(D+1)**2 and k>4*D): fails.append(("big",n))
    if k<=4*D: resid.append(n)
print("facts (2) failures for 23<=n<121:",fails[:20])
print("odd n in [23,121) with k<=4D:",resid)
# (c)
def tsmall_max(r,A,t):
    # max over integer lists of length r, sum A of (sum of t smallest).  Direct proof: if x_t<=v the
    # sum<=t*v; else entries t+1..r are >=v+1 so sum<=A-(r-t)(v+1).  Balanced list attains max of the two
    # cases' bound min(...)?  We use the rigorous upper bound max over cases = min is NOT valid; take
    # the valid bound: sum <= max( t*v , A-(r-t)*(v+1) ) where v=floor(A/r)  (both cases covered).
    if r==0: return 0
    v=A//r
    return max(t*v, A-(r-t)*(v+1))
for n in resid:
    k=(n-1)//2; C=C_fast(n); D=C-3; tuples=0; excl=0; ex=None
    for a in range(1,2*D+2):
        for b in range(0,a):
            if (a-b)%2==0: continue
            s=(a-b-1)//2; m=n-a-b
            for L0 in range(a*(a-1)//2, a*D+1):
                for H0 in range(b*(b-1)//2, b*D+1):
                    tuples+=1; M0=(a-b)*k-L0+H0; done=False
                    for i in (0,1):
                        for q in range(0,b+1):
                            t=k+i-s-2*q
                            if t<0 or t>m: continue
                            # least sum: (s+q) smallest lows (l-k), q smallest highs (k-h) = qk - (q largest h),
                            # t smallest middles.
                            lows=tsmall_max(a,L0,s+q)-(s+q)*k
                            # q largest h >= H0 - max(sum of b-q smallest h)
                            highs=q*k-(H0-tsmall_max(b,H0,b-q))
                            mids=tsmall_max(m,M0,t)
                            Z=lows+highs+mids
                            if 2*Z<k-D: done=True; break
                        if done: break
                    excl+=done
                    if not done and ex is None: ex=(a,b,L0,H0)
    print(f"n={n} k={k} C={C} D={D}: tuples={tuples} excluded={excl} first_unexcluded={ex}")
