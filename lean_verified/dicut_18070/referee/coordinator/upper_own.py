# Coordinator's own check of the upper construction of PROOF.md Section 2, written from the text.
# Builds the tournament at arc level; P(T) from out-degrees by all-sizes subset-sum DP;
# for n <= 15 also by brute force over all subsets counting arcs (checks the identity).
import sys
from itertools import combinations
def E_all(k):
    best=None; arg=[]
    for s in range(0,k+1):
        if best is not None and s*s>best: break
        for t in range(0,k//(2*s+1)+3):
            c=s*s+t+abs(k-2*s*t-s-t)
            if best is None or c<best: best=c; arg=[(s,t)]
            elif c==best: arg.append((s,t))
    return best,arg
def build(k,s,t):
    n=2*k+1; lam=k-s; l=k-2*s*t-s-t; sg=1 if l>=0 else -1; e=abs(l)
    if lam<0: return None
    if sg==-1 and 2*e>(2*s+1)*t: return None
    a=2*s+1
    A=[[0]*n for _ in range(n)]
    for i in range(a):
        for d in range(1,s+1): A[i][(i+d)%a]=1
    R=2*lam+1  # circulant, vertex 0 removed; R-vertex r (1..2lam) has index a+r-1
    for x in range(1,R):
        for d in range(1,lam+1):
            y=(x+d)%R
            if y!=0: A[a+x-1][a+y-1]=1
    XR=list(range(1,lam+1)); YR=list(range(lam+1,2*lam+1))
    sel = XR[:lam-e] if sg==1 else XR+YR[:e]
    assert len(sel)==a*t
    grp={}
    for idx,x in enumerate(sel): grp[x]=idx//t if t>0 else None
    for i in range(a):
        for x in range(1,R):
            if grp.get(x)==i: A[i][a+x-1]=1
            else: A[a+x-1][i]=1
    for i in range(n):
        assert A[i][i]==0
        for j in range(i+1,n): assert A[i][j]+A[j][i]==1
    return A
def P_dp(A):
    n=len(A); k=(n-1)//2; z=[sum(r)-k for r in A]
    off=n*k
    dp=[0]*(n+1); dp[0]=1<<off  # bit (off+sum)
    for v in z:
        for j in range(n-1,-1,-1):
            if dp[j]:
                dp[j+1] |= (dp[j]<<v) if v>=0 else (dp[j]>>(-v))
    best=-1
    for j in range(n+1):
        m=dp[j]
        if not m: continue
        # least |S|: scan outward from off
        d=0
        while not ((m>>(off+d))&1 or (off-d>=0 and (m>>(off-d))&1)): d+=1
        val=j*(n-j)-2*d
        assert val%2==0
        best=max(best,val//2)
    return best
def P_brute(A):
    n=len(A); best=-1
    out=[sum(1<<j for j in range(n) if A[i][j]) for i in range(n)]
    for X in range(1<<n):
        f=0
        for i in range(n):
            if X>>i&1: f+=bin(out[i]&~X).count('1')
        size=bin(X).count('1'); b=size*(n-size)-f
        best=max(best,min(f,b))
    return best
lo,hi,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
cnt=0; neg=0; bad=0
for n in range(lo,hi+1,2):
    k=(n-1)//2; E,arg=E_all(k)
    assert (k*k+E)%2==0
    pairs = arg if mode=='min' else [(s,t) for s in range(0,k+1) for t in range(0,k+1)]
    done=False
    for (s,t) in pairs:
        A=build(k,s,t)
        if A is None: continue
        l=k-2*s*t-s-t; cost=s*s+t+abs(l)
        p=P_dp(A); cnt+=1; neg+= (l<0)
        if n<=15:
            assert P_brute(A)==p
        if mode=='min':
            if 2*p!=k*k+E: bad+=1; print("BAD",n,s,t,l,p,(k*k+E)//2)
            done=True
        else:
            if 2*p>k*k+cost: bad+=1; print("BADINEQ",n,s,t,l,p,cost)
    if mode=='min' and not done: bad+=1; print("NO VALID MINIMIZER",n,arg)
print("range",lo,hi,"mode",mode,"constructions",cnt,"with l<0",neg,"bad",bad)
