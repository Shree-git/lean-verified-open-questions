#!/usr/bin/env python3
"""Referee 3: explicit construction for every minimizing pair (a,b)=(2s+1,2t+1), both signs,
built as an adjacency matrix; checks tournament axioms, out-degrees from the matrix, and computes
mu = min_{|X|=k} |sum (d^+ - k)| exactly by subset-sum DP (bit-int per cardinality).
Asserts d = k - 2 mu <= C(n)-1 (upper bound) and reports d (= C-1 expected when lower bound holds).
No packet code used."""
import sys
def C_of(n):
    best=None; arg=[]
    for x in range(1,n+2,2):
        for y in range(1,n+2,2):
            if x+y>n+1+2: continue
            c=(x+y+abs(n-x*y))//2
            if best is None or c<best: best=c; arg=[(x,y)]
            elif c==best: arg.append((x,y))
    return best,arg
def regular(q):  # regular tournament on 2q+1: i -> i+1..i+q
    N=2*q+1; return [[1 if 1<=(j-i)%N<=q else 0 for j in range(N)] for i in range(N)]
def build(n,a,b):
    s,t=(a-1)//2,(b-1)//2; k=(n-1)//2
    sigma=1 if a*b<=n else -1; e=abs(n-a*b)//2
    lam=a*t+sigma*e
    if lam<0: return None,"lambda<0"
    if sigma==-1 and e>lam: return None,"e>lambda"
    W=regular(s)
    if lam>0:
        Rf=regular(lam); R=[row[1:] for row in Rf[1:]]  # delete vertex 0
        XR=list(range(0,lam)); YR=list(range(lam,2*lam))  # original 1..lam / lam+1..2lam
    else: R=[];XR=[];YR=[]
    sel = XR[:lam-e] if sigma==1 else XR+YR[:e]
    assert len(sel)==a*t
    N=a+2*lam; assert N==n
    A=[[0]*N for _ in range(N)]
    for i in range(a):
        for j in range(a): A[i][j]=W[i][j]
    for i in range(2*lam):
        for j in range(2*lam): A[a+i][a+j]=R[i][j]
    owner={v:idx//t for idx,v in enumerate(sel)} if t>0 else {}
    for w in range(a):
        for v in range(2*lam):
            if owner.get(v)==w: A[w][a+v]=1
            else: A[a+v][w]=1
    for i in range(N):
        assert A[i][i]==0
        for j in range(i+1,N): assert A[i][j]+A[j][i]==1
    deg=[sum(r) for r in A]
    # degree checks
    assert all(deg[w]==s+t for w in range(a))
    exc=[v for v in range(2*lam) if deg[a+v]!=k+s]
    assert len(exc)==e and all(deg[a+v]==k+s+sigma for v in exc)
    return deg,None
def mu_of(deg):
    n=len(deg); k=(n-1)//2
    dp=[0]*(k+1); dp[0]=1
    for x in deg:
        for j in range(k,0,-1): dp[j]|=dp[j-1]<<x
    m=dp[k]; best=None; target=k*k
    # nearest set bit to k*k
    for dist in range(0,k*k+n*n):
        if (target+dist>=0 and (m>>(target+dist))&1) or (target-dist>=0 and (m>>(target-dist))&1): return dist
N=int(sys.argv[1]); fails=0; npairs=0; eq=0
signs=set()
for n in range(3,N+1,2):
    k=(n-1)//2; C,args=C_of(n)
    ds=[]
    for (a,b) in args:
        deg,err=build(n,a,b)
        if err: print("BUILD FAIL",n,a,b,err); fails+=1; continue
        mu=mu_of(deg); d=k-2*mu; npairs+=1; ds.append(d)
        signs.add((1 if a*b<=n else -1, (a-1)//2==0, (b-1)//2==0, abs(n-a*b)==0))
        if d>C-1: print("UPPER FAIL",n,a,b,d,C); fails+=1
    eq+= all(d==C-1 for d in ds)
    if n<=41 or n%50==1: print(f"n={n} k={k} C={C} pairs={args} d_values={ds}")
print(f"orders 3..{N}: minimizing pairs built={npairs}, failures={fails}, orders with d=C-1 for all pairs={eq}")
print("cases covered (sigma, s==0, t==0, e==0):",sorted(signs))
