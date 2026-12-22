# AI checks only. Builds the construction of PROOF.md section 2 for every odd n in a range,
# checks it is a tournament, and computes P(T) exactly from its out-degrees by subset-sum DP.
import sys
def Efun(k):
    best=None; s=0
    while s*s<=k+1:
        q,r=divmod(k-s,2*s+1); c=s*s+q+min(r,2*s+2-r)
        if best is None or c<best[0]: best=(c,s,q,r)
        s+=1
    return best
def build(k):
    E,s,q,r=Efun(k)
    t,ell=(q,r) if r<=s+1 else (q+1,r-(2*s+1))
    assert s*s+t+abs(ell)==E and k==2*s*t+s+t+ell
    sig,e=(1,ell) if ell>=0 else (-1,-ell)
    assert sig==1 or (e<=s and t>=1)
    a=2*s+1; lam=k-s; n=2*k+1
    N=a+2*lam; assert N==n
    A=[[0]*n for _ in range(n)]
    for i in range(a):
        for d in range(1,s+1): A[i][(i+d)%a]=1
    # R: regular tournament on 2lam+1 vertices, delete vertex 0
    R=2*lam+1
    reg=lambda u,v: ((v-u)%R) in range(1,lam+1)
    X=[u for u in range(1,R) if reg(0,u)]; Y=[u for u in range(1,R) if reg(u,0)]
    idx={u:a+i for i,u in enumerate(X+Y)}
    for u in range(1,R):
        for v in range(1,R):
            if u!=v and reg(u,v): A[idx[u]][idx[v]]=1
    chosen=(X[:lam-e] if sig==1 else X+Y[:e])
    assert len(chosen)==a*t
    grp={}
    for g in range(a):
        for u in chosen[g*t:(g+1)*t]: grp[idx[u]]=g
    for w in range(a):
        for v in range(a,n):
            if grp.get(v)==w: A[w][v]=1
            else: A[v][w]=1
    for u in range(n):
        assert A[u][u]==0
        for v in range(u+1,n): assert A[u][v]+A[v][u]==1
    deg=[sum(row) for row in A]
    return deg,E
def P_of(deg):
    n=len(deg); k=(n-1)//2
    reach=[0]*(n+1); reach[0]=1
    for c_,d in enumerate(deg):
        for c in range(min(c_+1,n),0,-1): reach[c]|=reach[c-1]<<d
    best=None
    for x in range(0,n+1):
        bits=reach[x]; tgt=x*k  # S = sum - x*k
        # nearest set bit to tgt
        lo=bits & ((1<<(tgt+1))-1); hi=bits>>tgt
        cands=[]
        if lo: cands.append(tgt-(lo.bit_length()-1))
        if hi: cands.append((hi & -hi).bit_length()-1)
        absS=min(cands)
        val=x*(n-x)-2*absS  # twice the cut value
        best=val if best is None or val>best else best
    return best
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for n in range(lo,hi+1,2):
    k=(n-1)//2
    deg,E=build(k)
    twoP=P_of(deg)
    ok= twoP==k*k+E
    print(n,k,E,twoP,'OK' if ok else 'MISMATCH',flush=True)
    if not ok: sys.exit(1)
