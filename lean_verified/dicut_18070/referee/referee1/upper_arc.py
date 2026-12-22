# Referee's own arc-level construction of the Section 2 tournaments; P(T) computed from the arc matrix.
import sys, random, itertools
def Ebrute(k):
    best=None; arg=None
    for s in range(0,k+1):
        if s*s>k+5: break
        for t in range(0,k+1):
            v=s*s+t+abs(k-2*s*t-s-t)
            if best is None or v<best: best=v; arg=[(s,t)]
            elif v==best: arg.append((s,t))
            if 2*s*t+s+t>k+2*s+2: break
    return best,arg
def build(k,s,t):
    l=k-2*s*t-s-t; sig=1 if l>=0 else -1; e=abs(l)
    lam=k-s; a=2*s+1
    assert lam>=0
    W=list(range(a)); Rv=list(range(a,a+2*lam))   # R vertices r=1..2lam of circulant on 2lam+1 (vertex 0 deleted)
    n=a+2*lam; assert n==2*k+1
    A=[[0]*n for _ in range(n)]
    for i in range(a):
        for d in range(1,s+1): A[i][(i+d)%a]=1
    N=2*lam+1
    for x in range(1,N):
        for d in range(1,lam+1):
            y=(x+d)%N
            if y!=0: A[a+x-1][a+y-1]=1
    X_R=[a+x-1 for x in range(1,lam+1)]; Y_R=[a+x-1 for x in range(lam+1,2*lam+1)]
    if sig==1: assert e<=len(X_R); sel=X_R[:len(X_R)-e]
    else:
        assert e<=len(Y_R); sel=X_R+Y_R[:e]
    assert len(sel)==(2*s+1)*t, (k,s,t,len(sel))
    grp={}
    for idx,v in enumerate(sel): grp[v]=idx//t if t>0 else None
    for i in W:
        for v in Rv:
            if v in grp and grp[v]==i: A[i][v]=1
            else: A[v][i]=1
    for u in range(n):
        assert A[u][u]==0
        for v in range(u+1,n): assert A[u][v]+A[v][u]==1
    return A,sig,e
def P_from_arcs(A):
    n=len(A); k=(n-1)//2
    out=[sum(r) for r in A]
    z=[o-k for o in out]
    off=k*n
    reach=[0]*(n+1); reach[0]=1<<off
    for zi in z:
        for x in range(n-1,-1,-1):
            if reach[x]:
                sh=reach[x]<<zi if zi>=0 else reach[x]>>(-zi)
                reach[x+1]|=sh
    best=-1; arg=None
    for x in range(n+1):
        m=reach[x]; S=-off
        # min |S|: scan bits near 0
        bits=bin(m)[2:][::-1]
        mn=min(abs(i-off) for i,c in enumerate(bits) if c=='1')
        val=(x*(n-x)-2*mn)//2
        if val>best: best=val
    return best,z
def arc_cut(A,X):
    n=len(A); Xs=set(X); Y=[v for v in range(n) if v not in Xs]
    exy=sum(A[u][v] for u in X for v in Y); eyx=sum(A[v][u] for u in X for v in Y)
    return min(exy,eyx), exy-eyx
lo,hi=int(sys.argv[1]),int(sys.argv[2]); random.seed(7)
nneg=0
for n in range(lo,hi+1,2):
    k=(n-1)//2
    E,args=Ebrute(k)
    # choose a minimizer with t>=1 and e<=s when sigma=-1, as Section 2 prescribes
    cand=[(s,t) for (s,t) in args if (k-2*s*t-s-t)>=0 or (t>=1 and -(k-2*s*t-s-t)<=s)]
    assert cand, (n,args)
    s,t=cand[0]
    A,sig,e=build(k,s,t)
    if sig==-1: nneg+=1
    P,z=P_from_arcs(A)
    # identity check at arc level on random subsets
    for _ in range(30):
        X=[v for v in range(n) if random.random()<0.5]
        c,d=arc_cut(A,X); assert d==2*sum(z[v] for v in X)
    ok = 2*P==k*k+E
    print(n,"k",k,"E",E,"(s,t)",(s,t),"sigma",sig,"e",e,"P(T)",P,"(k^2+E)/2",(k*k+E)/2,"OK" if ok else "MISMATCH",flush=True)
    assert ok
print("sigma=-1 orders:",nneg)
