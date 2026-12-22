import sys
sys.argv=[sys.argv[0],'3','3']
exec(open('upper_arc.py').read().split("lo,hi=int")[0])
import itertools
cnt=0; neg=0
for n in range(3,102,2):
    k=(n-1)//2; E,args=Ebrute(k)
    for s,t in args:
        l=k-2*s*t-s-t
        if l<0 and (2*(-l)>(2*s+1)*t): continue  # construction undefined
        A,sig,e=build(k,s,t); P,z=P_from_arcs(A); assert 2*P==k*k+E,(n,s,t); cnt+=1; neg+=(sig==-1)
        if n<=19:
            best=max(arc_cut(A,[v for v in range(n) if m>>v&1])[0] for m in range(1<<n))
            assert best==P,(n,s,t,best,P)
print("all-minimizer builds",cnt,"sigma=-1",neg,"exhaustive arc-level n<=19 agree")
# existence of an admissible minimizer for all k up to 2e5 (fast E with all minimizers)
bad=0
for k in range(1,200001):
    best=None; ok=False; L=[]
    s=0
    while s*s<=k+1:
        q,r=divmod(k-s,2*s+1)
        for t in (q,q+1):
            v=s*s+t+abs(k-2*s*t-s-t); L.append((v,s,t))
        s+=1
    E=min(v for v,_,_ in L)
    ok=any(v==E and ((k-2*s*t-s-t)>=0 or (t>=1 and -(k-2*s*t-s-t)<=s)) for v,s,t in L)
    if not ok: bad+=1
print("k<=200000 without admissible minimizer:",bad)
