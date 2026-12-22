"""Check C++ records, compare small orders, and perform deterministic local search."""
import itertools as it
import random
import re
from math import comb

def ensure(ok, why):
    if not ok: raise ArithmeticError(why)

def feasible(a):
    n=len(a)
    if a[0]<0 or a[-1]>=n: return False
    total=0
    for r,d in enumerate(a,1):
        total+=d
        if total<r*(r-1)//2: return False
    return total==comb(n,2)

def target(n):
    k=n//2
    return k*k+min(s*s+t+abs(k-s-t-2*s*t) for s in range(k+1) for t in range(k+1))

def cost(a):
    # For x selected vertices with outdegree sum A, outgoing cut size A-C(x,2).
    n=len(a)
    D=[1]+[0]*n
    for j,d in enumerate(a,1):
        for i in range(j,0,-1):
            D[i]|=D[i-1]<<d
    best=0
    for x,reach in enumerate(D):
        tot=x*(n-x)
        inside=x*(x-1)//2
        mid=inside+tot//2
        low=(reach&((1<<(mid+1))-1)).bit_length()-1
        high=reach>>mid
        if low>=0:
            best=max(best,low-inside)
        if high:
            first=mid+(high&-high).bit_length()-1
            best=max(best,tot+inside-first)
    return best*2

def records(path):
    out={}
    with open(path) as f:
        for line in f:
            if not line.startswith('n='): continue
            cols=line.split()
            n,goal,best=[int(c.split('=')[1]) for c in cols[:3]]
            counts=tuple(map(int,cols[3].split('=')[1].split(',')))
            a=tuple(d for d,c in ((int(z),int(w)) for z,w in re.findall(r'(\d+)x(\d+)',line)) for _ in range(c))
            ensure(n not in out and len(a)==n and tuple(sorted(a))==a and feasible(a),line)
            ensure(target(n)==goal==best==cost(a),line)
            out[n]=(counts,a)
    return out

def small():
    rec=records('small.log')
    for n in range(3,12,2):
        hist=[0]*5
        vals=[]
        for a in it.combinations_with_replacement(range(n),n):
            if not feasible(a): continue
            runs=len(set(a))
            if runs<=5: hist[runs-1]+=1
            v=cost(a)
            if n<=9:
                brute=0
                for x in range(n+1):
                    for b in it.combinations(a,x):
                        out=sum(b)-x*(x-1)//2
                        brute=max(brute,2*min(out,x*(n-x)-out))
                ensure(v==brute,(a,v,brute))
            vals.append(v)
        ensure(tuple(hist)==rec[n][0] and min(vals)==target(n),(n,hist,rec[n]))
        print('small',n,'all',len(vals),'hist',hist,'best',min(vals))

def search(n,seed):
    # Independent degree transfers, with both concentrated and diffuse restarts.
    rng=random.Random(20261220+n)
    rev=tuple(n-1-d for d in seed[::-1])
    start=[seed,rev,tuple(range(n)),(n//2,)*n]
    cache={}
    goal=target(n)
    for row in range(40):
        state=start[row%4]
        value=cost(state)
        for step in range(250):
            a=list(state)
            for _ in range(1 if rng.random()<0.76 else rng.randint(2,4)):
                i,j=rng.sample(range(n),2)
                delta=rng.choice([1,1,2,3,rng.randint(1,n//4)])
                a[i]+=delta
                a[j]-=delta
            nxt=tuple(sorted(a))
            if nxt==state or not feasible(nxt): continue
            if nxt not in cache:
                v=cost(nxt)
                ensure(v>=goal,('COUNTEREXAMPLE',n,nxt,v,goal))
                cache[nxt]=v
            v=cache[nxt]
            if v<=value or rng.random()<(0.035 if step<100 else 0.004):
                state,value=nxt,v
    far=[v for a,v in cache.items() if len(set(a))>5]
    print('n',n,'visited',len(cache),'runs>5',len(far),'min>5',min(far),'target',goal,'ties>5',far.count(goal),flush=True)
    return len(cache),len(far),far.count(goal)

small()
r4=records('structured.log')
r5=records('structured5.log')
ensure(r4.keys()==r5.keys()==set(range(27,62,2)),'missing n')
for n in r4:
    ensure(r4[n][0]==r5[n][0][:4],('counts',n))
totals=[sum(c[i] for c,a in r5.values()) for i in range(5)]
print('structured',totals,'sum4',sum(totals[:4]),'sum5',sum(totals),flush=True)
allsearch=[search(n,r5[n][1]) for n in sorted(r5)]
print('local total, beyond five, ties beyond five:',*(sum(col) for col in zip(*allsearch)))
