#!/usr/bin/env python3
"""Reverse Landau count, certificate verification by explicit balanced vectors."""
from functools import lru_cache
from itertools import accumulate
from math import isqrt
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent

def need(ok,rc,why):
    if not ok:
        print("FAIL:",why,file=sys.stderr)
        sys.exit(rc)

def cost(n):
    # Independent of C++: enumerate midpoints and opposite-parity offsets.
    return min(h+abs(h*h-u*u-n)//2 for h in range(1,(n+1)//2+1)
               for u in range(1-h%2,h,2))

def scores():
    rows=(ROOT/"scores.txt").read_text(encoding="ascii").splitlines()
    need(len(rows)==12,40,"score row count")
    for n,row in zip(range(1,24,2),rows,strict=True):
        r,total,visited,mu,B,*seq=map(int,row.split())
        k=n//2
        need(r==n and len(seq)==n and seq==sorted(seq),42,"score shape")
        need(sum(seq)==n*k and all(0<=x<n for x in seq),43,"score total")
        need(all(y>=i*(i-1)//2 for i,y in enumerate(accumulate(seq),1)),44,"Landau prefix")
        @lru_cache(None)
        def count(j,cap,rem):
            if rem<j*(j-1)//2 or rem>j*cap:return 0
            if j==0:return int(rem==0)
            return sum(count(j-1,v,rem-v) for v in range(cap+1))
        need(count(n,n-1,n*k)==total and 0<visited<=total,45,"Landau count")
        count.cache_clear()
        sums=[set() for _ in range(k+1)]
        sums[0].add(0)
        for x in seq:
            for j in range(k,0,-1):sums[j].update(y+x-k for y in sums[j-1])
        need(min(map(abs,sums[k]))==mu and B==k*(k+1)//2-mu,41,"bad small witness")
        need(2*B==k*k+cost(n)-1,46,"small-order formula mismatch")
        print(f"n={n} sequences={total} mu={mu} B={B}")

def balanced(size,total):
    if not size:
        need(total==0,47,"nonzero empty total")
        return []
    # Differences of consecutive floors, independently sorted.
    return sorted((i+1)*total//size-i*total//size for i in range(size))

def residual(n,C):
    k=n//2
    D=C-3
    data=(ROOT/f"order-{n}.txt").read_text(encoding="ascii").splitlines()
    need(data and tuple(map(int,data[0].split()))==(n,C,D),48,"order header")
    rows={}
    for line in data[1:]:
        a,b,L,H,q,i,z=map(int,line.split())
        key=(a,b,L,H)
        need(key not in rows,49,"duplicate summary")
        rows[key]=(q,i,z)
    count=len(rows)
    # Derive counts from b and s; vary excess above mandatory internal arcs.
    for b in range(2*D+1):
        for s in range(D+1):
            a=b+2*s+1
            m=n-a-b
            for r in range(b*(2*D-b+1)//2+1):
                H=b*(b-1)//2+r
                hi=balanced(b,b*k-H)
                for u in range(a*(2*D-a+1)//2+1):
                    L=a*(a-1)//2+u
                    key=(a,b,L,H)
                    need(key in rows,50,"missing summary")
                    q,i,z=rows.pop(key)
                    lo=balanced(a,L-a*k)
                    mid=balanced(m,-sum(lo)-sum(hi))
                    t=k+i-(s+q)-q
                    need(i in (0,1) and 0<=q<=b and 0<=s+q<=a and 0<=t<=m,51,"invalid profile")
                    val=sum(lo[:s+q])+sum(hi[:q])+sum(mid[:t])
                    need(z==val,52,"wrong balanced score")
                    need(2*val<k-D,53,"nonstrict exclusion")
    need(not rows,54,"extraneous summary")
    print(f"n={n} C={C} D={D} summaries={count} excluded={count} B={(k*k+C-1)//2}")
    return count

def main():
    need(len(sys.argv)==1,39,"no subset mode")
    exceptional=[]
    for n in range(23,121,2):
        k=n//2
        C=cost(n)
        D=C-3
        need(D>=0 and k>2*D and (D-k)%2==0 and (D+1)**2<=5*k-2*D,55,"incorrect range")
        if k<=4*D:exceptional.append((n,C))
    need([n for n,C in exceptional]==[23,29,31,33,39,41,71],56,"wrong residual set")
    print("RANGE PASS: 49 odd orders 23..119; 42 regular and 7 residual.")
    total=sum(residual(n,C) for n,C in exceptional)
    need(total==106845,57,"summary count")
    print(f"RESIDUAL PASS: {total} complete exclusions; no surviving summaries.")
    scores()
    print("SCORES PASS: counts, witnesses and formula through 23; C++ checks optimality.")
    for n in (4901,4903,5041,9999,10001,99723,100199,100201):
        # Independent factorizations via neighboring odd partners for each x;
        # the cap x <= floor(sqrt(n+2*C)) follows from |n-xy|<=2*C.
        k=n//2
        C=k+1
        for x in range(1,isqrt(n+2*C)+1,2):
            y=2*((n//x-1)//2)+1
            for z in (max(x,y),max(x,y+2)):
                C=min(C,(x+z+abs(n-x*z))//2)
        T=min(s+t+abs(k-s-t-2*s*t)
              for s in range(C) for t in range(C-s))
        need(T+1==C and 4*(k*k+T)==n*n-2*n+4*C-3,58,"overlap mismatch")
    print("OVERLAP PASS: eight arithmetic samples at n>=4901; general identity checked in check.py.")

if __name__=="__main__":
    try:
        main()
        sys.exit(0)
    except (OSError,TypeError,ValueError,KeyError) as exc:
        print("FAIL:",exc,file=sys.stderr)
        sys.exit(59)
