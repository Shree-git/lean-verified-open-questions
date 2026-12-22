"""Statement-only exact tests. No imported result about vanishing or analytic estimates."""
from math import gcd
from functools import lru_cache
from collections import Counter

def check(flag, reason):
    if not flag:
        raise ValueError(reason)

# Integer polynomials in ascending order. Divisor always monic.
def divmod_poly(coeff, monic):
    r=list(coeff)
    check(monic[-1]==1,'not monic')
    deg=len(monic)-1
    q=[0]*max(0,len(r)-deg)
    for i in reversed(range(deg,len(r))):
        t=i-deg
        factor=r[i]
        q[t]=factor
        for j,c in enumerate(monic):
            r[t+j]-=factor*c
    return tuple(q),tuple(r[:deg])

@lru_cache(None)
def phi(N):
    f=(-1,)+(0,)*(N-1)+(1,)
    for d in range(1,N):
        if N%d==0:
            f,rem=divmod_poly(f,phi(d))
            check(not any(rem),('bad cyclotomic division',N,d))
    check(len(f)-1==sum(gcd(i,N)==1 for i in range(N)),('degree',N))
    return f

def exact(N,exponents):
    coeff=[0]*N
    for r in exponents:
        coeff[r%N]+=1
    rem=divmod_poly(coeff,phi(N))[1]
    return not any(rem),next(((i,c) for i,c in enumerate(rem) if c),None)

def primes_of(n):
    return {p for p in range(2,n+1) if n%p==0 and all(p%i for i in range(2,p))}

def w_hyp(q,v,w):
    return q%w==0 and gcd(w,v)==1 and all(v%p==0 for p in primes_of(q//w))

def rhs_and_phase(kind,params,k0,L):
    D=2*k0+L-1
    check(L>=0,'length')
    if kind=='9.1':
        a,q,u,v,w=params
        check(a>0 and q>0 and gcd(a,q)==1 and v>=2 and gcd(u,v)==1 and
              w>0 and w%2 and w_hyp(q,v,w) and not (v==2 and q%2),params)
        N=q*v
        return L%N==0,N,lambda k:a*v*k*k+u*k
    if kind=='9.2':
        w,a=params
        check(w>0 and w%2 and gcd(a,w)==1,params)
        return L%2==0 and (L%w==0 or D%w==0),2*w,lambda k:2*a*k*k+w*k
    s,n,u,b=params[:4]
    W=2**s*n
    check(s>=0 and n>0 and n%2,params)
    if kind=='A':
        P,h=params[4:]
        check(gcd(u,W)==1 and P>=3 and gcd(P,W)==1 and gcd(P,h)==1,params)
        T=W//2 if (s==1 and b%2!=0) or (s>=2 and b%2==0) else W
        return L%(P*T)==0,P*W,lambda k:P*(u*k*k+b*k)+W*h*k
    d=params[4]
    check(kind=='B' and b%2 and ((s>=2 and gcd(u,W)==1) or
          (s==1 and gcd(u,n)==1 and u%2==0)) and d%2 and (u*d+b-W//2)%W==0,params)
    return L%W==0 or (D-d)%W==0,W,lambda k:u*k*k+b*k

examples=[
 ('9.1',(1,9,1,4,9),-2,36),
 ('9.1',(1,9,-1,4,9),-2,35),
 ('9.1',(5,18,-3,2,9),-11,36),
 ('9.1',(3,4,1,2,1),-7,1),
 ('9.1',(1,1,-1,3,1),0,3),
 ('9.1',(1,9,1,4,9),2,0),
 ('9.1',(1,9,1,4,9),-5,72),
 ('9.2',(9,-2),-5,2),
 ('9.2',(9,-2),-4,2),
 ('9.2',(9,1),-2,9),
 ('9.2',(9,1),0,18),
 ('9.2',(1,0),-1,1),
 ('9.2',(1,0),-3,2),
 ('9.2',(9,1),-1,0),
 ('A',(0,9,-1,-4,4,3),-11,36),
 ('A',(0,9,-1,-4,4,3),-11,18),
 ('A',(0,1,0,-7,3,2),-3,3),
 ('A',(0,1,0,-7,3,2),-3,1),
 ('A',(1,9,1,3,5,1),-2,45),
 ('A',(1,9,1,2,5,1),-2,45),
 ('A',(2,9,1,2,5,2),-3,90),
 ('A',(2,9,1,3,5,2),-3,90),
 ('A',(1,1,-1,1,3,1),-2,3),
 ('A',(1,1,-1,0,3,1),-2,3),
 ('A',(3,1,1,-2,3,1),-2,12),
 ('A',(0,9,-1,-4,4,3),-9,0),
 ('B',(1,9,2,3,3),-8,2),
 ('B',(1,9,2,3,-15),-8,2),
 ('B',(1,9,2,3,3),0,2),
 ('B',(1,9,2,3,3),-4,18),
 ('B',(2,9,-1,1,19),-9,2),
 ('B',(2,9,-1,1,-17),-9,2),
 ('B',(2,9,-1,1,19),0,2),
 ('B',(1,1,0,-1,-3),-5,2),
 ('B',(1,1,0,-1,1),-5,1),
 ('B',(2,1,1,1,1),0,2),
 ('B',(2,9,-1,1,19),0,0),
]
count=Counter()
for i,(typ,params,k0,L) in enumerate(examples,1):
    rhs,N,phase=rhs_and_phase(typ,params,k0,L)
    zero,wit=exact(N,(phase(k) for k in range(k0,k0+L)))
    check(zero==rhs,('mismatch',i,params,k0,L,wit))
    print(i,typ,params,k0,L,'N',N,'rhs',rhs,'zero',zero,'first nonzero coeff',wit)
    count[typ,zero]+=1
print('examples',len(examples),dict(count))
for q in range(1,121):
    for v in range(2,21):
        legal=[w for w in range(1,q+1) if w_hyp(q,v,w)]
        check(legal==[max(w for w in range(1,q+1) if q%w==0 and gcd(w,v)==1)],('w',q,v))
print('unique w cases',120*19)
tested=0
for s in range(1,5):
    for n in range(1,18,2):
        W=2**s*n
        for u in range(-10,11):
            if (s==1 and u%2==0 and gcd(u,n)==1) or (s>=2 and gcd(u,W)==1):
                for b in range(-9,10,2):
                    reps=[d for d in range(1,W,2) if (u*d+b-W//2)%W==0]
                    check(len(reps)==1,('d',s,n,u,b,reps))
                    tested+=1
print('unique odd d cases',tested)
print('PASS')
