"""Independent integer-only verification. Printed real numbers are interval labels."""
from math import isqrt, comb
from fractions import Fraction as F

def require(b, context):
    if not b: raise ArithmeticError(context)

def root(n):
    # upper Newton iteration with integer floor
    if n==0: return 0
    a=1<<((n.bit_length()+2)//3)
    while True:
        b=(2*a+n//(a*a))//3
        if b>=a:
            require(a**3<=n<(a+1)**3,('root',a,n))
            return a
        a=b

def cost(k,s,t):
    return s*s+t+abs(k-s-(2*s+1)*t)

def fixed(k,s):
    t=max(0,(k-s)//(2*s+1))
    return min(cost(k,s,t),cost(k,s,t+1))

def solve(k,base):
    # F >= 3*base^2-base + (s-kappa)^2 - 1/2, base=floor(kappa).
    # Since F integer this also covers base=0 (k>=1 implies kappa>1/3).
    top=fixed(k,base)
    rad=isqrt(top-3*base**2+base)+1
    low=max(0,base-rad)
    high=min(isqrt(top),base+rad)
    ans=top
    for s in range(low,high+1):
        d=2*s+1
        t=(k-s)//d
        r=k-s-t*d
        val=s*s+t+min(r,1+d-r)
        if val<ans: ans=val
    return ans

S=1<<88
D=S*S
def evaluate(k):
    a=root((k*S**3)//4)
    b=a+1
    E=solve(k,a//S)
    lo=E*D-3*b*b+b*S
    hi=E*D-3*a*a+a*S
    require(3*lo>-D,('global sharp lower',k,E,lo))
    require((3*lo+D)*(18*b+6*S)>=-3*S*D,('lower',k))
    return E,lo,hi

def fmt(num,den=D):
    sign='-' if num<0 else ''
    z=abs(num)*10**14//den
    return '%s%d.%014d'%(sign,z//10**14,z%10**14)

# Plain finite double minimum independent of the window and division rule.
for k in range(1,401):
    val=min(cost(k,s,t) for s in range(k+1) for t in range(k+1))
    require(evaluate(k)[0]==val,('literal',k,val))
print('double minimum k=1..400 PASS',flush=True)
for k in range(1,20001):
    val=min(fixed(k,s) for s in range(isqrt(k)+1))
    require(evaluate(k)[0]==val,('full s',k,val))
print('all s through sqrt(k), k=1..20000 PASS',flush=True)

def M(J): return 31*J**3+60*J**2+43*J+12
def testA(J,m):
    k=(m**3+(2*J+1)**3)//2
    E,lo,hi=evaluate(k)
    G=6*J*J+3*J
    if m>=M(J):
        require(lo>=G*D,('family A',J,m,k))
        require(4*E==3*m*m-2*m+36*J*J+8*J+3,('exact A',J,m,E))
    if m==(M(J)|1):
        require((4*G)**9>=k*k,('quarter',J,m))
        if J<=40:
            require(100*lo>(100*(9*J*J+2*J)+62)*D and 100*hi<(100*(9*J*J+2*J)+66)*D,('observed A',J))
    return k,lo>=G*D,4*E==3*m*m-2*m+36*J*J+8*J+3,lo

checked=below=below_failed=below_changed=near=0
for J in range(1,81):
    m0=M(J)|1
    for offset in range(-20,40,2):
        m=m0+offset
        k,ok,sharp,lo=testA(J,m)
        if offset<0:
            below+=1
            below_failed+=not ok
            below_changed+=not sharp
        else: checked+=1
        if offset==0:
            if J in (1,2,3,40,80): print('least odd A',J,m,k,fmt(lo),flush=True)
            for step in (1,2,J,3*J*J,6*J*J+3*J,12*J*J+6*J+2):
                for kk in k-step,k+step:
                    evaluate(kk)
                    near+=1
for J in [100,200,300,500,1000,2048]:
    testA(J,M(J)|1)
    checked+=1
print('A qualifying',checked,'below threshold',below,'below fails',below_failed,'below exact changes',below_changed,'k perturbation calls',near,flush=True)

cnt=perturb=0
minscaled=None
maxscaled=None
for m in range(3,200002,2):
    k=((m-1)*(m*m+1))//2
    E,lo,hi=evaluate(k)
    require((3*hi+D)*6*m<=13*D,('family B',m,k))
    require(4*E==3*m*m-4*m+1,('exact B',m,E))
    if m in (3,5,7,9,200001): print('B',m,k,E,fmt(lo),fmt((3*lo+D)*m,3*D),flush=True)
    L=m*(3*lo+D)
    U=m*(3*hi+D)
    minscaled=L if minscaled is None else min(minscaled,L)
    maxscaled=U if maxscaled is None else max(maxscaled,U)
    cnt+=1
    if m<2000 or m%1001==0:
        for d in (-m,-2,-1,1,2,m):
            evaluate(k+d)
            perturb+=1
print('B qualifying',cnt,'range m*(R+1/3)',fmt(minscaled,3*D),fmt(maxscaled,3*D),'perturbations',perturb,flush=True)

first=None
second=None
for k in range(1,2000001):
    E,lo,hi=evaluate(k)
    rec=(lo,hi,k,E)
    if first is None or rec<first:
        second=first
        first=rec
    elif second is None or rec<second: second=rec
require(first[1]<second[0],('ties',first,second))
print('global k=1..2000000 PASS; least k,E,R',first[2],first[3],fmt(first[0]),'runner-up lower bound k',second[2],fmt(second[0]))
print('PASS')
