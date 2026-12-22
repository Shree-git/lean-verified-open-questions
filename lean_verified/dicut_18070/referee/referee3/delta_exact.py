"""Exact constant audit and rational special cases for Theorem F. AI checks only."""
from fractions import Fraction as F
from math import ceil, floor, isqrt

def need(cond, note):
    if not cond: raise ArithmeticError(note)

def below(label, v, cap):
    bound=F(cap)
    need(v<bound,(label,v,bound))
    print(label, v, '<', bound)

e0=(1+F(3,6**4))**3
q1=e0/F('6.75')+F(1,6)
below('e0',e0,'1.00697')
below('q1',q1,'0.31585')
root=F('1.003475')
below('e0 vs sqrt cap squared',e0,root**2)
lcap=q1/3+F(1,36)+root/3
below('l1 cap',lcap,'0.46756')
below('M1',lcap,F(3,8)*6)
below('M2',36*q1*lcap,'5.32')
ycap=F('1.125')+lcap/6
below('y1 cap',ycap,'1.20293')
below('x gap factor',F('1.20293')+F(1,6**4),'1.20371')
below('degree factor',1+2*F('1.20293')/6**4+F(1,6**7),'1.00186')
below('denominator lower bound',F('0.49999'),F(1,2)-F(1,6**8))
below('u theta final',(3*F('1.20371')**2+3*F('1.00186'))/F('0.49999'),'14.71')
below('V coefficient squared',4*(F('3.2')/3)**3*F('1.094')**2,F('2.42')**2)

# Odd integer u: c,Y and slope bounds are rational. Determine ceil(s*) by
# a monotone integer search, without approximating s* or using a float.
def verify(u):
    n=u**21; k=(n-1)//2; c=u**7
    Y=F(3,4)*u**3; sc=F(c-1,2); e=(1+4*Y/c)**3
    wm=24*Y/(c*e); wp=48*Y/c; delta=F(3,u)
    q=ceil(2/(Y*wm)); lo=sc+Y; hi=sc+3*Y/2
    def slope(s): return -F(n)/(2*s+1)**2-4*s
    p=ceil(q*slope(hi))
    need(q*slope(lo)>=p>=q*slope(hi),('slope',u))
    left=floor(lo)-1; right=ceil(hi)
    while right-left>1:
        m=(left+right)//2
        if q*slope(m)>p: left=m
        else: right=m
    s0=right
    need(q*slope(s0-1)>p>=q*slope(s0),('integer start',u))
    z=2/(q*q*wm)
    t0=isqrt(floor(z)); T=t0+1+int(t0*t0<z)
    need(q*T+1<=Y/2 and q*(q*T+1)*wp<=2*delta,('M',u))
    vals=[]
    for t in range(T+1):
        s=s0+q*t
        need(0<=s<=k and Y<=s-sc<=2*Y,('domain',u,t))
        vals.append(F(k-s,2*s+1)-2*s*s-p*t)
    need(vals[0]-vals[-1]>=1,('drop',u))
    for t,(a,b) in enumerate(zip(vals,vals[1:])):
        need(q*q*t*wm<=a-b<=q*(q*T+1)*wp and a>b,('step',u,t))
    hit=min(range(T+1),key=lambda t:abs(vals[t]-round(vals[t])))
    need(abs(vals[hit]-round(vals[hit]))<=delta,('miss',u))
    s=s0+q*hit; j=round(F(k-s,2*s+1))
    cost=s*s+j+abs(k-s-(2*s+1)*j)
    # 1 = c^3-(2*kappa)^3 >= (c-2*kappa)c^2.
    kl=F(c,2)-F(1,2*c*c); kh=F(c,2)
    need((2*kl)**3<=n-1<=(2*kh)**3,('kappa',u))
    need(u*(cost-3*kl**2+kh)<=F('14.71')*kl,('bound',u))
    return T+1

tests=list(range(7,202,2))
print('PASS integer u',tests[0],tests[-1],len(tests),'points',sum(verify(u) for u in tests))
