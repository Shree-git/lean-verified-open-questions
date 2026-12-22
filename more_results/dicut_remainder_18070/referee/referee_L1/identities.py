"""Independent identity and inequality checks for the two families."""
import sympy as P
Q=P.Rational
m,u,s,t,k,K,x,w,d,J,j,z=P.symbols('m u s t k K x w d J j z')
def eq(name,L,R):
    v=P.cancel(L-R)
    if v!=0: raise ArithmeticError((name,v))
    print(name,'OK')
def pos(name,v):
    v=P.factor(v)
    if not v>0: raise ArithmeticError((name,v))
    print(name,v,'>0')
def poly(name,v,X):
    a=P.Poly(P.expand(v),X).all_coeffs()
    if not all(q>0 for q in a): raise ArithmeticError((name,a))
    print(name,a)

eq('residual',2*(k-2*s*t-s-t),2*k+1-(2*s+1)*(2*t+1))
eq('L2',(x-Q(1,2))**2+((8*K**3+1)/(2*x)-1)/2-3*K**2+K,
   (x-K)**2*(x+2*K)/x-(x-K)-Q(1,4)+1/(4*x))
eq('L3c',2*K/(K+w)-2+2*w/K,2*w*w/(K*(K+w)))
a=(3*K+1)/(K+1)
eq('T2i',-Q(1,4)-1/(4*a),-Q(1,3)-1/(18*K+6))
eq('retained smooth', w*w*(3-2*w/x)-w-Q(1,4)+1/(4*x)+Q(1,3),
    3*(w-Q(1,6))**2+(Q(1,4)-2*w**3)/x)
y0=m-Q(1,3)+2/(9*m)-1/(3*m*m)
e=(3*m*m-4*m+1)/4
eq('B cost',((m-1)/2)**2+(m*m-m)/2,e)
eq('B N-1',m*(m*m-m+1)-1,(m-1)*(m*m+1))
v=P.cancel(729*m**6*((m-1)*(m*m+1)-y0**3))
eq('B cube',v,351*m**6-648*m**5+441*m**4-359*m**3+117*m*m-54*m+27)
poly('shifted B cube',v.subs(m,u+3),u)
eq('B cost expand',e-3*y0**2/4+y0/2,
   -Q(1,3)+13/(18*m)-10/(27*m*m)+1/(9*m**3)-1/(12*m**4))
eq('B cost collect',e-3*y0**2/4+y0/2,-Q(1,3)+13/(18*m)-(40*m*m-12*m+9)/(108*m**4))
M=31*J**3+60*J**2+43*J+12
h=(2*J+1)**3
r=h+1
q=m*m-2*m*j+4*j*j
eq('cubic division',(m+2*j)*q,m**3+8*j**3)
eq('residue left',r-8*J**3,12*J**2+6*J+2)
eq('residue right',8*(J+1)**3-r,12*J**2+18*J+6)
eq('right gap',M-(3*J+1)**3,4*J**3+33*J**2+34*J+11)
b=P.sqrt(2)*J+1
eq('left gap',M-r-8*b**3-2*b,(23-16*P.sqrt(2))*J**3+(37-26*P.sqrt(2))*J)
pos('left cubic margin',23**2-2*16**2)
pos('left linear margin',37**2-2*26**2)
eq('far negative',3*b*b-Q(1,4),6*J**2+6*P.sqrt(2)*J+Q(11,4))
v=(3-2*w/K)*w*w-w-Q(1,4)
eq('far derivative',P.diff(v,w),6*w*(1-w/K)-1)
w0=3*J/2+Q(5,6)
eq('far positive',3*w0*w0-w0-Q(1,4),27*J**2/4+6*J+1)
pos('cubic loss',Q(165,100)-2*Q(7,3)**3/Q(31,2))
pos('far kappa',Q(31,2)**2/8-30)
poly('increment M minus 2',M.subs(J,J+1)-M-2,J)
eq('coarse',147**3+27,3176550)
pos('coarse margin',24**9-1588275**2)
v=6**9*Q(4,31**6)
pos('limit >.70926 (9th powers)',v-Q(70926,100000)**9)
pos('limit <.70927 (9th powers)',Q(70927,100000)**9-v)
# Sharpened family A calculations
base=3*m*m/4-m/2-Q(1,4)
eq('A competitor',((m-1)/2+j)**2+(q+2*z-1)/2,base+3*j*j-j+z)
B=7*J/4+1
goal=9*J*J+2*J+1
poly('A z!=0', M-1-r/2-B-4*B**3-goal,J)
left=3*j*j-j+r/2-4*j**3
right=3*j*j-j-r/2+4*j**3
eq('A left diff',left.subs(j,j+1)-left,-12*j*j-6*j-2)
eq('A right diff',right.subs(j,j+1)-right,12*j*j+18*j+6)
eq('A jump',right.subs(j,J+1)-left.subs(j,J),12*J+4)
eq('A exact',left.subs(j,J),goal)
U=7*J/4+Q(5,6)
eq('A far positive',3*U*U-U-Q(1,4),147*J**2/16+7*J+1)
pos('A cubic loss',Q(223,100)-2*Q(31,12)**3/Q(31,2))
poly('A least odd upper',8*(M+1)-31*h,J)
print('A least odd lower factor',P.factor(49*h-9*(M+1)))
pos('A least odd correction',Q(9,49)*(3-Q(1,147))/(6*(1+Q(1,441))**2)-Q(9,100))
print('PASS')
