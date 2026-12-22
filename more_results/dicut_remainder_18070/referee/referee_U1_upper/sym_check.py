# Symbolic checks of the identities in PROOF.md (independent; sympy).
import sympy as sp
c, y, L, x, kap, s, t, q = sp.symbols('c y L x kappa s t q', positive=True)
n = c**3; k = (n - 1)/2
f = lambda S: (k - S)/(2*S + 1)
F = lambda S: f(S) - 2*S**2
sc = (c - 1)/2
lhs = F(sc + y); rhs = F(sc) + (2 - 3*c)*y - 4*y**3/(c + 2*y)
print("F identity:", sp.simplify(lhs - rhs) == 0)
print("f = n/(2d) - 1/2:", sp.simplify(f(s) - (n/(2*(2*s+1)) - sp.Rational(1, 2))) == 0)
A = lambda Y: F(sc + Y) - sp.Symbol('p')/q*(sc + Y)
sd = sp.simplify(A(2*L) - 2*A(L) + A(0) + (24*c + 32*L)*L**3/((c + 4*L)*(c + 2*L)))
print("second difference:", sd == 0)
K = 4*kap**3
g = (x - sp.Rational(1, 2))**2 + (K - (x - sp.Rational(1, 2)))/(2*x)
print("g identity:", sp.simplify(g - 3*kap**2 + kap - ((x-kap)**2*(x+2*kap)/x - (x-kap) - sp.Rational(1,4) + 1/(4*x))) == 0)
h = 4*y**3/(c + 2*y); hp = sp.diff(h, y)
print("h' =", sp.factor(hp), "; 12y^2/c - h' numerator:", sp.factor(sp.together(12*y**2/c - hp)))
print("c-2kappa identity: (c-2k)(c^2+2ck+4k^2) - (c^3-8k^3) =", sp.expand((c-2*kap)*(c**2+2*c*kap+4*kap**2) - (c**3 - 8*kap**3)))
v = sp.symbols('v', positive=True)
print("phi'(v) =", sp.diff(48/v**2 + 216*v, v), "; zero at v^3 =", sp.Rational(96, 216))
