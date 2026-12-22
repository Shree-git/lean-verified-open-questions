"""Symbolic checks of the identities used in PROOF.md (sympy, exact rational arithmetic)."""
import sympy as sp
x, kap, w, m, j, J = sp.symbols('x kappa w m j J', real=True)
# Lemma 2: s = x - 1/2, d = 2x, N = 8 kappa^3 + 1
s = x - sp.Rational(1, 2)
lhs = s**2 + ((8*kap**3 + 1)/(2*x) - 1)/2 - (3*kap**2 - kap)
W = x - kap
rhs = W**2*(x + 2*kap)/x - W - sp.Rational(1, 4) + 1/(4*x)
print("Lemma 2 identity:", sp.simplify(lhs - rhs) == 0)
# 2 kappa/(kappa+w) - (2 - 2w/kappa) = 2 w^2/(kappa(kappa+w))
print("factor identity:", sp.simplify(2*kap/(kap + w) - (2 - 2*w/kap) - 2*w**2/(kap*(kap + w))) == 0)
# residue identity: (m+2j)(m^2-2mj+4j^2) = m^3 + 8 j^3
print("residue identity:", sp.expand((m + 2*j)*(m**2 - 2*m*j + 4*j**2) - m**3 - 8*j**3) == 0)
r = (2*J + 1)**3 + 1
print("r - 8J^3 =", sp.expand(r - 8*J**3))
print("8(J+1)^3 - r =", sp.expand(8*(J + 1)**3 - r))
# Theorem 2(i): -1/4 - 1/(4a), a = (3k+1)/(k+1)
a = (3*kap + 1)/(kap + 1)
print("Thm 2(i):", sp.simplify(-sp.Rational(1, 4) - 1/(4*a) - (-sp.Rational(1, 3) - 1/(18*kap + 6))) == 0)
# far positive: 3 w0^2 - w0 - 1/4 at w0 = 3J/2 + 5/6
w0 = sp.Rational(3, 2)*J + sp.Rational(5, 6)
print("3w0^2 - w0 - 1/4 =", sp.expand(3*w0**2 - w0 - sp.Rational(1, 4)))
# near negative size bound: r + 8 (sqrt2 J + 1)^3 + 2(sqrt2 J + 1) <= 31J^3+60J^2+43J+12
b = sp.sqrt(2)*J + 1
gap = sp.expand(31*J**3 + 60*J**2 + 43*J + 12 - (r + 8*b**3 + 2*b))
print("M(J) - (r + 8b^3 + 2b) =", gap, " coefficients:", [sp.N(c, 6) for c in sp.Poly(gap, J).all_coeffs()])
print("M(J) - (3J+1)^3 =", sp.expand(31*J**3 + 60*J**2 + 43*J + 12 - (3*J + 1)**3))
# corollary constant
print("147^3 + 27 =", 147**3 + 27, " 24^(9/2) =", sp.N(sp.Integer(24)**sp.Rational(9, 2), 10),
      " (147^3+27)/2 =", sp.Rational(147**3 + 27, 2))
print("asymptotic constant 6*2^(2/9)/31^(2/3) =", sp.N(6*2**sp.Rational(2, 9)/31**sp.Rational(2, 3), 6))
