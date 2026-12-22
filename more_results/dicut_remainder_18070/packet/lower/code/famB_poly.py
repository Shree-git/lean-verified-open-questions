"""Symbolic check for Theorem 2(ii): with y0 = m - 1/3 + 2/(9m) - 1/(3m^2),
(m-1)(m^2+1) - y0^3 >= 0 for every m >= 3, and the resulting bound on R."""
import sympy as sp
m = sp.symbols('m', positive=True)
y0 = m - sp.Rational(1, 3) + sp.Rational(2, 9) / m - sp.Rational(1, 3) / m**2
P = sp.expand(((m - 1) * (m**2 + 1) - y0**3) * 729 * m**6)
print("729 m^6 ((m-1)(m^2+1) - y0^3) =", sp.factor(P))
Q = sp.Poly(P.subs(m, m + 3), m)
print("coefficients after m -> m+3:", Q.all_coeffs())
# bound: R <= (3m^2-4m+1)/4 - (3/4) y0^2 + y0/2
B = sp.simplify((3*m**2 - 4*m + 1)/4 - sp.Rational(3, 4)*y0**2 + y0/2)
print("upper bound for R:", sp.expand(B))
print("13/(18m) - (bound + 1/3) =", sp.factor(sp.together(sp.Rational(13, 18)/m - (B + sp.Rational(1, 3)))))
