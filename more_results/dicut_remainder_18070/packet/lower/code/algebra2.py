"""Symbolic checks (sympy, exact) for the v2 additions: Theorems 2(i) strict, 3, 4, 5 of STATEMENT.md."""
import sympy as sp
x, kap, w, u, m, j, J, z, eps = sp.symbols('x kappa w u m j J z epsilon', real=True)
R = sp.Rational
ok = True
def chk(name, cond):
    global ok
    ok = ok and bool(cond)
    print(name, bool(cond))

# Thm 2(i) strict: 1/(4(kappa+1)) - 1/(18 kappa + 6) = (14 kappa + 2)/(...)
chk("T2 strict difference", sp.simplify(1/(4*(kap+1)) - 1/(18*kap+6) - (14*kap+2)/(4*(kap+1)*(18*kap+6))) == 0)

# Thm 3 identity: Q + 1/3 + 1/(4x) = 3(w-1/6)^2 + (1/4 - 2w^3)/x with kappa = x - w
Q = w**2*(x + 2*(x - w))/x - w - R(1, 4)
chk("T3 identity", sp.simplify(Q + R(1, 3) + 1/(4*x) - (3*(w - R(1, 6))**2 + (R(1, 4) - 2*w**3)/x)) == 0)
chk("T3 cubic expansion", sp.expand(R(1, 4) - 2*(u + R(1, 6))**3 - (R(13, 54) - u/6 - u**2 - 2*u**3)) == 0)
A = 3*kap - 3
chk("T3 min of A u^2 - u/6 is -1/(432(kappa-1))", sp.simplify(-(R(1, 6))**2/(4*A) + 1/(432*(kap - 1))) == 0)

# Family B: y1 = m - 1/3 + 2/(9m) satisfies y1^3 >= (m-1)(m^2+1) for m >= 3
y1 = m - R(1, 3) + R(2, 9)/m
P1 = sp.expand((y1**3 - (m - 1)*(m**2 + 1))*729*m**3)
c1 = sp.Poly(P1.subs(m, m + 3), m).all_coeffs()
print("729 m^3 (y1^3 - (m-1)(m^2+1)) =", P1, "; after m -> m+3:", c1)
chk("y1 upper bound", all(c > 0 for c in c1))
# family B limit bound tends to 13/54
Bnd = 1/(54*m) + R(1, 4) - 2*(R(1, 6) - 1/(9*m))**3
chk("family B bound limit 13/54", sp.limit(Bnd, m, sp.oo) == R(13, 54))
print("family B bound expanded:", sp.expand(Bnd))
# w upper end < 1/6 for m >= 2: -1/(9m) + 1/(6m^2) < 0  <=> m > 3/2
chk("w < 1/6", sp.solve_univariate_inequality(-1/(9*m) + 1/(6*m**2) < 0, m, relational=False).contains(3))

# Family A exact value: F - C expansion
s = (m - 1)/2 + j
q = m**2 - 2*m*j + 4*j**2
t = (q - 1)/2 + z
C = R(3, 4)*m**2 - m/2 - R(1, 4)
chk("F - C (non-abs part)", sp.expand(s**2 + t - C - (3*j**2 - j + z)) == 0)
chk("N - d e", sp.expand(m**3 + ((2*J + 1)**3 + 1) - (m + 2*j)*(q + 2*z) - (((2*J + 1)**3 + 1) - 8*j**3 - 2*(m + 2*j)*z)) == 0)
r = (2*J + 1)**3 + 1
g_lo = 3*j**2 - j + (r - 8*j**3)/2
g_hi = 3*j**2 - j + (8*j**3 - r)/2
chk("diff j<=J-1", sp.expand(g_lo.subs(j, j + 1) - g_lo - (-12*j**2 - 6*j - 2)) == 0)
chk("diff j>=J+1", sp.expand(g_hi.subs(j, j + 1) - g_hi - (12*j**2 + 18*j + 6)) == 0)
chk("jump J -> J+1", sp.expand(g_hi.subs(j, J + 1) - g_lo.subs(j, J) - (12*J + 4)) == 0)
chk("g(J) = 9J^2 + 2J + 1", sp.expand(g_lo.subs(j, J) - (9*J**2 + 2*J + 1)) == 0)
chk("q(J) = (m-J)^2 + 3J^2", sp.expand(q.subs(j, J) - ((m - J)**2 + 3*J**2)) == 0)
M = 31*J**3 + 60*J**2 + 43*J + 12
B = R(7, 4)*J + 1
H = 9*J**2 + 2*J + 1
gapz = sp.expand(M - 1 - r/2 - 4*B**3 - H)
cz = sp.Poly(gapz, J).all_coeffs()
print("z != 0 slack M - 1 - r/2 - 4B^3 - H =", gapz)
chk("z != 0 slack positive coefficients", all(c > 0 for c in cz))
chk("3B^2 - 1/4 > H - 1/4", all(c > 0 for c in sp.Poly(sp.expand(3*B**2 - H), J).all_coeffs()))
U0 = R(7, 4)*J + R(5, 6)
chk("3U0^2 - U0 - 1/4", sp.expand(3*U0**2 - U0 - R(1, 4) - (R(147, 16)*J**2 + 7*J + 1)) == 0)
chk("2 (31/12)^3 / (31/2) < 2.23", 2*R(31, 12)**3/R(31, 2) < R(223, 100))
print("   value:", sp.N(2*R(31, 12)**3/R(31, 2), 8))
chk("147/16 J^2 + 7J + 1 - 2.23 - (H - 1/4) > 0 at J>=1 (coeffs after J->J+1)",
    all(c > 0 for c in sp.Poly(sp.expand((R(147, 16)*J**2 + 7*J + 1 - R(223, 100) - (H - R(1, 4))).subs(J, J + 1)), J).all_coeffs()))
# R on family A: R = 9J^2 + 2J + 3/4 - (3m-1) eps - 3 eps^2, kappa = m/2 + eps
kk = m/2 + eps
chk("R formula", sp.expand(C + H - (3*kk**2 - kk) - (9*J**2 + 2*J + R(3, 4) - (3*m - 1)*eps - 3*eps**2)) == 0)
# least odd m = M + 1 (M even), bounds on h/m, h = (2J+1)^3
h = (2*J + 1)**3
chk("M even (M - (J^3+J) has even coefficients, J^3+J even)", all(c % 2 == 0 for c in sp.Poly(sp.expand(M - J**3 - J), J).all_coeffs()))
chk("31 h - 8 (M+1) < 0", all(c < 0 for c in sp.Poly(sp.expand(31*h - 8*(M + 1)), J).all_coeffs()))
chk("49 h - 9 (M+1) = (J-1)(113J^2+161J+68)", sp.expand(49*h - 9*(M + 1) - (J - 1)*(113*J**2 + 161*J + 68)) == 0)
lowA = (3 - R(1, 147))*R(9, 49)/(6*(1 + R(1, 441))**2)
chk("A lower > 0.09", lowA > R(9, 100))
print("   A lower bound value:", sp.N(lowA, 8))
print("asymptotic constant 9*2^(2/9)/31^(2/3) =", sp.N(9*2**R(2, 9)/31**R(2, 3), 8))
print("ALL", ok)
