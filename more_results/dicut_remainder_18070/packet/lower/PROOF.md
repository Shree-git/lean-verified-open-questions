# Proofs for STATEMENT.md (version 2)

AI checks only; not Lean-verified. The identities marked (sympy) are checked symbolically by
code/algebra.py and code/famB_poly.py (outputs logs/algebra.log, logs/famB_poly.log).

Notation as in STATEMENT.md: N = 2k + 1, 8 kappa^3 = N - 1, and for integers s, t >= 0

    F(s, t) = s^2 + t + |N - d e| / 2,   d = 2s + 1,   e = 2t + 1,

so E(k) = min F and R(k) = E(k) - (3 kappa^2 - kappa).

## 1. A lower bound for every fixed s

For fixed s let e0 = N/d (a positive rational) and

    D_s = min over all odd integers e (of any sign) of |N - d e|   ( = dist(N, d(2Z+1)) ).

Lemma 1. For every integer t >= 0: t + |N - d e|/2 >= (e0 - 1)/2 + (s/d) D_s.

Proof. Write |N - d e| = d |e0 - e|. Since e >= e0 - |e0 - e|,

    t + |N - d e|/2 = (e - 1)/2 + (d/2)|e0 - e|
                    >= (e0 - 1)/2 - |e0 - e|/2 + (d/2)|e0 - e|
                    =  (e0 - 1)/2 + s |e0 - e|,

because (d - 1)/2 = s. Finally |e0 - e| = |N - d e|/d >= D_s/d. QED

Lemma 2 (sympy). Put x = d/2 = s + 1/2 and w = x - kappa. Then

    s^2 + (N/d - 1)/2 - (3 kappa^2 - kappa) = Q + 1/(4x),
    Q := w^2 (x + 2 kappa)/x - w - 1/4.

Proof. s^2 = x^2 - x + 1/4 and (N/d - 1)/2 = (8 kappa^3 + 1)/(4x) - 1/2 = 2 kappa^3/x + 1/(4x) - 1/2.
So the left side is x^2 + 2 kappa^3/x - 3 kappa^2 - (x - kappa) - 1/4 + 1/(4x), and
x^2 + 2 kappa^3/x - 3 kappa^2 = (x^3 - 3 kappa^2 x + 2 kappa^3)/x = (x - kappa)^2 (x + 2 kappa)/x. QED

Combining Lemmas 1 and 2, for all s, t >= 0:

    (*)   F(s, t) - (3 kappa^2 - kappa) >= Q_s + 1/(4x) + (s/d) D_s >= Q_s + (1/2)(1 - 1/d) D_s,

where Q_s is Q evaluated at x = s + 1/2, and s/d = (1/2)(1 - 1/d). All three terms 1/(4x), s/d, D_s are >= 0.

Lemma 3 (elementary bounds on Q; kappa > 0, x > 0, so w > -kappa). Write Q = c w^2 - w - 1/4 with
c = (x + 2 kappa)/x = 1 + 2 kappa/x.

(a) c >= 1, hence Q >= w^2 - w - 1/4 >= -1/2 (the minimum of w^2 - w over the reals is -1/4).
(b) If w <= 0 then x <= kappa, so c >= 3 and Q >= 3 w^2 - w - 1/4 >= 3 w^2 - 1/4 >= -1/4.
(c) If w >= 0 then c = 1 + 2 kappa/(kappa + w) >= 3 - 2w/kappa, by the identity (sympy)
    2 kappa/(kappa + w) - (2 - 2w/kappa) = 2 w^2 / (kappa (kappa + w)) >= 0.
(d) If w >= 1 then Q >= w^2 - w - 1/4 >= -1/4.

## 2. Proof of Theorem 2 (sharp lower constant)

(i) Fix k >= 1 and any s, t. By the first inequality in (*),
F(s, t) - (3 kappa^2 - kappa) >= Q_s + 1/(4x). If w <= 0 or w >= 1, Lemma 3(b),(d) give Q_s >= -1/4, so this
is >= -1/4 > -1/3. If 0 < w < 1 then x = kappa + w < kappa + 1, so
c = 1 + 2 kappa/x > 1 + 2 kappa/(kappa + 1) = (3 kappa + 1)/(kappa + 1) =: a, and
Q_s >= a w^2 - w - 1/4 >= -1/(4a) - 1/4 = -1/3 - 1/(18 kappa + 6) (sympy). Also 1/(4x) > 1/(4 kappa + 4). Hence

    F(s, t) - (3 kappa^2 - kappa) > -1/3 - 1/(18 kappa + 6) + 1/(4 kappa + 4) > -1/3,

because 1/(4 kappa + 4) - 1/(18 kappa + 6) = (14 kappa + 2)/((4 kappa + 4)(18 kappa + 6)) > 0 (sympy).
Taking the minimum over the finitely many relevant (s, t) (F is an integer >= s^2 + t, and F(0, 0) = k),
R(k) > -1/3. QED

(ii) Let m >= 3 be odd and N = m(m^2 - m + 1); N is odd, so k = (N - 1)/2 is an integer. Take
s = (m - 1)/2 and t = (m^2 - m)/2, so d = m, e = m^2 - m + 1 and d e = N. Then

    E(k) <= s^2 + t = (m^2 - 2m + 1)/4 + (2m^2 - 2m)/4 = (3m^2 - 4m + 1)/4.

Let y = 2 kappa = (N - 1)^(1/3) = ((m - 1)(m^2 + 1))^(1/3), and y0 = m - 1/3 + 2/(9m) - 1/(3m^2).
Claim y >= y0. Indeed (sympy, logs/famB_poly.log)

    729 m^6 ((m - 1)(m^2 + 1) - y0^3) = 351 m^6 - 648 m^5 + 441 m^4 - 359 m^3 + 117 m^2 - 54 m + 27,

and after the substitution m = 3 + u this polynomial has the coefficients
351, 5670, 38106, 136153, 272205, 287901, 125361 (all positive), so it is positive for m >= 3; also y0 > 0.
Since 3 kappa^2 - kappa = (3/4) y^2 - y/2 is increasing for y >= 1/3 and y >= y0 >= 1/3,

    R(k) <= (3m^2 - 4m + 1)/4 - (3/4) y0^2 + y0/2
          = -1/3 + 13/(18m) - 10/(27 m^2) + 1/(9 m^3) - 1/(12 m^4)      (sympy)
          = -1/3 + 13/(18m) - (40 m^2 - 12 m + 9)/(108 m^4)              (sympy)
          <= -1/3 + 13/(18m),

since 40 m^2 - 12 m + 9 > 0. QED

(iii) By (i), R(k) > -1/3 for every k, so the infimum is >= -1/3 and is not attained. By (ii) applied to
m = 3, 5, 7, ... (distinct k tending to infinity), liminf R(k) <= -1/3. Hence inf = liminf = -1/3. QED

Remark. Item 236 shows R(k) >= -1/2 and gives an example with R near -1/4. Version 1 of this packet left open
whether R(k) < -1/3 can occur; keeping the term 1/(4x) in (*), as above, excludes it.

## 2b. Proof of Theorem 3 (next order of the lower side)

Lemma 4 (sympy). With kappa = x - w,

    Q + 1/3 + 1/(4x) = 3 (w - 1/6)^2 + (1/4 - 2 w^3)/x.

Proof. Q = w^2 (x + 2 kappa)/x - w - 1/4 = 3 w^2 - 2 w^3/x - w - 1/4, since 2 kappa w^2/x = 2 w^2 - 2 w^3/x.
So Q + 1/3 = 3 w^2 - w + 1/12 - 2 w^3/x = 3 (w - 1/6)^2 - 2 w^3/x. Add 1/(4x). QED

(i) Let kappa >= 3. Fix s, t. By (*), kappa (F(s, t) - 3 kappa^2 + kappa + 1/3) >= kappa (Q_s + 1/3 + 1/(4x)).
- If w <= 0 or w >= 1: Q_s >= -1/4 (Lemma 3(b),(d)), so the right side is >= kappa/12 >= 1/4 > 13/54.
- If 0 < w < 1: x = kappa + w lies in (kappa, kappa + 1), so kappa/x lies in (kappa/(kappa + 1), 1). Put
  v = 1/4 - 2 w^3. If v >= 0 then (kappa/x) v >= (kappa/(kappa + 1)) v = v - v/(kappa + 1) >= v - 1/(4 kappa + 4)
  (as v <= 1/4); if v < 0 then (kappa/x) v >= v. In both cases (kappa/x) v >= v - 1/(4 kappa + 4). With
  u = w - 1/6 (so -1/6 < u < 5/6), Lemma 4 gives
      kappa (Q_s + 1/3 + 1/(4x)) >= 3 kappa u^2 + v - 1/(4 kappa + 4),
  and v = 13/54 - u/6 - u^2 - 2 u^3 (sympy). Since |u| < 1, -u^2 - 2u^3 >= -3 u^2. So the right side is
      >= 13/54 + 3 (kappa - 1) u^2 - u/6 - 1/(4 kappa + 4) >= 13/54 - 1/(432 (kappa - 1)) - 1/(4 kappa + 4),
  using A u^2 - u/6 >= -1/(144 A) with A = 3 (kappa - 1) > 0 (sympy).
In both cases the bound of (i) holds for F(s, t); take the minimum over (s, t). QED

(ii) Let m >= 3 be odd, k as in Theorem 2(ii), y = 2 kappa, and take the same (s, t) as there, so x = m/2
and w = (m - y)/2. Because d e = N we have D_s = 0 and equality in Lemma 1 (e = e0), so by Lemma 2
F(s, t) - (3 kappa^2 - kappa) = Q_s + 1/(4x) exactly, and by Lemma 4

    kappa (R(k) + 1/3) <= kappa (Q_s + 1/3 + 1/(4x)) = 3 kappa u^2 + (kappa/x) v,  u = w - 1/6, v = 1/4 - 2 w^3.

Bounds on y. From Theorem 2(ii), y >= y0 = m - 1/3 + 2/(9m) - 1/(3m^2). Also y <= y1 := m - 1/3 + 2/(9m),
because 729 m^3 (y1^3 - (m - 1)(m^2 + 1)) = 378 m^3 + 162 m^2 - 36 m + 8, whose coefficients after m = 3 + u are
378, 3564, 11142, 11564, all positive (sympy). Hence u = -(y - m + 1/3)/2 lies in [-1/(9m), -1/(9m) + 1/(6m^2)],
so |u| <= 1/(9m) and 1/6 - 1/(9m) <= w < 1/6 (the upper end since 1/(6m^2) < 1/(9m) for m >= 2).
Therefore v > 0, kappa/x = y/m < 1, kappa = y/2 < m/2, and

    kappa (R(k) + 1/3) <= 3 (m/2) / (81 m^2) + 1/4 - 2 (1/6 - 1/(9m))^3
                        = 13/54 + 1/(27 m) - 1/(81 m^2) + 2/(729 m^3)      (sympy). QED

(iii) By (i), liminf kappa (R + 1/3) >= 13/54; by (ii) along m = 3, 5, 7, ... it is <= 13/54. On the family,
kappa/m = y/(2m) -> 1/2, so m (R + 1/3) = (m/kappa) kappa (R + 1/3) -> 2 * 13/54 = 13/27. QED


## 3. Proof of Theorem 1

Fix J >= 1 and odd m >= M(J) = 31 J^3 + 60 J^2 + 43 J + 12. Put r = (2J + 1)^3 + 1, so N = m^3 + r
(odd, since m^3 and (2J+1)^3 are odd) and k = (N - 1)/2 = (m^3 + (2J+1)^3)/2. Target value:
G := 6 J^2 + 3 J. By (*), it suffices to show Q_s + (1/2)(1 - 1/d) D_s >= G for every s >= 0.

Step 0 (kappa is just above m/2). y = 2 kappa = (m^3 + (2J+1)^3)^(1/3) >= m. Put eps = kappa - m/2 >= 0.
Since (m + delta)^3 >= m^3 + 3 m^2 delta for delta >= 0, we get 2 eps <= (2J+1)^3/(3 m^2), and
(2J+1)^3 <= 27 J^3 <= m gives eps <= 1/(6m) <= 1/6. Also kappa >= m/2 >= 15.5 J^3 >= 15.5.

Step 1 (residues). For s >= 0 write j = s - (m - 1)/2, an integer with j >= -(m - 1)/2. Then
d = m + 2j, x = m/2 + j and w = j - eps. By the identity (sympy)
(m + 2j)(m^2 - 2mj + 4j^2) = m^3 + 8 j^3,

    N = d q + rho_j,   q = m^2 - 2mj + 4j^2 (odd, because m is odd),   rho_j = r - 8 j^3.

The odd multiples of d are exactly d q + 2dZ, hence D_s = dist(rho_j, 2dZ). In particular, if |rho_j| <= d
then D_s = |rho_j|: the distance to 0 is |rho_j| and to every other point of 2dZ it is >= 2d - |rho_j| >= |rho_j|.

Step 2 (|rho_j| is never small). For every integer j, |rho_j| >= 12 J^2 + 6 J + 2. Indeed:
if j <= J then 8 j^3 <= 8 J^3 and rho_j >= r - 8 J^3 = 12 J^2 + 6 J + 2 (sympy);
if j >= J + 1 then -rho_j = 8 j^3 - r >= 8 (J + 1)^3 - r = 12 J^2 + 18 J + 6 (sympy).

Let a = ceil(3J/2) and b = ceil(sqrt(2) J); so a <= (3J + 1)/2 and b <= sqrt(2) J + 1.

Step 3 (near region, -b <= j <= a). First, |rho_j| <= d.
- If 0 <= j <= a: d >= m, and r - 8 a^3 <= rho_j <= r, so |rho_j| <= max(r, 8 a^3) <= max(r, (3J + 1)^3).
  Both are <= m: r = 8J^3 + 12J^2 + 6J + 2 < M(J), and M(J) - (3J + 1)^3 = 4J^3 + 33J^2 + 34J + 11 > 0 (sympy).
- If -b <= j < 0: d = m - 2|j| >= m - 2b and 0 < rho_j = r + 8|j|^3 <= r + 8 b^3. So it suffices that
  r + 8 (sqrt(2) J + 1)^3 + 2 (sqrt(2) J + 1) <= M(J). The difference M(J) minus the left side equals
  (23 - 16 sqrt(2)) J^3 + (37 - 26 sqrt(2)) J (sympy), with 23 - 16 sqrt(2) = 0.3725... > 0 and
  37 - 26 sqrt(2) = 0.2304... > 0.
Hence D_s = |rho_j| >= 12 J^2 + 6 J + 2 by Steps 1 and 2. With Q_s >= -1/2 (Lemma 3(a)) and |rho_j|/d <= 1:

    Q_s + (1/2)(1 - 1/d) D_s >= -1/2 + |rho_j|/2 - |rho_j|/(2d) >= -1/2 + (6 J^2 + 3 J + 1) - 1/2 = G.

Step 4 (far negative, j <= -b - 1). Then w = j - eps <= -b - 1 <= -(sqrt(2) J + 1) < 0, and by Lemma 3(b)
Q_s >= 3 w^2 - 1/4 >= 3 (sqrt(2) J + 1)^2 - 1/4 = 6 J^2 + 6 sqrt(2) J + 11/4 > G. The D term is >= 0.

Step 5 (far positive, j >= a + 1). Then w >= a + 1 - eps >= 3J/2 + 1 - 1/6 = w0 := 3J/2 + 5/6 >= 1.
- If w <= kappa/2: by Lemma 3(c), Q_s >= g(w) := (3 - 2w/kappa) w^2 - w - 1/4. On [1, kappa/2],
  g'(w) = 6w (1 - w/kappa) - 1 >= 3w - 1 > 0, so g is increasing there and (when w0 <= kappa/2)
  Q_s >= g(w0) = 3 w0^2 - w0 - 1/4 - 2 w0^3/kappa = (27/4) J^2 + 6 J + 1 - 2 w0^3/kappa (sympy).
  Now w0 <= (3/2 + 5/6) J = (7/3) J, so w0^3 <= (343/27) J^3 < 12.71 J^3, and kappa >= 15.5 J^3, so
  2 w0^3/kappa < 25.42/15.5 < 1.65. Thus Q_s > (27/4) J^2 + 6 J - 0.65 > 6 J^2 + 3 J = G.
  (If w0 > kappa/2, every w in this step falls in the next case.)
- If w > kappa/2: by Lemma 3(a), Q_s >= w^2 - w - 1/4, which is increasing for w >= 1/2, so
  Q_s > kappa^2/4 - kappa/2 - 1/4 >= kappa^2/8 (true for kappa >= 5) >= (15.5)^2 J^6/8 > 30 J^6 >= G.
The D term is >= 0.

Steps 3, 4, 5 cover every integer j >= -(m - 1)/2, that is every s >= 0. So F(s, t) - (3 kappa^2 - kappa) >= G
for all s, t >= 0, and R(k) >= 6 J^2 + 3 J. QED

Lemma 5 (size of k_J). M(J + 1) - M(J) > 2, so m_J and k_J are strictly increasing in J. We have
m_J <= M(J) + 1 = 31 J^3 + 60 J^2 + 43 J + 13 <= 147 J^3 for J >= 1, so
2 k_J = m_J^3 + (2J + 1)^3 <= 147^3 J^9 + 27 J^3 <= 3176550 J^9, that is k_J <= 1588275 J^9 < 24^(9/2) J^9
(24^(9/2) = 1625363.8...). Hence k_J^(2/9) < 24 J^2. Also m_J = 31 J^3 (1 + O(1/J)) and
k_J = (m_J^3/2)(1 + O(J^-6)), so k_J^(2/9) = 2^(-2/9) 31^(2/3) J^2 (1 + O(1/J)). QED
(With Theorem 1 alone this gives R(k_J) > 6 J^2 > (1/4) k_J^(2/9), the version 1 corollary.)

## 3b. Proof of Theorem 4 (exact E on the family of Theorem 1)

Keep the notation of Section 3: s = (m - 1)/2 + j, d = m + 2j, q = m^2 - 2mj + 4j^2 (odd), rho_j = r - 8 j^3,
r = (2J + 1)^3 + 1, N = d q + rho_j. Every odd e is e = q + 2z with z an integer (t = (e - 1)/2 >= 0 means
e >= 1). Put C = (3m^2 - 2m - 1)/4 and H = 9 J^2 + 2 J + 1. Direct expansion (sympy) gives

    F(s, t) - C = 3 j^2 - j + z + (1/2) |rho_j - 2 d z|.

Upper bound. Take j = J, z = 0: then q = (m - J)^2 + 3 J^2 >= 1 (sympy), so e = q is allowed, and
F - C = 3J^2 - J + (r - 8J^3)/2 = 9 J^2 + 2 J + 1 = H (sympy). So E <= C + H = (3m^2 - 2m + 3)/4 + 9J^2 + 2J.

Lower bound: we show F(s, t) - C >= H for all s, t >= 0. Put B = 7J/4 + 1.

(a) z = 0 (any j). Let g(j) = 3 j^2 - j + |rho_j|/2. For j <= J, rho_j > 0 (Step 2 of Section 3) and
g(j + 1) - g(j) = -12 j^2 - 6 j - 2 < 0 for j <= J - 1; for j >= J + 1, rho_j < 0 and
g(j + 1) - g(j) = 12 j^2 + 18 j + 6 > 0; and g(J + 1) - g(J) = 12 J + 4 > 0 (all sympy). So g has its
minimum over the integers at j = J, where g(J) = H.

(b) z != 0 and |j| <= B. By the triangle inequality |rho_j - 2dz| >= 2d|z| - |rho_j|, and z >= -|z|, so
F - C >= 3j^2 - j + (d - 1)|z| - |rho_j|/2 >= 3j^2 - j + (d - 1) - |rho_j|/2, as d - 1 = 2s >= 0 and |z| >= 1.
Here 3j^2 - j + d - 1 = j(3j + 1) + m - 1 >= m - 1 (j(3j+1) >= 0 for every integer j), and
|rho_j| <= r + 8 |j|^3 <= r + 8 B^3. So F - C >= m - 1 - r/2 - 4 B^3, and (sympy)
M(J) - 1 - r/2 - 4B^3 - H = 89J^3/16 + 33J^2/4 + 17J + 5 > 0; as m >= M(J), F - C > H.

(c) |j| > B (any z). Since kappa >= m/2 >= 1/6 and y -> 3y^2 - y is increasing for y >= 1/6,
3 kappa^2 - kappa >= 3m^2/4 - m/2 = C + 1/4. So it suffices to show F - (3 kappa^2 - kappa) >= H - 1/4, and by
(*) it suffices to show Q_s >= H - 1/4.
- j < -B: w = j - eps < -B < 0, so by Lemma 3(b) Q_s >= 3 w^2 - 1/4 > 3 B^2 - 1/4, and
  3B^2 - H = 3J^2/16 + 17J/2 + 2 > 0 (sympy).
- j > B: w = j - eps > B - 1/6 =: U0 = 7J/4 + 5/6 >= 1. If w <= kappa/2, then as in Step 5 of Section 3,
  Q_s >= g5(w) := (3 - 2w/kappa) w^2 - w - 1/4, g5 is increasing on [1, kappa/2], and
  Q_s >= g5(U0) = 147J^2/16 + 7J + 1 - 2 U0^3/kappa (sympy). Since U0 <= 31J/12 and kappa >= 31J^3/2,
  2 U0^3/kappa <= 2 (31/12)^3/(31/2) = 2.2245... < 2.23, and 147J^2/16 + 7J + 1 - 2.23 - (H - 1/4) =
  3J^2/16 + 5J - 1.98 > 0 for J >= 1 (sympy). If w > kappa/2, then Q_s > kappa^2/8 > 30 J^6 > H as in Step 5.
Cases (a), (b), (c) cover all (j, z), so E = C + H. QED

The formula for R. With kappa = m/2 + eps, 3 kappa^2 - kappa = 3m^2/4 - m/2 + (3m - 1) eps + 3 eps^2, so
R(k) = 9J^2 + 2J + 3/4 - A with A = (3m - 1) eps + 3 eps^2 (sympy). From Step 0 of Section 3, 0 < eps <= 1/(6m)
(eps > 0 because (2J+1)^3 > 0). Hence 0 < A <= (3m - 1)/(6m) + 3/(36 m^2) < 1/2, which gives
9J^2 + 2J + 1/4 < R(k) < 9J^2 + 2J + 3/4.

Proof of Corollary 1. M(J) - (J^3 + J) has even coefficients and J^3 + J = J(J^2 + 1) is even, so M(J) is even
and m_J = M(J) + 1. Monotonicity is in Lemma 5. Put h = (2J + 1)^3, so (m + 2 eps)^3 = m^3 + h.
- Upper bound for A: since eps <= 1/3, A = (3m - 1) eps + 3 eps^2 <= 3 m eps, and 2 eps <= h/(3 m^2) (Step 0), so
  A <= h/(2m). For m = M(J) + 1, 31 h - 8 m = -108 J^2 - 158 J - 73 < 0 (sympy), so h/m < 8/31 and A < 4/31 < 0.13.
- Lower bound for A: h = (m + 2eps)^3 - m^3 = 2 eps ((m + 2eps)^2 + (m + 2eps) m + m^2) <= 6 eps (m + 2 eps)^2
  <= 6 eps (m + 1/3)^2, so eps >= h/(6 (m + 1/3)^2) and A >= (3m - 1) eps >= (3 - 1/m)(h/m)/(6 (1 + 1/(3m))^2).
  For m = M(J) + 1: 49 h - 9 m = (J - 1)(113 J^2 + 161 J + 68) >= 0 (sympy), so h/m >= 9/49, and m >= 147, so
  A >= (3 - 1/147)(9/49)/(6 (1 + 1/441)^2) = 0.0912... > 0.09 (sympy).
Hence 0.75 - 0.13 < R(k_J) - 9J^2 - 2J < 0.75 - 0.09, that is 0.62 < R(k_J) - 9J^2 - 2J < 0.66.
Next, R(k_J) > 9 J^2 = (3/8)(24 J^2) > (3/8) k_J^(2/9) by Lemma 5. Finally R(k_J) = 9 J^2 (1 + O(1/J)) and
k_J^(2/9) = 2^(-2/9) 31^(2/3) J^2 (1 + O(1/J)), so R(k_J)/k_J^(2/9) -> 9 * 2^(2/9)/31^(2/3) = 1.06389... QED

## 3c. Proof of Theorem 5 (exact E on the family of Theorem 2(ii))

Let m >= 3 be odd, k as in Theorem 2(ii), y = 2 kappa. Since y^3 = m^3 - m^2 + m - 1 < m^3 and
y^3 - (m - 1)^3 = 2m^2 - 2m > 0, we have m - 1 < y < m, so (m - 1)/2 < kappa < m/2 and kappa > 1.
Let s* = (m - 1)/2 and t* = (m^2 - m)/2 (the pair of Theorem 2(ii)); its value is (3m^2 - 4m + 1)/4, and by
the proof of Theorem 2(ii) (which bounds the value of this very pair, not only E) its remainder
F(s*, t*) - (3 kappa^2 - kappa) is <= -1/3 + 13/(18m) < 0. We show every other
(s, t) has F(s, t) >= F(s*, t*).
- s = s*: by Lemma 1, F(s*, t) >= s*^2 + (e0 - 1)/2 with e0 = N/m = m^2 - m + 1, which equals F(s*, t*).
- s != s*: write w for the value at s and w* = m/2 - kappa in (0, 1/2) for the value at s*; then w = w* + (s - s*).
  If s <= s* - 1 then w < -1/2 and Q_s >= 3 w^2 - 1/4 > 1/2 (Lemma 3(b)).
  If s >= s* + 1 then w > 1. For 1 < w <= 2: c = 1 + 2 kappa/(kappa + w) >= 1 + 2 kappa/(kappa + 2) >= 5/3
  (as kappa >= 1), so Q_s >= (5/3) w^2 - w - 1/4, which is increasing for w >= 1, hence Q_s > 5/3 - 1 - 1/4 = 5/12.
  For w > 2: Q_s >= w^2 - w - 1/4 > 7/4 (Lemma 3(a)).
  In all these cases F(s, t) - (3 kappa^2 - kappa) >= Q_s > 0 > F(s*, t*) - (3 kappa^2 - kappa) by (*).
Hence E(k) = F(s*, t*) = (3m^2 - 4m + 1)/4. QED

## 4. What the program checks (E computed by the direct minimum)

- code/emin.py computes 2E(k) by a direct minimum over (s, t) with an exact pruning rule; for fixed s the
  function of t is convex piecewise linear, so it is enough to try the odd e next to N/d and e = 1, and s is
  scanned outward until the exact lower bound 2 s^2 + (N - d)/d (from F >= s^2 + (N/d - 1)/2) reaches the best
  value. `emin.py 400` compares it with the plain double loop for all k <= 400 (logs/brute400.log: 0 mismatches).
- code/check_full.py is a second, independent direct minimum (every s with s^2 <= best, a window of t);
  it agrees with emin.py on 220 family members in total, from both families (logs/check_full.log).
- code/family.py A JMAX MPER: for J = 1..JMAX and the first MPER odd m >= M(J), it computes E(k) and tests
  E(k) >= 3 kappa^2 - kappa + 6J^2 + 3J exactly in integers (the test 3x^2 - x <= A with x^3 = k/4 is
  rewritten as 54 k <= 4 + 36 A + S(4 + 12 A), S = sqrt(1 + 12 A), and squared). logs/famA_J40.log:
  J = 1..40, 20 values of m each, 800 rows, 0 failures; the computed R is also printed.
- code/family.py B MMAX STEP: family of Theorem 2(ii) for odd m <= MMAX; checks
  -1/3 - 1/(18 kappa + 6) <= R(k) <= -1/3 + 13/(18m) with 60-digit decimals (logs/famB_2e5.log: all odd
  m <= 200,001, 0 failures; smallest R = -0.33333092...).
- code/minscan.py K0 K1: smallest values of R(k) over a range of k and an exact integer test for R(k) < -1/3
  (logs/minscan_*.log; 1 <= k <= 2,000,000, no such k).
- code/algebra2.py (sympy): every identity and coefficient sign marked (sympy) in Sections 2, 2b, 3b, 3c
  (logs/algebra2.log, ends with "ALL True").
- code/exact.py A 40 20: Theorem 4 and Corollary 1 for J = 1..40, first 20 odd m >= M(J) each: E equals the
  formula exactly (integers), and the bounds on R hold (60-digit decimals) (logs/exactA.log).
- code/exact.py B 200001: Theorem 5 and Theorem 3(ii) for all odd m <= 200,001 (logs/exactB.log), with the range
  of m (R + 1/3).
- code/exact.py K 108 2000000: Theorem 3(i) for every k in [108, 2,000,000], the smallest values of
  kappa (R + 1/3), and the value at k = 1007 (logs/kscan.log).
- emin.two_E also returns a list of minimising s; this list may omit tied minimisers (the value 2E is exact).

## 5. Prior work searched (about 15 minutes; nothing found that treats this function)

- T. H. Chan, Finding almost squares, Acta Arith. 121 (2006); arXiv version:
  https://arxiv.org/pdf/math/0502199 and https://www.impan.pl/shop/publication/transaction/download/product/82763?download.pdf .
  Its Theorem 1.2 shows, by counting products ab with a, b near sqrt(x), that some x are far from every such
  product. The same counting idea could give an existence version of Theorem 1 with exponent 2/9; it is not
  used here, where the family is explicit.
- T. H. Chan, Finding almost squares II, III, V, VII (type-2 almost squares, short intervals):
  https://arxiv.org/pdf/math/0503438 , https://arxiv.org/html/0709.2723 ,
  http://emis.icm.edu.pl/journals/INTEGERS/papers/k46/k46.pdf , https://math.colgate.edu/~integers/w27/w27.pdf .
  Section 6 of part III asks for short intervals containing an integer with a divisor in [x^c, 2x^c].
- K. Ford, The distribution of integers with a divisor in a given interval, Ann. of Math. 168 (2008):
  https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf (counts, not distances).
- MathOverflow question on divisors of size x^(1/3) in short intervals (open question, no answer used):
  https://mathoverflow.net/questions/437849/divisor-of-given-order-in-short-intervals .
- Graham, Knuth, Patashnik, integers divisible by floor(n^(1/3)) (related elementary counting):
  https://www.math.uni-bielefeld.de/~sillke/PUZZLES/floor-cubed .

None of these gives bounds for min s^2 + t + |N - (2s+1)(2t+1)|/2; the arguments above are self-contained.
