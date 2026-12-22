# A mesh of rational levels near the inflection point

AI checks only. The notation is that of STATEMENT.md.

## Continuous cost and rounding

Write \(x=s+1/2,\ d=2s+1,\ f(s)=(k-s)/d=n/(2d)-1/2\).
The objective for fixed integer \(s\ge0\) equals
\(s^2+f(s)+(t-f(s))+d|t-f(s)|\). It is at least \(g(s)=s^2+f(s)\), and for \(s\le k\) rounding \(f(s)\) to a nearest integer gives at most
\(g(s)+(d+1)\|f(s)\|\), since \(f(s)\ge0\). Direct expansion using \(k=4\kappa^3\) gives
\[
 g(s)-3\kappa^2+\kappa
 =(x-\kappa)^2(x+2\kappa)/x-(x-\kappa)-1/4+1/(4x).
\]
This is at least \((x-\kappa)^2-(x-\kappa)-1/4\ge -1/2\). When \(x\ge\kappa\) and \(x\ge1\), it is at most \(3(x-\kappa)^2\).

## The rational mesh

Assume \(c\ge64\). First fix coprime integers \(p,q\) with \(1\le q\le c^{1/4}\), and write \(L=(c/q)^{1/3}\). Thus \(1\le q\le L\le c^{1/3}\) and \(6L+1\le c\). Put \(s_c=(c-1)/2,\ y=s-s_c\), and \(F(s)=f(s)-2s^2\), which agrees with \(f(s)\) modulo one at integers. Polynomial division gives the exact identity
\[
 F(s_c+y)=F(s_c)+(2-3c)y-\frac{4y^3}{c+2y}.
\]
Set \(A(y)=F(s_c+y)-(p/q)(s_c+y)\). Its second difference is independent of the linear part:
\[
 A(2L)-2A(L)+A(0)
 =-\frac{(24c+32L)L^3}{(c+4L)(c+2L)}.
\]
Both denominator factors are at most \(2c\), so the magnitude is at least \(6L^3/c=6/q\). It is at most twice the range of \(A\) on \([0,2L]\), since it is the sum of two differences. By continuity this range contains a value \(j/q\) for some integer \(j\). Choose \(y_*\in[0,2L]\) attaining that value.

The key is to choose the residue class after choosing the level. Take the first integer \(s\ge s_c+y_*\) satisfying \(ps\equiv-j\pmod q\). It exists by coprimality and adds less than \(q\) to the argument. Thus \(0\le y=s-s_c\le3L\), and \(s\) is admissible since \(1\le d=c+2y\le 2c\le n\). On this interval the derivative of the cubic quotient \(4y^3/(c+2y)\) lies between zero and \(12y^2/c\), by differentiation. Hence
\[
 \begin{aligned}
 \|f(s)\|&=\|F(s)\|\le |A(y)-A(y_*)|\\
 &\le |q(2-3c)-p|+108qL^2/c\\
 &= |q(2-3c)-p|+108(q/c)^{1/3}.
 \end{aligned}
\]
Indeed \((j+ps)/q\) is integral. The entire argument needs a sweep of only \(1/q\) rather than a full unit on one fixed progression.

Now \(0\le c-2\kappa=1/(c^2+2c\kappa+4\kappa^2)\le1\), so \(0\le x-\kappa\le3L+1/2\le4L\). We have \(x\ge1,\ d+1\le2c\); consequently
\[
 R(k)\le 48L^2+2c\big(|q(2-3c)-p|+108(q/c)^{1/3}\big).
\]
To obtain the bound stated for every \(q\), take \(p\) nearest to \(q(2-3c)\). If the pair is not coprime, reduce it and apply the displayed bound with \(p',q'\). The first term may increase, but the decrease in the last term covers it. In detail, with \(v=q^{1/3}\ge w=(q')^{1/3}\ge1\), the sum of the two geometric terms divided by \(c^{2/3}\) is \(48/v^2+216v\), increasing for \(v\ge1\) by differentiation. The slope error also cannot increase upon reduction. This proves the asserted bound.

Finally let \(Q=\lfloor c^{1/4}\rfloor\). Among the \(Q+1\) fractional parts of \(3ic\), \(0\le i\le Q\), two are in the same one of \(Q\) equal half-open intervals partitioning \([0,1)\). Their index difference in absolute value gives \(1\le q\le Q\) with \(\|3qc\|\le 1/Q\le 2c^{-1/4}\). Since \((q/c)^{1/3}\le c^{-1/4}\) and \((c/q)^{2/3}\le c^{2/3}\), this proves \(R(k)=O(c^{3/4})=O(k^{1/4})\); finitely many smaller \(k\) do not affect the conclusion. The tournament expansion follows by substitution.

Explicitly, for \(c\ge64\) the Dirichlet step gives \(R(k)\le48c^{2/3}+(4+216)c^{3/4}\le268c^{3/4}\).

The two competing uniform error estimates in phase are \(1/Q\) and \((Q/c)^{1/3}\). Balancing them explains the exponent here, not a lower bound on what other methods can achieve.

## Related work checked

- [T. H. Chan, Finding Almost Squares](https://arxiv.org/html/math/0502199) considers two factors near the square root and a connection to quadratic fractional parts. Here the factors are odd, on different scales, and the smaller one is localized at the cube root.
- [Chan, Almost cubes and fourth powers in short intervals](https://arxiv.org/html/2503.21490v1) and [W. Zhai, Almost k-th powers in short intervals](https://arxiv.org/pdf/2609.00386) concern products with several comparable factors. We do not need the larger factor to split, and their stated short-interval results do not supply this weighted bound.
- [Saffari and Vaughan, On the fractional parts of x/n and related sequences II](https://www.numdam.org/article/AIF_1977__27_2_1_0.pdf) is related through the reciprocal phase. [Baker, Small fractional parts of polynomials](https://arxiv.org/html/1602.04245) discusses polynomials without the arbitrary constant in our approximation problem. [Chen, Srivastava and Technau, On the Number of Integer Points near Curves](https://arxiv.org/pdf/2612.15288v1) gives upper counting estimates, whereas here we need existence. None of these estimates is invoked. This is a limited comparison, not a priority search.

## Exact numerical protocol

Build and run from the packet root with C++17 and GMP:

~~~sh
g++ -O3 -std=c++17 code/maxima.cpp -lgmpxx -lgmp -o maxima
./maxima > replay.csv
cmp replay.csv logs/maxima.csv
~~~

Each row uses inclusive endpoints. For \(k<2^{27}\) every value is visited. In each later dyadic interval truncated at \(10^{12}\), include both endpoints and \(2^{18}\) draws using MT19937-64 seeded once with 236, reduced modulo the interval size and shifted by the left endpoint. Sort and remove duplicates. These are reproducible samples, not exact population maxima. Columns for each exponent give the maximizing \(k\), exact \(E\), and ratio rounded to nine decimal places.

For \(s\le k\) write \(k-s=d b+r\), \(0\le r<d\). The fixed-\(s\) minimum is \(s^2+b+\min(r,d+1-r)\) by taking the floor or ceiling in the piecewise linear objective. Values \(s>k\) cannot beat the cost \(k\) at \(s=t=0\). The program visits integer \(s\) outwards from \(a=\lfloor\kappa\rfloor\). After radius \(j\), any unvisited admissible \(s\) satisfies \(|x-\kappa|\ge j+1/2\); the continuous lower bound gives remainder at least \(j^2-1/2\). It is safe to stop when \(j^2-1\) is at least the incumbent remainder's upper bound.

For \(M=2^{25}\), compute \(m=\lfloor M(2k)^{1/3}\rfloor\) by correcting a floating guess with integer cubes. Then \(a=\lfloor m/(2M)\rfloor\). Enclose the trend \(3\kappa^2-\kappa\) between \((3u^2-2Mu)/(4M^2)\) at \(u=m,m+1\) by monotonicity. All preliminary computations fit signed 128 bits: \(2kM^3<2^{116}\), \(m<2^{39}\), the running best is at most \(10^{12}\), and stopping occurs by \(j=1000001\) since the trend is positive. The tested \(s\) are thus below \(2^{21}\). Since \(k\) increases, a challenger whose remainder upper bound is no higher than a positive winner's lower bound can be discarded.

Otherwise repeat the enclosure with \(B=2^{128}\) using GMP integer roots and \(z=\lfloor(B^p k^2)^{1/p}\rfloor\), for \(p=9,7,8\) respectively. Divide the bounds for \(4B^2R\) by \(4z\) or \(4(z+1)\), choosing the appropriate endpoint by sign and rounding outward, to enclose \(B R/k^{2/p}\). The program aborts on overlapping record comparisons or ambiguous decimal rounding. The recorded run completed without either ambiguity.

| Range | Coverage | Maximum at exponent 2/9 | At 1/4 | At 2/7 |
|---|---|---:|---:|---:|
| \(2^{23}\) to \(2^{24}-1\) | exhaustive | 3.179013150 | 2.018194346 | 1.125262471 |
| \(2^{26}\) to \(2^{27}-1\) | exhaustive | 3.441746212 | 2.046505014 | 1.052081080 |
| \(2^{31}\) to \(2^{32}-1\) | sample | 3.891150857 | 2.109134970 | 0.961544503 |
| \(2^{37}\) to \(2^{38}-1\) | sample | 4.329027763 | 2.118068001 | 0.844868839 |
| \(2^{39}\) to \(10^{12}\) | sample | 4.089899841 | 1.901997925 | 0.715857938 |

Over these ranges the quarter-power normalization is comparatively stable, while the \(2/7\) ratio falls and the \(2/9\) ratio tends to rise. Slowly growing corrections to \(2/9\) remain plausible. In particular the fixed sample size covers a decreasing fraction of each successive interval; it cannot reliably detect exceptional families. The proof uses no numerical assumptions.
