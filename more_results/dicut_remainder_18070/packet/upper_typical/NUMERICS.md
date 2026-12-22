# Direct minima at critical slopes

AI checks only. These observations are not used by either proof.

For each \(m\) in logs/critical.csv put \(\rho=(\sqrt5-1)/2\), \(k_0=\lfloor(m+\rho/3)^3/2\rfloor\). The center gives the nearest odd integer \(2k_0+1\) to the target cube. Test all \(k_0-m\le k\le k_0+m\); throughout, \(3c=3m+\rho+O(1/m)\), by difference of cubes. This perturbation is \(o(1/q^2)\) uniformly for \(q\le c^{1/4}\), so the method barrier from MESH.md persists for sufficiently large \(m\). The tested list consists of powers of two from \(2^8\) through \(2^{18}\) except \(2^9\), plus \(5^4,13^4,21^4\) to place Fibonacci denominators near the critical scale.

The run covered 1,494,387 integers. In the last interval, centered at \(9\,007\,220\,490\,243\,836\), the maxima of \(R/k^{2/9}\) and \(R/k^{1/4}\) were 1.701821197 and 0.613381751 respectively. The csv includes both maximizers, their exact \(E\), and the \(2/7\) comparison. These are interval maxima, not maxima up to the endpoint and not asymptotic evidence for a matching lower bound.

## Replay and verification

From the packet root using C++17 and GMP:

~~~sh
g++ -O3 -std=c++17 code/critical.cpp -lgmpxx -lgmp -o critical
./critical > replay.csv
cmp replay.csv logs/critical.csv
~~~

Use integer square root to enclose \(\rho/3\) between adjacent multiples of \(2^{-128}\); both endpoints must yield the same floor for \(k_0\) or the program aborts. For each \(s\le k\), divide \(k-s=d b+r\), \(d=2s+1,\ 0\le r<d\). The fixed-\(s\) objective is piecewise linear in \(t\) with minimum at one of the two neighboring integers, giving \(s^2+b+\min(r,d+1-r)\). No \(s>k\) beats the cost \(k\) at zero.

Visit admissible indices outward from \(a=\lfloor\kappa\rfloor\). After radius \(j\) every unvisited index satisfies \(|s+1/2-\kappa|\ge j+1/2\), so by the continuous bound in PROOF.md its remainder is at least \(j^2-1/2\). Stop if \(j^2-1\) is at least the upper bound on the incumbent remainder.

For \(L=2^{21}\), compute \(m'=\lfloor L(2k)^{1/3}\rfloor\) by correcting a floating estimate with integer cubes; then \(a=\lfloor m'/(2L)\rfloor\). The increasing polynomial \(3u^2-2Lu\) at \(m',m'+1\) encloses \(4L^2(3\kappa^2-\kappa)\). The fixed-width arithmetic fits: \(k<2^{54}\), \(2kL^3<2^{118}\), \(m'<2^{40}\), \(4L^2 k<2^{98}\); the radius never exceeds \(2^{27}+1\) by the starting cost and positive trend, so \(s<2^{28}\). As \(k\) increases in each interval, skip any challenger whose remainder upper bound does not exceed a positive winner's lower bound.

Otherwise repeat the trend computation with GMP integers and \(B=2^{128}\) replacing \(L\). Use \(z=\lfloor(B^p k^2)^{1/p}\rfloor\) for \(p=9,7,8\) respectively. Divide the bounds on \(4B^2R\) by \(4z\) or \(4(z+1)\) according to sign and round outwards to enclose \(B R/k^{2/p}\). Any overlapping record comparison or ambiguous rounding at nine decimal places aborts the run. Neither occurred.
