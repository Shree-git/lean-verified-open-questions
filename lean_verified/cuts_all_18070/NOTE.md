**FULL — exact value for every odd order.** For each odd integer \(n=2k+1\ge3\),
\[
 \boxed{\displaystyle \mathscr B(n)=\frac{k^2+C(n)-1}{2},\qquad
 C(n)=\min_{x,y\ {\rm positive\ odd}}\frac{x+y+|n-xy|}{2}.}
\]
This computes the worst optimal tournament bisection in terms of an arithmetic function, with no large-order proviso. The source gives the construction for products at or below \(n\); this note supplies the construction for products above \(n\) and proves the matching lower bound. AI checks only; not Lean-verified; no priority claim.

## Statement and scope

The source is [Kawarabayashi, Picasarri-Arrieta and Zu, Maximum cuts of tournaments, v1](https://arxiv.org/html/2612.18070v1). Its Theorem 2, main.tex line 614, says:

> Every tournament \(T\) of odd order \(n\) satisfies \(\mathscr B(T) \geq \tfrac18 n^2-\tfrac14 n+\tfrac12\sqrt{n}-3\).

Here a tournament is an orientation of a complete graph. A bisection has part sizes \(k,k+1\). Its value is the smaller of the two directional crossing arc counts; \(\mathscr B(T)\) maximizes that value and \(\mathscr B(n)\) minimizes the optimum over all tournaments of order \(n\). This is not the unrestricted partition problem. The exact formula above is the statement proved here, not a quotation of a conjecture in the source.

Write \(w=\sqrt n\). The minimum exists since \((1,n)\) has cost \(k+1\) and any competitor needs \(x+y\le n+1\). In particular, the exact correction to \(n^2/8-n/4+w/2\) is
\[
 -3/8+(C(n)-w)/2 .
\]
Indeed \(k=(n-1)/2\). For \(P=xy\), the midpoint is at least \(\sqrt P\); if \(P<n\), the loss \(w-\sqrt P=(n-P)/(w+\sqrt P)\le(n-P)/2\) is covered by the penalty. Hence \(C(n)\ge w\), with equality at every odd square using its square root twice. This sharpens the constant in Theorem 2. It does not determine whether the correction grows as \(\Omega(n^{1/4})\) infinitely often, the separate belief at source line 673.

The upper construction applies throughout. The lower bound is partitioned as follows.

- Odd \(3\le n\le21\): exhaustive score-sequence enumeration with certified pruning.
- \(n\in\{23,29,31,33,39,41,71\}\): the gap and sign lemmas below, then exact enumeration of group summaries. These are **seven** residual orders, obtained by a strict test, not a sampled list.
- Every other odd \(n\ge23\): the gap and sign lemmas followed by the order-statistic argument. Only the parameter inequalities for \(23\le n<121\) use finite arithmetic here; for \(n\ge121\) the proof is uniform.

Order 23 is additionally checked by the full score-sequence route. The unused endpoint 1 is trivial: \(k=0,\ C=1,\ \mathscr B=0\).

## Reduction and upper construction

For a tournament on \(2k+1\) vertices set
\[
 z(v)=d^+(v)-k,\quad S(X)=\sum_{v\in X}z(v),\quad
 \mu=\min_{|X|=k}|S(X)|,\quad d=k-2\mu.
\]
We have \(S(V)=0\) by summing outdegrees, so the minimum is unchanged for size \(k+1\). Summing outdegree minus indegree over \(X\) cancels internal arcs, giving crossing difference \(2S(X)\). The two counts sum to \(k(k+1)\) in a bisection. Hence
\[
 \mathscr B(T)=k(k+1)/2-\mu=(k^2+d)/2,\qquad
 \mathscr B(T)-(n^2/8-n/4+w/2)=(d-w)/2+1/8 . \tag{1}
\]
It suffices to show that the minimum of \(d\) is \(C(n)-1\).

The \(\sigma=-1\) construction for \(ab>n\) is this note’s extension, not a case of the source’s construction. Take a minimizing pair \(a=2s+1,\ b=2t+1\) with \(s,t\ge0\). Write \(n=ab+2\sigma e\), with \(e\ge0\) integral and \(\sigma=1\) for \(ab\le n\), \(-1\) otherwise. Here
\[
 C(n)=s+t+1+e\le k+1,\quad k=2st+s+t+\sigma e,\quad
 \lambda=k-s=at+\sigma e.
\]
Comparing with the pair \((1,n)\), of cost \(k+1\), gives \(e\le st\) when \(\sigma=-1\); hence in this case \(\lambda=at-e=2st+t-e\ge e\). When \(\sigma=1\), \(\lambda=at+e\ge e\) directly. In both cases \(k\ge t\) by \(s+t+e\le k\). For \(\sigma=1\) the construction is that of [main.tex lines 830–996 of v1](https://arxiv.org/html/2612.18070v1); the change for \(\sigma=-1\) is to send the extra \(e\) arcs to the other half of the middle part.

Take a regular tournament \(W\) of order \(a\). On \(2\lambda\) other vertices take a tournament \(R\) with halves \(X_R,Y_R\) of size \(\lambda\), having internal outdegrees \(\lambda,\lambda-1\), respectively. Such an \(R\) is obtained by deleting a vertex from a regular tournament of order \(2\lambda+1\); for zero size use empty halves. Regular tournaments of odd order \(2q+1\) exist by orienting from each residue to the next \(q\) residues cyclically.

Select \(at\) distinct vertices of \(R\). For \(\sigma=1\), take all but \(e\) of \(X_R\); for \(\sigma=-1\), take all of \(X_R\) and \(e\) of \(Y_R\). Partition them into \(a\) groups of size \(t\). Each vertex of \(W\) sends arcs to just its group in \(R\), and all other cross arcs point into \(W\). Thus each vertex of \(W\) has outdegree \(s+t\), and vertices of \(R\) have outdegree \(k+s\) except for \(e\) of degree \(k+s+\sigma\).

A \(k\)-set meeting \(W\) in \(i\) vertices and containing \(j\) exceptional vertices has
\[
 S=(t-k)i+sk+\sigma j,\quad 0\le j\le e.
\]
For \(i\le s\) this is at least \(st+\sigma j\). For \(i\ge s+1\) it is at most \(-st-s+\sigma(j-e)\). Consequently \(\mu\ge st\) for the plus sign and \(\mu\ge st-e\) for the minus sign (here \(st-e\ge0\) by the comparison with \((1,n)\); the implication \(d\le s+t+e\) only uses \(\mu\ge st-e\)). In both cases \(d\le s+t+e=C(n)-1\). In particular the original one-sided bound follows also by restricting the minimization to \(ab\le n\), as in the source.

## Lower bound: the parameters

From here onward the construction variables are discarded. Assume \(n\ge23\). Set
\[
 D=C(n)-3,\qquad B=k-D,\qquad \nu=B/2 .
\]
The letter \(B\) without the script font denotes a gap, not a cut value. For \(x=2u+1,\ y=2v+1\) the pair cost minus one is
\[
 u+v+|k-u-v-2uv|\equiv k\pmod 2.
\]
Thus \(C-1\equiv k\equiv d\bmod 2\). A counterexample would satisfy \(d\le C-2\), hence actually \(d\le C-3=D\). Fix one such tournament. We have \(\mu\ge\nu\).

The parameter facts needed are
\[
 D\ge0,\qquad k>2D,\qquad 5k-2D\ge(D+1)^2. \tag{2}
\]
Outside the seven residual orders we also have \(k>4D\). For \(23\le n<121\), the two programs `residual.cpp` and `replay.py` check all 49 odd orders by exact minimization. The former uses odd \(x\le y\) with \(x+y\le n+1\). The latter uses all integral midpoints \(1\le H\le k+1\) with \(0\le u<H\) of opposite parity, giving \(x=H-u,\ y=H+u\). The seven exceptions are exactly those with \(k\le4D\).

For \(w\ge11\), take \(H=\lceil w\rceil\) and the nearest nonnegative integer \(u\) of parity opposite to \(H\) to \(\sqrt{H^2-n}\). Its error is at most one and \(u\le\sqrt{2w+1}+1<w\), since \((w-1)^2>2w+1\). The positive odd factors \(H\pm u\) give
\[
 D\le w-3/2+\sqrt{2w+1}\le13w/10:
\]
indeed \(|H^2-n-u^2|\le2\sqrt{2w+1}+1\). For the second inequality the difference \((3w/10+3/2)^2-(2w+1)\) at \(w=11+r\) is \((9r^2+88r+4)/100\). Both \(k-4D-1\) and \(5k-2D-(D+1)^2\) decrease in \(D\ge0\), and \(D\ge w-3\ge0\). Substituting the upper bound for \(D\) gives lower bounds \(r^2/2+58r/10+18/10\) and \((81r^2+1262r+3731)/100\), respectively. This proves all the required inequalities, in particular \(B>D\ge0\).

## The dummy zero and the gaps

Append one distinguished dummy of score zero to the \(2k+1\) real centered scores. We now choose exactly \(k+1\) of the \(2k+2\) positions. If the dummy is chosen this is a real \(k\)-set, and otherwise it is a real \((k+1)\)-set. Each sum therefore lies in \((-\infty,-\nu]\cup[\nu,\infty)\). Complementation negates the sum and preserves the augmented cardinality. A change of absolute size strictly less than \(2\nu=B\) cannot change its sign.

Sort the augmented list, preserving all multiplicities. Break it at each adjacent difference at least \(B\). Within a block all choices with a given selected count are connected by interchanging neighboring selected and unselected positions: slide selected positions left, one at a time, until they occupy the initial segment of that length. Each step preserves the sign. Applying this block by block proves that the sign depends only on the counts in the blocks. With no break this contradicts complementation.

The dummy ensures every positive gap lies entirely in \([-k,0]\) or \([0,k]\), allowing zero as an endpoint. Two breaks on one side would use at least \(2B=2(k-D)>k\) of its length. Therefore there are either one or two breaks. Reversing all arcs negates real scores and preserves the counterexample hypothesis; we may put the lone break below zero, or, with two breaks, arrange that the lower outside block is at least as large as the upper one.

Let \(L\) be the low block, \(J\) the high block (empty for one break), and \(M\) the real positions in the block containing the dummy. Put \(a=|L|,\ b=|J|,\ m=|M|=n-a-b\). The block immediately above the lower break contains the dummy zero, so its least entry is at most zero and every low score is at most \(-B\). Thus a low vertex has score \(\ell-k\) with outdegree \(0\le\ell\le D\). When the upper break exists, the block immediately below it contains the dummy zero, so its greatest entry is at least zero and every high score is at least \(B\). Thus a high vertex has score \(k-h\) with indegree \(0\le h\le D\). Internal arcs give
\[
 a(a-1)/2\le\sum_L\ell\le aD,\qquad
 b(b-1)/2\le\sum_J h\le bD .
\]
Consequently \(a,b\le2D+1\) and \(m\ge2k+1-4D-2\ge1\).

## Signs of the central layers

The index of an augmented choice is the selected low count minus the selected high count. The complementary index is \(a-b\) minus that index. We show \(a-b=2s+1\) for a nonnegative integer \(s\), and all sums at index \(s\) are positive, all at index \(s+1\) negative.

### One break

Here \(b=0\), so the index is just the selected low count. Every integer \(0\le j\le a\) occurs since \(a\le2D+1\le k\), leaving at least \(k+2\) positions outside \(L\). At fixed \(j\) both block counts are determined, hence the sign is constant. If \(a\) were even, the choices at \(a/2\) and their complements would have the same sign, an impossibility. Thus \(a=2s+1\). The complementary counts \(s,s+1\) have opposite signs. Replacing one selected nonlow by a spare low at count \(s\) strictly decreases the sum because the blocks are separated. The count \(s\) must therefore have positive sign and \(s+1\) negative sign. In fact every smaller count is positive by replacing selected lows by larger nonlows, and every larger count negative by replacing selected nonlows by smaller lows. Thus in this case the side carrying the strict majority of the low block necessarily has negative sum.

### Two breaks, including truncated profiles

For every low outdegree \(\ell\), high indegree \(h\) and real middle score \(z\), the two breaks imply
\[
 z-(\ell-k)\ge B,\qquad (k-h)-z\ge B,
 \qquad\text{so}\qquad \ell-D\le z\le D-h .
\]
Replacing the dummy and one real middle by one low and one high changes the sum by \(\ell-h-z\), between \(\ell-D\) and \(D-h\). Its absolute value is at most \(D<B\).

Write \(a-b=2s+\varepsilon\), \(\varepsilon=0\) or 1. At index \(s\) the counts in the low, augmented middle and high blocks are
\[
 (s+q,\ k+1-s-2q,\ q).
\]
The feasible \(q\)'s are precisely the integers with \(0\le q\le b\) and \(0\le k+1-s-2q\le m+1\), because \(s+b\le a\). This is an integer interval, not necessarily the full interval \(0,\ldots,b\). It is nonempty: at \(q=\lfloor b/2\rfloor\) the middle count is \((m+1)/2+(b\bmod2)\) for \(\varepsilon=0\), and \(m/2+1+(b\bmod2)\) for \(\varepsilon=1\). In the first case \(m\) is odd and at least one; in the second \(m\) is even and at least two. The displayed count is between one and \(m+1\) in both cases.

Whenever \(q,q+1\) are feasible, the earlier profile has at least two middle positions selected and has a spare low and a spare high. By within-block connectivity we can arrange that the two selected positions include the dummy and one real middle. The replacement above then connects to the next profile without changing sign. This proves sign constancy across every feasible profile, also if there is only one. If \(\varepsilon=0\), complementation keeps the index \(s\), contradicting constancy. Therefore \(\varepsilon=1\). The complementary layer has index \(s+1\) and the opposite sign. The profile with \(q=\lfloor b/2\rfloor\) has a selected augmented middle and a spare low, since \(a-s-q\ge s+1\). Exchanging them strictly decreases the sum into that other layer, forcing index \(s\) positive and \(s+1\) negative.

In either case we now have
\[
 a=b+2s+1,\quad m=2(k-s-b),\quad
 S\ge\nu\text{ at index }s,\quad S\le-\nu\text{ at index }s+1 . \tag{3}
\]
The sign bounds apply both to real \(k\)-sets (insert the dummy) and to real \((k+1)\)-sets (omit it).

## The order-statistic argument when \(k>4D\)

Let \(l\) be the mean low outdegree, so \(s+b/2=(a-1)/2\le l\le D\). Define
\[
 p=k-s,\quad y=m-p=p-2b,\quad \delta=D-l .
\]
Since \(b\le2(l-s)\) and \(k\ge4D+1\),
\[
 p\ge y\ge k-4l+3s\ge4\delta+1>0. \tag{4}
\]
Thus we can take \(p\) real middle scores. Let \(U\) be the mean of the \(p\) smallest and \(V\) the mean of the \(p\) largest, so \(U\le V\). The lists may overlap. Select the former with any \(s\) lows for size \(k\), and the latter with any \(s+1\) lows for size \(k+1\). Averaging each choice uniformly over its low subsets gives by (3)
\[
 s(l-k)+pU\ge\nu,\qquad (s+1)(k-l)-pV\ge\nu.
\]
Adding yields
\[
 p(V-U)\le k-l-2\nu=D-l=\delta. \tag{5}
\]
We first bound \(U\) from below and \(V\) from above:
\[
 \begin{aligned}
 4p(U-s)+3p
 &\ge5k-2D-4s(l-s)-3s\\
 &=5k-2D-(D+1)^2+(D+1-2s)^2+4s(D-l)+s\ge0,\\
 4p(s-V)+3p
 &\ge4(s+1)(l-s)+k-2D+s\ge0 .
 \end{aligned}
\]
These use (2), \(l\ge s\) and \(l\le D\). Hence \(s-3/4\le U\le V\le s+3/4\).

Now integer scores force \(U\le s\le V\). If \(U>s\), the largest of the first \(p\) scores is at least \(s+1\). Every one of the last \(y\) scores is at least \(s+1\). The top \(p\) consists of these \(y\) plus the largest \(p-y\) of the first \(p\), of sum at least \((p-y)U\) (zero if \(p=y\)). Hence \(p(V-U)\ge y(s+1-U)\ge y/4>\delta\), contradicting (5). If \(V<s\), the smallest of the last \(p\) scores is at most \(s-1\); all first \(y\) scores are at most \(s-1\). The bottom \(p\) includes those \(y\) and the smallest \(p-y\) of the last \(p\), of sum at most \((p-y)V\). Thus \(p(V-U)\ge y(V-s+1)\ge y/4>\delta\), again impossible. No common exact middle score is required.

Let \(j\) be the \((s+1)\)-st smallest low outdegree and \(t=j-s\). The \(s\) smallest lows have degrees at most \(j\); the \(s+1\) largest have degrees at least \(j\) because \(a\ge2s+1\). Use the \(s\) smallest together with the bottom \(p\) middle entries, and the \(s+1\) largest together with the top \(p\) middle entries. Their sizes are \(k\) and \(k+1\). The sign bounds give
\[
 \nu\le s(j-k)+pU\le s(j-k)+ps=st,\qquad
 \nu\le(s+1)(k-j)-pV\le(s+1)(k-j)-ps=k-j-st.
\]
The first proves \(s,t>0\). The pair of inequalities, with \(2\nu=k-D\), now gives
\[
 D\ge j+|k-j-2st|
 =j+\frac{|n-(2s+1)(2t+1)|}{2}\ge C(n)-1 .
\]
The last step uses the admissible odd factors with midpoint \(j+1\). This contradicts \(D=C(n)-3\) and completes the uniform argument.

## The seven residual orders

Here \(k>2D\) still holds, so (3) is available even when not all profiles fit. We use only necessary conditions, enlarging the search beyond actual tournaments.

### Balancing lemma

For an integer list of length \(r>0\) and sum \(A\), write \(A=rv+u\) with \(0\le u<r\), using the floor even for negative totals. For every \(0\le t\le r\), the sum of the \(t\) smallest entries is at most
\[
 f(r,A,t)=tv+\max(0,t-r+u).
\]
In fact the balanced list of \(r-u\) entries \(v\) and \(u\) entries \(v+1\) attains all these maxima at once. To see this, if a largest and a smallest entry differ by at least two, transfer one unit from the larger to the smaller. Any \(t\)-subset containing both or neither is unchanged, and a subset containing only the smaller increases. A subset containing only the larger loses one, but before transfer its sum was at least two above the sum obtained by substituting the smaller. Its new sum thus remains above the old minimum. The minimum cannot decrease. Each transfer decreases the sum of squares by twice the old difference minus two, a positive integer, so the procedure terminates in the balanced list. Reading its first \(t\) entries gives the formula. Define \(f(0,0,0)=0\).

For fixed group totals and a fixed profile, choices within groups are independent. The least sum is the sum of the three group minima. Centering by a constant commutes with balancing, and negating a balanced list leaves a balanced list for the negated total. Thus balancing **each** group maximizes the least possible score of **each** profile simultaneously. The balanced lists need not be tournament scores, nor preserve the gaps: they only supply upper bounds.

Remark. There is also a direct bound for the sorted integers \(x_1\le\cdots\le x_r\). For \(t=0\) the sum is zero. For \(1\le t\le r\), if \(x_t\le v\), the first \(t\) sum to at most \(tv\); if \(x_t\ge v+1\), the last \(r-t\) sum to at least \((r-t)(v+1)\). These cases exhaust the possibilities by integrality. Thus the first \(t\) sum to at most \(\max\{tv,A-(r-t)(v+1)\}=tv+\max(0,t-r+u)\).

### Exhaustion

For each order, enumerate every \(1\le a\le2D+1,\ 0\le b<a\) with \(a-b\) odd, and all integer totals
\[
 \binom a2\le L_0=\sum_L\ell\le aD,\qquad
 \binom b2\le H_0=\sum_J h\le bD.
\]
Put \(s=(a-b-1)/2,\ m=n-a-b\). The real middle sum is \(M_0=(a-b)k-L_0+H_0\) since all centered scores sum to zero. A real choice of size \(k+i\), \(i\in\{0,1\}\), has index \(s\) when it uses \(s+q\) lows, \(q\) highs, \(c=k+i-s-2q\) middles. The feasibility conditions are \(0\le q\le b,\ 0\le c\le m\); then \(s+q\le a\). Its least achievable score is bounded above by
\[
 Z=-sk+f(a,L_0,s+q)+f(b,H_0,b-q)-H_0+f(m,M_0,c).
\]
Indeed the smallest \(q\) high scores correspond to the largest \(q\) indegrees, whose balanced sum is \(H_0-f(b,H_0,b-q)\). This also covers \(b=q=0\). If \(2Z<k-D\), the profile contradicts (3). Equality is not an exclusion.

Every enumerated tuple has a strict exclusion. Each `order-N.txt` starts with \(n,C,D\), followed by one row \(a,b,L_0,H_0,q,i,Z\) per tuple. `residual.cpp` generates the rows in ascending tuple order, taking the first successful \((q,i)\). `replay.py` separately enumerates \(b,s\) and both excesses over internal-arc totals, checks unique and complete coverage, builds explicit balanced **centered** lists, and verifies the indicated subset and strict inequality. The code does not assume that an excluded summary is realizable. The replay gives:

| \(n\) | \(C\) | \(D\) | Tuples | Strict exclusions | \(\mathscr B(n)\) |
|---:|---:|---:|---:|---:|---:|
| 23 | 6 | 3 | 324 | 324 | 63 |
| 29 | 7 | 4 | 1,225 | 1,225 | 101 |
| 31 | 8 | 5 | 3,721 | 3,721 | 116 |
| 33 | 7 | 4 | 1,225 | 1,225 | 131 |
| 39 | 8 | 5 | 3,721 | 3,721 | 184 |
| 41 | 9 | 6 | 9,604 | 9,604 | 204 |
| 71 | 12 | 9 | 87,025 | 87,025 | 618 |

All 106,845 summaries are excluded. This finishes the lower bound for \(n\ge23\).

## Small orders and the independent check at 23

We use the classical [Landau criterion](https://arxiv.org/html/1509.04205v1). A sorted list of integers \(0\le d_1\le\cdots\le d_n\le n-1\) is the list of tournament outdegrees exactly when every prefix of length \(r\) has sum at least \(\binom r2\) and the total is \(nk\). Necessity follows by counting arcs. For sufficiency assign each vertex a target from the list and choose a tournament minimizing the sum of absolute discrepancies from the targets. If a vertex exceeds its target, consider every vertex reachable from it by a directed path, including itself. If a reachable vertex is deficient, reversing a simple path to it reduces the total discrepancy by two because internal degrees do not change. Otherwise the reachable set has actual sum strictly greater than its target sum and no outgoing arc. Its actual sum is exactly its internal arc count, yet its target sum is at least that count by the smallest-prefix condition. This is impossible. Hence there is no excess, and equality of totals proves realization.

For each odd order through 23, `scores.cpp` enumerates sorted prefixes meeting those inequalities. At length \(r<n\), prefix sum \(A\), the next entry ranges from the maximum of the previous entry (initially zero) and \(\binom{r+1}2-A\) to the minimum of \(n-1\) and \(\lfloor(nk-A)/(n-r)\rfloor\), since all later entries must be at least it. A recursion counting completions returns one at length \(n\) exactly for total \(nk\), and sums child counts otherwise. Zero-completion subtrees can be omitted. The state consists of the length, last degree and sum, enough for all remaining restrictions.

A second traversal maximizes \(\mu\) without using the formula as a seed. At each prefix it tracks reachable sums of exactly \(j\) outdegrees for \(0\le j\le k\), starting with only sum zero for \(j=0\). For entry \(x\) the new set is the union of the old set at \(j\) and the old set at \(j-1\) shifted by \(x\) (empty for \(j=0\)). A \(k\)-sum \(A'\) gives centered sum \(A'-k^2\). If a prefix already supplies a \(k\)-sum within the incumbent distance of \(k^2\), every completion has \(\mu\) at most the incumbent, and the entire completion count is charged to the pruned total. At unpruned leaves the minimum distance is evaluated and a maximizing witness retained. The sum of visited and pruned counts must equal the independently memoized total.

For clarity about bit widths, in the augmented sorted list every adjacent gap is at most \(k\) because the dummy zero separates the signs. If \(2\mu>k\), every adjacent exchange preserves sign. All \((k+1)\)-choices would have the same sign by sliding positions left, contradicting complementation. Thus \(\mu\le\lfloor k/2\rfloor\). The needed outdegree sums are at most \(k^2+\lfloor k/2\rfloor\le126\); 128 unsigned bits suffice. No discarded bit can move down because degrees are nonnegative. Counts fit signed 64 bits since even the number of unrestricted sorted lists is at most \(\binom{45}{23}\).

The output `scores.txt` gives order, total count, unpruned leaves, optimal \(\mu\), \(\mathscr B(n)\) and a witness list. The Python replay independently counts lists by removing the largest degree, checks each witness by unrestricted sets of subset sums, and checks (1) against the midpoint minimum. It is the C++ search, not witness checking alone, that certifies the optimum by enumeration.

| \(n\) | Sorted sequences | Maximum \(\mu\) | \(\mathscr B(n)\) |
|---:|---:|---:|---:|
| 3 | 2 | 0 | 1 |
| 5 | 9 | 0 | 3 |
| 7 | 59 | 0 | 6 |
| 9 | 490 | 1 | 9 |
| 11 | 4,639 | 1 | 14 |
| 13 | 48,107 | 1 | 20 |
| 15 | 531,469 | 2 | 26 |
| 17 | 6,157,068 | 2 | 34 |
| 19 | 73,996,100 | 2 | 43 |
| 21 | 915,695,102 | 3 | 52 |
| 23 | 11,605,141,649 | 3 | 63 |

The table verifies the claimed formula for all remaining orders and checks 23 independently. This completes the proof.

## Agreement, inputs and limits

For odd \(n\ge4901\) the earlier large-order proof obtains the same two-sided minimum by concentration and equal middle scores. The equality of conclusions holds identically, not merely numerically:
\[
 (k^2+C-1)/2=n^2/8-n/4+C/2-3/8.
\]
The present inverse proof never requires \(p\) equal middle scores or the earlier concentration lemma. The only inputs are the definitions, the elementary arguments above and the exact finite checks. No random search, restricted sample of tournaments, analytic conjecture, external packet or SAT proof is needed.

The source already gives the one-sided construction and uses degree gaps, small exchanges and reversal. The proof above adds the minimizing overshoot construction and a matching lower bound via an augmented list, linked profiles and two order statistics. `SOURCE_READING.md` records the source locations and `CLEARANCE.md` the related work. See `VERIFICATION.md` for what is checked mechanically and what is argued in prose.
