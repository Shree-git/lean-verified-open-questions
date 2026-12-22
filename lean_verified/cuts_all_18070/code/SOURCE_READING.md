# Source reading

The exact formula sharpens Theorem 2 of [Maximum cuts of tournaments](https://arxiv.org/html/2612.18070v1), by Kawarabayashi, Picasarri-Arrieta and Zu. The [record](https://arxiv.org/abs/2612.18070) gives the v1 submission as 11 December 2026. Here are the source macros from main.tex lines 579, 614 and 647, respectively:

```tex
    \dicutbis(T) = \max \big\{ \minedges_T(X) : X\subseteq V(T) \text{~and~} |X| = \lfloor n/2\rfloor \big\}.
    Every tournament $T$ of odd order $n$ satisfies $\dicutbis(T) \geq \tfrac{1}{8}n^2 - \tfrac{1}{4}n + \tfrac{1}{2}{\sqrt{n}}-3$.
Our results are summarised in Table~\ref{table:results}. For a positive integer $n$, we denote by $\dicut(n)$ and $\dicutbis(n)$ the minimum, taken over all tournaments $T$ of order $n$, of respectively $\dicut(T)$ and $\dicutbis(T)$.
```

The [v1 TeX archive](https://arxiv.org/src/2612.18070v1) has SHA-256 `4dabff5b6d1bf32d1b76808644f717fe6073faccfa6cb52c46bccd9c58ac5c5a`. The extracted main.tex has SHA-256 `ac2db0b9df76cf7b6c75538ea8b83c116f6b588c34a07a31eb76960a21f890fa`. Line numbers below refer to that file, with numbering checked in the [v1 rendering](https://arxiv.org/html/2612.18070v1).

## Tournament map

- 376–377 give \(\mathscr P,\mathscr B\), respectively, for `\dicut` and `\dicutbis`. Lines 523–529, 543, 572–581, 647 define the tournament, directional minimum, bisection, maximization over cuts and minimum over tournaments. In particular the odd-size bisection has parts \(k,k+1\); it is not a cut maximizing just one direction.
- 609–627 give the even value and the two odd-order bounds. Lines 666–671 pose the infinite limsup without an exponent. The stronger line 673 is a belief, not part of that numbered problem. The unrelated line 674 concerns unrestricted partitions.
- 692–769 cover degree counts and gaps, the signed cut difference and the formula for the smaller arc count. This note uses **half** that signed difference. Lines 770–791 are the small-change observation.
- 830–845 and 924–936, Lemma 14: nonnegative \(s,t,\ell\) give \(2s+1\) regular-block vertices and a part of size \(2\lambda\), \(\lambda=(2s+1)t+\ell\). In the latter part, precisely \(\ell\) have outdegree \(k+s+1\), the others \(k+s\). For the construction of the note it is the explicit proof, not just the existential statement, that supplies the block size.
- 938–951, 959–996, Lemma 15(i): for **all** such parameters \(n=(2s+1)(2t+1)+2\ell\) and \(\mathscr B(T)\le n^2/8-n/4+(s+t+\ell)/2+1/8\). Thus minimization over pairs whose product is at most the order already follows from this lemma. Lines 1009–1048 choose parameters using a nearby difference of squares. The case with a product above the order is not obtained by substituting a negative \(\ell\) into that lemma; the note gives actual orientations and proves their bound separately.
- 1161–1322, Lemma 19: if \(\epsilon\le1/5,\ k\ge11\), a small-imbalance bisection exists or all degrees lie in three clusters. No invocation of that concentration lemma is needed here. The source also uses parity, reversal, reconfiguration and degree dispersion in its odd-order arguments (e.g. 1623–1643 and 1875–1995). The present proof inserts a dummy zero, links truncated central profiles, then brackets the integer s by two means or rules out the whole summary by balancing.

## Small orders

For the score-sequence computation the classical criterion is Landau’s theorem, e.g. [Reid and Santana, Landau’s Theorem Revisited Again](https://arxiv.org/html/1509.04205v1). The criterion and the enumeration and pruning argument are proved in `NOTE.md`.
