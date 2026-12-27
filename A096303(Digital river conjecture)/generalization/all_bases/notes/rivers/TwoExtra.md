# At most two extra first offsets at near-linear drift

Write $D=b-1=2^\alpha m$, $m$ odd. For $T_e(x)=x+s_b(x)+e$ take the label of $x+e\bmod m$, meaning its doubling cycle $\mathcal R$. Put $\ell=|\mathcal R|$ and
$$
                r_{\mathcal R}=\ell+
                       \left\lfloor\frac{5\ell}{2b}\right\rfloor .
$$
For an integer $k$ let $B_{e,k}(\mathcal R)$ be the number of distinct first offsets at $b^k$ from $0\le x<b^{k-1}$, $x+e>0$, on this label. An offset means the first visited number at least $b^k$ minus $b^k$.

**Theorem (hand argument).** At every sufficiently large base and then every sufficiently large $k$,
$$
 \boxed{\quad
  0\le e\le k-(b+1)\log_b k-6b
  \quad\Longrightarrow\quad
  B_{e,k}(\mathcal R)\le r_{\mathcal R},\qquad
  \sum_{\mathcal R}B_{e,k}(\mathcal R)\le m+\lfloor5m/(2b)\rfloor .
       \quad}                                                       \tag{1}
$$
Thus the total is at most $m+2$, at most $m+1$ for odd bases, and at most $m$ for $b\equiv1\bmod4$. A period below $2b/5$ needs at most $\ell$ offsets even in this range of drifts. This also applies to the natural ranks and the power windows (3) of [AllLinearDrifts](AllLinearDrifts.md) with the same allowances.

For fixed $e$ the sharper bound on permanent classes in [CoefficientSweep](CoefficientSweep.md) is a different assertion. The interest of (1) is that $e$ can be almost as large as $k$. No lower bound for the number of additional offsets is implied.

## 1. A fixed height with no condition on the phase period

At a nonzero label take $P=b^h$, $H=Dh$, $Q=P/b$, and the list from $j_*=\lfloor0.93K\rfloor$ through zero in [AdjacentVisits](AdjacentVisits.md), with $K=\beta b/\log b$. Let $\mathcal S_h$ count positions as a set of first offsets after the entire list, using every stable entrance there. Write $F_h$ for the number of distinct such offsets attained by paths missing the early table at coefficient $C$. For every sufficiently large $h$ we claim
$$
     F_h\ll
     \begin{cases}
        \epsilon\ell,&\ell\ge b^{3/4},\\
        \ell^2/(\beta^4 K),&\ell<b^{3/4},
     \end{cases}
      \qquad \epsilon=\exp(-(\log\log b)^{3/2}).                     \tag{2}
$$
The second line is (8) of CoefficientSweep at $t_h\ge1$. It is $o(b)$ since $\beta\gg(\log b)^{-2}$. Here the first line does not require a lower bound for $t_h$.

On a long label, for each failing path and all $0.80K\le j\le0.89K$ let $w_j$ be its terminal depth in block $j$. As in [TwoSlopes, (3)](TwoSlopes.md),
$$
                         w_j/Q=2K'-2(j-1)+O(\epsilon K),             \tag{3}
$$
with $K'$ the corrected scale in [SharpPassage](../comparison/SharpPassage.md). The whole indicated interval and its preceding indices are strictly inside the first reciprocal interval in the corrected units. The first coefficient $0.93K$ of the list is covered by [HarmonicRuns, Section 2](HarmonicRuns.md) since $0.93<1$. The tentative time window and the inversion in TwoSlopes are unchanged.

Use the records $(Z_j,p_j)$ at index $\lfloor1.35K\rfloor$ of AdjacentVisits. The number of distinct such records over all these paths and indices is $O(\ell/\beta^2)=O(\ell)$. Indeed each $Z$ allows at most three $p$, and there are at most five times the eventual grid rank at $\lfloor1.43K\rfloor+2$ values of $Z$ by [GridTransport, Section 4](GridTransport.md). That rank has the bound (3) of CoefficientSweep. Now **one** such record restricts $\lfloor w_j/Q\rfloor$ to a set of diameter at most two by AdjacentVisits, Section 1. By (3) it can occur at only $O(\epsilon K)$ indices. At fixed $j$ the record determines every subsequent step and hence the final offset.

Choose one realization per distinct offset contributing to $F_h$. Counting all its $\gg K$ records, with multiplicity at most $O(\epsilon K)$, gives (2). Thus
$$
                    |\mathcal S_h|\le\ell+o(b)                      \tag{4}
$$
uniformly at every sufficiently large height. We retain the relative error in (2) on long cycles.

## 2. More than two fifths of a digit of choices

For short cycles the $b/100$ tests of [LinearDrifts, Section 1](LinearDrifts.md) already suffice since (4) is $o(b)$ in that case. Each offset fails at most one test, so one choice succeeds on all of them and gives rank at most $\ell$.

For a long cycle take **every integer** in
$$
        0.005b\le q\le0.410b,\qquad
                 A_q=C-q+D-1,\qquad d_q=P-H-A_q-1 .
$$
We have $-0.084<C/b<-0.007$ eventually. For the lower bound use $\Lambda\le p_1$ of [BroadRows](BroadRows.md); on the limiting uniform distribution $p_1=1/(\exp(1)-1)-1/2<0.083$. Convergence follows by the discrepancy estimate of [GroupSpeed](../comparison/GroupSpeed.md) and continuity as in [HalfCell, Section 1](HalfCell.md), which also gives the upper bound. Consequently
$$
                             0.505b<A_q<b .
$$
These coefficients satisfy the long-cycle hypotheses of [SuccessiveRows](SuccessiveRows.md). Its left allowance at row one has width, divided by $P$,
$$
               2-U-A_q/b-\eta
                =q/b+1-U-C/b+2/b-\eta>q/b+0.505 ,
$$
with $U=1/2+o(1)$ and $\eta=o(1)$. Rows zero and one therefore cover the following test, with a common positive $\epsilon_b$ for the finite choices:
$$
     0\le x\le\epsilon_b P\qquad\text{or}\qquad
            P-(q/b+0.505)P\le x\le P+\epsilon_b P .                 \tag{5}
$$
The common visits are inside the single block of width $P^2$ since the row count uses only $O(\log b)$ cells of length $Q+1$ and steps of length $P+O_b(h)$. There are at most $\ell$ different visits, by the corrected phases in SuccessiveRows.

Exactly as in [RadixCount, Sections 3–4](RadixCount.md), place the test at the block with prefix $b$ in units of $P^2$, at external drift $d_q$. Before it the descending coefficients end in $C-1,\ldots,C-q$. There is room for the list from $C+j_*$ through $C$ before them because $q+j_*+2<b$. The natural starts for the exponent $2h+2$ enter this list in the correct range, and every resulting offset after $C$ belongs to the common set $\mathcal S_h$. The calculation through block $C-q$ from each such offset is independent of where the following carry is placed.

If the offset $x$ at this cut fails (5), $P-1-x>(q/b+0.505)P-1\ge(q+1)Q+2b$. On continuing the calculation one more block without the carry, the spatial shift $(q+1)Q$ restores coefficient $C$ and forces a hold. Since $q>\Delta$, the unshifted coefficient is subcritical and every later position at a block entrance is within $O_b(h)$ of zero or $P$, as in RadixCount. Thus the same member fails no later choice. For the natural ranks this gives
$$
               \sum_q (R(d_q,2h+2)-\ell)_+\le|\mathcal S_h|.
$$
There are at least $0.404b$ choices. The bound $|\mathcal S_h|\le(1+O(\epsilon))\ell$ from (2) and integrality give
$$
                     \min_q R(d_q,2h+2)\le
                         \ell+\left\lfloor5\ell/(2b)\right\rfloor .
$$
Indeed $(1+O(\epsilon))/0.404<2.5$ eventually. The numerical slack avoids any need for a computed threshold for the uniform distribution.

The resulting drifts satisfy (4) of AllLinearDrifts. The zero label uses the same single-point test as there. Sections 2 and 3 of that note propagate the bounds over the exact ranges of exponents and drifts stated here. Summing floors and using $\sum\ell=m$ proves (1). $\square$

## 3. Local intervals after a cutoff

All three interval statements of [QuadraticWindows](QuadraticWindows.md) hold with the allowances in (1). For fixed $e$ and all sufficiently large $X$ one may therefore mark at most $m+\lfloor5m/(2b)\rfloor$ integers in
$$
             \left(X,X+O_{b,e}(X^{1-1/b}(\log X)^{1+1/b})\right]
$$
that receive every orbit starting at or below $X$, with the per-label allowances $r_{\mathcal R}$. The proof uses the near-linear range and the power windows established above. The lower bound there is for any fixed finite number of marks.

The [checks](verify_two_extra.py) cover the one-record multiplicity, the row width, the union over possible failures, and the final sum of integer allowances.
