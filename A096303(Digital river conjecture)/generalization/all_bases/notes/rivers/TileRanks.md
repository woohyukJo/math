# Divisibility of a constrained minimum rank

Use the nonzero label $\mathcal R$, length $\ell$, and notation of [ExitTiles](ExitTiles.md) in a sufficiently large base $b$. At a positive drift $a$ write $R(a,k)$ for its natural rank on this label as in [NaturalRanks](NaturalRanks.md). For real $c>0$ put
$$
     r(c)=\liminf_{a\to\infty}\ \min_{\substack{1\le k\le b^{\,b^{a/c}}\\
                                       a+Dk\le b^k}} R(a,k).
$$
This is the rank function of [RankIntervals](RankIntervals.md) with the reciprocal exponent parameter. The following definition and upper bound do not need a coverage hypothesis. By [LinearExits](LinearExits.md), using $k=a^2$, these integers are bounded independently of $c$. They are nondecreasing in $c$. Thus for some finite $c_0\ge1$ and integer $r$,
$$
            r(c)=r\quad(c\ge c_0),\qquad
                  \sup_{e\ge0}N_e(\mathcal R)\le r. \tag{1}
$$
The inequality follows by [ExitCertificate](ExitCertificate.md) applied to any fixed finite set of pairwise disjoint starts at drift $e$, since the auxiliary drift tends to infinity.

**Theorem.** Suppose a finite early table $E$ at coefficient $A$ as in [LeadGraph](LeadGraph.md) covers the natural inputs at a set of heights of positive lower density. Here coverage is required for every $1\le a\le h$ with $a\equiv1-A\bmod D$ at each such height. Then
$$
                             \boxed{r\mid\ell.} \tag{2}
$$
More precisely some $r$-element tile of the cyclic phase indices of $\mathcal R$ occurs as the set of phases of the exits at arbitrarily large covered heights. The tile contains an independent set for the graph of LeadGraph of size at least $N_e(\mathcal R)$, for each fixed $e$. The same $r$ works for all tables satisfying the hypothesis, although the tiles can differ.

In particular for prime $\ell$ there are only two possibilities under this coverage condition. Either the conjecture holds at every drift on this label, or $r=\ell$ and the entire early table occurs on the intervals of ranks in Section 1 below. These alternatives need not be disjoint. We do **not** infer divisibility of $N_e(\mathcal R)$ from (2).

## 1. Intervals with one rank

Take integers $C>10c_0$ tending to infinity. For each $C$ there are arbitrarily large $w$ with a witness
$$
               R(w,k_w)=r,\qquad k_w\le b^{\,b^{w/C}} .
$$
For all sufficiently large $a$, every admissible exponent $k\le b^{b^{a/c_0}}$ has rank at least $r$. Both assertions follow from the integer liminf.

Take $w$ sufficiently large for this $C$, put $X=\lfloor b^{2w/C}\rfloor$ and fix $0<\eta<1$. For every height $\eta X\le h\le X$ and every eligible drift
$$
                c_0\log_b(2X)\le a\le w/2
$$
the exponent $k=(J_h-a)/D$ has rank $r$. Indeed $k\asymp_b b^h$ and $k<b^{2X}\le b^{b^{a/c_0}}$, giving the lower bound. For the upper bound we have
$$
      k_w+w-a\le k\le\psi^{w-a}(k_w),\qquad
                           \psi(j)=j+\lfloor (b^j+1)/D\rfloor .
$$
The first inequality holds by $h\gg_\eta b^{2w/C}$ at fixed $C$. For the second, $\psi(k_w)\ge w/D$ by admissibility. Four iterations suffice for all sufficiently large $w$ since $2/C<1/D$ once $C>2D$, which we may require. NaturalRanks proves the upper bound. In fact by nesting all the exit sets $V_h(a)$ at this height are identical in the displayed drift range. We do not need to know any first minimizing exponent.

## 2. Choosing the tile

Let the lower density of covered heights be $\lambda>0$ and choose $\eta<\lambda/4$. At least $\lambda X/2$ heights in $[\eta X,X]$ are covered for all sufficiently large $X$. Take $a_-$ the first eligible drift in the preceding interval and $a_+$ the last. Use ExitTiles with $W=2c_0\log_b(2X)$ and $M=w/3$. We have $a_-\le W$, $a_+\ge M$ and $M/W\to\infty$ as $C\to\infty$. For each fixed $C$ take $w$ so large that $M\le(\eta X/2)^{1/3}$. Only boundedly many dyadic intervals are needed to cover $[\eta X,X]$. The count in ExitTiles is uniform in these parameters, so $o_b(X)$ heights are exceptional as $C$ and the chosen $w$ tend to infinity.

On a covered height each first offset is $Dh+O_b(\log(2+h))$ from the formula in LeadGraph, Section 3. Hence every member is in the cluster of ExitTiles for a fixed sufficiently large $C_1$. On every nonexceptional covered height, $r_h(a_-)=r_h(a_+)=r$, so the phases form a tile of size $r$. This proves (2).

For any fixed drift $e$ take a fixed positive $a_*>e$ in the eligible progression. The image $V_h(a_*)$ is a subset of $V_h(a_-)$ by nesting, and has at least $N_e(\mathcal R)$ members for all sufficiently large $h$ by the finite certificate. Its phases are independent in the graph except on a density-zero set of heights by LeadGraph. One may choose $e$ attaining the supremum in (1), since the integer counts are bounded. There are finitely many tiles, so one tile with the required independent set occurs at arbitrarily large covered heights. $\square$

## 3. Consequences and scope

In (1) let $c_0$ be any fixed constant of eventual constancy, independent of the table. In fact when $r=\ell$, for **all** sufficiently large covered $h$ and every eligible $c_0\log_b(2h)\le a\le h$ the image has the full set of $\ell$ phases. The lower bound follows directly from the budget at $c_0$ and the upper bound is coverage by the table.

For every table satisfying the hypothesis one can compute the following upper bound once $r$ and the table are given:
$$
             N_e(\mathcal R)\le
           \max_{\substack{T\text{ tiles }\mathbb Z/\ell\mathbb Z\\ |T|=r}}
                    \alpha(E[T]).
$$
Here $E[T]$ is the induced graph on the listed phases in $T$, with absent phase indices disallowing that tile. A full set of phases always tiles, so a proof that this particular constrained rank is smaller than $\ell$ would be useful in applying this criterion. At $r=1$ there is one class. All the tables supplied under the hypothesis of [HalfCell](HalfCell.md) satisfy the coverage assumption. No uniform procedure for computing $r$ is used.

The [finite checks](verify_exit_tiles.py) enumerate tilings and test how the color classes meet translated subsets. The limiting assertion uses the proof above.
