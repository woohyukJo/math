# One set of phase indices for many local experiments

Fix a sufficiently large base $b$, write $D=b-1=2^\alpha m$ with $m$ odd, and put $T_d(x)=x+s_b(x)+d$. Use a nonzero cycle $\mathcal R$ for $x+d\bmod m$ under doubling. Index its phases by $G=\mathbb Z/\ell\mathbb Z$, with $\chi_{i+1}=2\chi_i$. Two paths meet when they visit a common point, with independent step counts.

## 1. Experiments at a smaller power

Fix $0<\eta<1/(10b)$, $M>1$ and a nonnegative integer $l$. For $p\ge1$ put $P=b^p$ and $W=b^lP^2$. Use a single integer drift $P/M\le d_0\le MP$. Choose **any finite list** of origins $Z$ divisible by $P$ with $0\le Z\le W-2\eta P^2$. At each take representatives
$$
                 Z+z_i,\quad 0\le z_i<m,\qquad Z+z_i+d_0\equiv\chi_i\bmod m .
$$
The $z_i$ may depend on the origin. Require the row condition of [PhaseRouteSampling](PhaseRouteSampling.md) at each origin. For $0\le j,u\le\eta P$, if $y=Z+jP+u$ has phase $\chi_i$ then it meets the representative indexed by $i-j$ at this origin strictly below $W$.

An experiment records which of **all** its representatives meet strictly below $W$, including meetings across different origins. The relation is an equivalence for sufficiently large $p$, since the paths are increasing and all representatives lie below $W$. Keeping fewer identifications is allowed.

Let $T\subseteq G$, $|T|=r$. The experiment is compatible with $T$ if there is one coloring of all representatives in $r$ colors satisfying two conditions.

1. Representatives that meet have the same color.
2. At each origin, every translate of $T$ has pairwise different colors.

Thus the same colors must work on both ends of a transition between origins. A color class at each origin has exactly $\ell/r$ indices, since each translate contains that color once. In particular it is a tiling complement of $-T$: every element of $G$ has a unique expression $c-t$ with $c$ in the color class and $t\in T$.

## 2. A rank that allows long intervals of smaller powers

Let $R(a,k)$ be the rank on the natural domain of [NaturalRanks](NaturalRanks.md), with $a,k\ge1$ and $a+Dk\le b^k$. For integers $q\ge6$ let
$$
 r_q=\liminf_{a\to\infty}\ \min_{\substack{1\le k\le b^{a^q}\\
                                      a+Dk\le b^k}}R(a,k),\qquad
                  r^\dagger=\lim_{q\to\infty}r_q .
$$
These positive integers are bounded by $\ell$ by [DenseTables](DenseTables.md), taking $k=a^2$. They are nonincreasing in $q$ and hence eventually constant. We have
$$
            \sup_{e\ge0}N_e(\mathcal R)\le r_*\le r^\dagger\le\ell, \tag{1}
$$
where $N_e$ counts permanent classes and $r_*$ is the rank of [TileRanks](TileRanks.md). Its double exponential budget eventually includes each of the budgets above. We do not assume equality of the two constrained ranks.

**Theorem.** There is a tile $T\subseteq G$ of cardinality $r^\dagger$, independent of $\eta,M,l$, and a sequence $n\to\infty$ such that for each fixed choice of these parameters
$$
 \frac1n\#\{1\le p\le n:\text{some experiment at }p
                      \text{ is incompatible with }T\}\ \longrightarrow\ 0.
                                                                    \tag{2}
$$
In particular $r^\dagger\mid\ell$. The colorings can vary between experiments. The tile can be chosen to occur as the actual phase set of the first offsets at unbounded heights covered by the $C$-table of DenseTables. For each fixed $e$ it contains an independent set in [LeadGraph](LeadGraph.md) of size at least $N_e(\mathcal R)$.

The key point in (2) is the quantifier over all possible experiments at a given exponent. A positive **lower** density of incompatible exponents for each candidate tile rules it out. In particular one can intersect the permitted exponents in (2) with finitely many density-one requirements on the smaller height, such as the prescribed inputs of [NextTables, Section 3](NextTables.md).

## 3. A common set of actual exits

Fix $q\ge6$ with $r_q=r^\dagger=r$. Choose $0<\epsilon<1/4$ and an integer $q'$ with $\epsilon q'>2q+1$. There are arbitrarily large integers $w$ with witnesses
$$
                 R(w,k_w)=r,\qquad k_w\le b^{w^q}.
$$
All sufficiently large $a$ have rank at least $r$ for **every** admissible $k\le b^{a^{q'}}$, by $r_{q'}=r$.

Put $X=w^{2q}$. Use heights $\lambda X/4\le h\le X$, where $\lambda>0$ is a strict lower bound for the lower density of regularity in DenseTables. Write
$$
 H=Dh,\quad J_h=b^h+H-C,\quad k_h(a)=(J_h-a)/D,
     \qquad V_h(a)=A_{\mathcal R}(a,k_h(a))
$$
with the image notation of [ExitTiles](ExitTiles.md). Throughout the range
$$
                      w^\epsilon\le a\le w/2,\qquad
                      a\equiv1-C\bmod D
$$
the ranks equal $r$. Indeed $k_h(a)<b^{2X}\le b^{a^{q'}}$ gives the lower bound, and
$$
                k_w+w-a\le k_h(a)\le\psi^{\,w-a}(k_w)
$$
gives the upper bound by NaturalRanks. The left inequality uses $h\gg_\lambda w^{2q}$. For the right, admissibility gives $\psi(k_w)\ge w/D$ and three iterations suffice for large $w$, since $b^{w/D}/D$ eventually exceeds $3X$. The images are nested with $a$ by the last-subblock inclusion, hence are the **same set** $V_h$.

Let $W_0=2w^\epsilon$, $M_0=w/3$, and choose the first and last compatible drifts $a_-,a_+$ in this range. They satisfy $a_-\le W_0$ and $a_+\ge M_0$. At regular heights all members of $V_h$ have distinct phases $x+2-C\bmod m$ and
$$
                              x=H+O_b(\log X)                       \tag{3}
$$
by the offset formula of LeadGraph. Write $T_h$ for their indices. By ExitTiles, Sections 1–2, outside $o_b(X)$ heights $T_h$ is a tile and, for every
$$
         W_0<d<M_0-D,\qquad d\equiv2-C\bmod D,\qquad
                          k=(J_h-d+1)/D,
$$
the first exit at $b^k$ under $T_d$ is injective on $V_h$. For **all** these heights and drifts, even before the exclusions, there are at most $r$ exit values on the whole label below $b^{k-1}$. This last assertion uses only the child of index $D-1$ and $a_+\ge d+D-1$. The ranges in ExitTiles apply on boundedly many dyadic intervals since $W_0\gg\log X$, $M_0/W_0\to\infty$ and $M_0\le(\lambda X/8)^{1/3}$.

At a fixed small compatible drift $a>e$, the natural image is included in $V_h$. By [ExitCertificate](ExitCertificate.md) it has at least $N_e(\mathcal R)$ members eventually. Its phases are independent in the graph outside a density-zero set of heights by LeadGraph. Take $e$ attaining the finite supremum in (1) and discard this additional set. This justifies requiring the independent set in our choice of tile.

## 4. Several origins with the same eventual coloring

Fix a candidate $T$ of size $r$, and an incompatible experiment at some $p$ in the range
$$
               K_0 W_0\le P=b^p\le M_0/K_0 ,                       \tag{4}
$$
where $K_0$ is a sufficiently large constant depending only on the fixed parameters and the base. The experiment is chosen before $H$ is sampled. A single-origin argument would not suffice: a partition of representatives could change as the variable $H$ passes between the different origins.

Make $r$ disjoint copies inside width $W'=b^r W$, starting at $vW$ for $v=1,b,\ldots,b^{r-1}$. They fit, and each has prefix digit sum one. At the larger width use
$$
                  U=\lfloor H/W'\rfloor,\qquad d=d_0-1-s_b(U).
$$
For a correct drift residue we require $s_b(U)\equiv d_0+C-3\bmod D$. Then inside each copy at $UW'+vW$ the local rule is exactly $T_{d_0}$ until exit from that copy. Phases also agree in local and global coordinates. By (4), $s_b(U)=O_b(\log X)$, and (3), we have $W_0<d<M_0-D$ and $|x-H|\le\eta P/8$ at the covered offsets for large $w$. We work throughout with $\epsilon$ and $K_0$ fixed first.

For any fixed $U$ of the correct residue, partition all the representatives in all copies by equality of their first exits at $b^k$ under $T_d$. They and the whole width $W'$ are far below $b^{k-1}$ in absolute position after adding the prefix, since $UW'+W'=O_{b,l}(X+w^2)$ and $k\asymp_b b^h$. There are at most $r$ parts by Section 3. The partition only coarsens as $h$ increases with this $U$, since $k$ increases and $d$ is fixed. It can therefore change at most $r-1$ times **in total**, independently of the number of origins.

For this $U$ choose a copy whose full interval in $H$ contains no partition change between two of its eligible heights. This is possible because the copies are disjoint. An empty interval works as an exclusion. On a nonempty chosen interval the constant partition is a coloring in at most $r$ colors respecting all local meetings in that copy. By incompatibility there is an origin $Z$ and a row residue $j_0\bmod\ell$ for which the representatives in $T-j_0$ do not have distinct colors. This choice depends on $U$ and the copy, not on the remaining digits of $H$.

## 5. The digit count

Extend the range to all integers $0\le H<b^{\lceil\log_b(DX+1)\rceil}$, with uniform independent digits. Prescribe the digit at $2p+l+r$ to give the required residue of $s_b(U)$ after the higher digits have been read. After selecting the copy and origin as above, prescribe a fixed number of further digits to place
$$
              H-UW'-vW\ \in\ Z+[\eta P^2/4,\eta P^2/2] .
$$
This interval contains a full grid interval of the specified depth once that depth is sufficiently large, since $W'/P^2=b^{l+r}$ is fixed. At the lower digit block about position $p$ prescribe
$$
       j=\lfloor (H-UW'-vW-Z)/P\rfloor\equiv j_0\bmod\ell,\qquad
                      H\bmod P\ \in\ [\eta P/4,\eta P/2].
$$
Indeed $P\mid Z$, a fixed number of digits at and above position $p$ gives more than $\ell$ consecutive choices, and a fixed number just below it fits the remainder. Then all offsets in (3) meet their respective representatives in $T-j_0$ if $T_h=T$, by the common row property. The repeated color contradicts injectivity in Section 3.

Each prescribed block can be one particular word as a function of the already exposed higher digits. Where the case is already excluded choose arbitrary words. The blocks lie within the enlarged range since $P\ll w$, $X=w^{2q}$. As in [PhaseRouteSampling, Section 5](PhaseRouteSampling.md), from $k'$ incompatible exponents in (4) retain $\gg_{b,\eta,l} k'$ with pairwise disjoint blocks, by a greedy selection. A block can meet only boundedly many others. Read the retained blocks in decreasing digit order, revealing intervening digits. Each exact match has its fixed conditional probability, so the match indicators are independent even for interleaved pairs. This gives an upper bound
$$
                       O_b(X)\exp(-c_{b,\eta,l}k')
$$
for the eligible, nonexceptional heights with $T_h=T$. Enlarging to the full interval does not require conditioning on $D\mid H$.

At least $\lambda X/2-o_b(X)$ regular heights are available. There are finitely many tiles. Hence some tile occurring on a fixed positive proportion has only boundedly many incompatible exponents in (4). With $n=\lfloor\log_b w\rfloor$, (4) omits at most $\epsilon n+O_{b,M}(1)$ indices in $[1,n]$. Take $\epsilon\downarrow0$ along a sequence and $w$ arbitrarily large for each choice. The bounds above are used at fixed parameters before moving to the next choice.

Finally one may decrease $\eta$ to zero and increase $M,l$ to infinity on that same sequence, choosing $w$ sufficiently large at each stage. Every earlier experiment still qualifies with the new allowances, since its meetings occur within the earlier width. Pass to a subsequence on which the tile is fixed. This proves (2) for every fixed set of parameters with one tile and one sequence. $\square$

The [finite checks](verify_shared_colors.py) test the equal-cost copies, the choice of a copy with constant partition, and the implication of a simultaneous coloring for transfers between origins. The argument in density is a hand proof. See [CyclotomicRanks](CyclotomicRanks.md) for the restrictions on these colorings.
