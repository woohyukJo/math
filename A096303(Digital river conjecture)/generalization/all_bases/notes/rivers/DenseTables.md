# Simultaneous early tables for every period

Let $b-1=D=2^\alpha m$ with $m$ odd and fix a nonzero cycle $\mathcal R$ of doubling modulo $m$, of length $\ell$. For $T_e(x)=x+s_b(x)+e$ use $e\ge0$, $x\ge0$, $x+e>0$ and the label of $x+e$. We count common visits, allowing unequal iteration counts. Put
$$
 L=\log b,\quad s=(\log L/L)^{1/3},\quad
 N=\lfloor b^{1-0.008s}\rfloor,\quad S=\lfloor b^{1-0.026s}\rfloor .
$$
Use the raised coefficient $C$ of [RaisedCoefficient](RaisedCoefficient.md) and the stable early tables $E_{C+i}$ of [SimultaneousCoverage](SimultaneousCoverage.md). A table contains one early first-hit pair $(\tau,w)$ per deadline phase.

For height $h$ put $P=b^h$, $Q=P/b$, $R=Q/b$ and $H=Dh$. Follow the consecutive blocks of length $P^2$ with local drifts
$$
               P-H-C-j,\qquad j=N,N-1,\ldots,i.
$$
Allow **every** initial offset in $[0,P+H+2b]$ with stable phase of this label at the local drift. Success at $i$ means visiting a listed point $-\tau P-1-w$ relative to the right end of block $i$, using $E_{C+i}$. The definition makes sense for every sufficiently large $h$ at fixed $b$.

**Theorem (hand argument).** For every sufficiently large base and each nonzero label, the upper natural density in $h$ of failures for **any** initial offset or **any** $0\le i\le S$ is
$$
          \boxed{\qquad O(1/(s^2 L))=o_b(1).\qquad}                 \tag{1}
$$
The constant is absolute. The good set may depend on the label. No hypothesis on an order modulo the period, a gap between coefficients or an early hit at the first exact coefficient is needed.

Consequently at all sufficiently large bases:

* The constrained minimum rank $r_*$ of [TileRanks](TileRanks.md) **divides $\ell$** and bounds the number $N_e(\mathcal R)$ of permanent classes for every drift. Also $N_e(\mathcal R)\le\min_{0\le i\le S}\alpha(E_{C+i})$ with the independence numbers of [LeadGraph](LeadGraph.md).
* At every sufficiently large exponent $k$ and $0\le e\le k^{1-s}$, the number of distinct first offsets at $b^k$ from **all** permitted starts below $b^{k-1}$ on this label is at most $\ell$. The total over all labels is at most $m$. In particular one can use any fixed exponent less than one for all sufficiently large bases.

The proof of (1) uses a logarithmic range of blocks on a single failing path. The same terminal tag at two different indices imposes a congruence. If few tags are available, the resulting rotation must have a small step after a short number of iterates. The required locations then disagree at the different scales.

## 1. Selecting the blocks

Use $a_0,\Delta=C-a_0,\omega,J_*$ and the $g$ cyclically ordered rotation orbits of size $u=\ell/g$ of [PeriodBound, Section 1](PeriodBound.md). Thus $g\mid Q$ eventually and $(u,b)=1$. On orbit $r$ put $v_r=C-c_r$ where $c_r$ is its first exact unit coefficient. We have
$$
 \Delta\le 2b^{1-s/30}+1,\qquad S=o(N),\qquad
 N+\Delta+5<J_*,\qquad J_*\gg b/L^3 .
$$
We use the original $C$ throughout. By the entrance reduction of [TableIntervals, Section 1](TableIntervals.md), as checked in SimultaneousCoverage and [PhaseRouteCuts](PhaseRouteCuts.md), a failure at any $i$ gives a witness through **all** the indices $S+4\le j\le N$ of PeriodBound, (3). Indeed the reduction to index $i+2$ uses the common two entrance intervals, then the last three blocks use coefficient $C+i$. Every block with index $j$ still has coefficient $C+j$. Every acceptable entrance through $i+2$ gives a listed point, so we have the exclusions for unaccepted entrances, including in block $j-1$.

First suppose $g\ge L^6$ or $\ell<b^{3/4}$. Section 3 of PeriodBound with string length $N-S-3$ gives failure density
$$
                   O((u+\ell/(N-S-3))/J_*)=O(L^{-3}).
$$
Indeed $u\le b/L^6$ or $u<b^{3/4}$ respectively. We charge one path, regardless of the terminal index chosen.

Henceforth take $g<L^6$ and $\ell\ge b^{3/4}$. Choose one rotation orbit $r$ in advance. In a witness the indices having this orbit just after their hold form a progression of step $g$ on our whole interval. The orbit must be active with $v_r\ge1$. At these indices put $q=j+v_r$ and denote the terminal depth by $w_j$, also the entry depth in block $j-1$. The input clock $t_j$ of the hold is strictly between $(q-2)Q$ and $qQ$.

## 2. Depths in a logarithmic range

Consider integer indices in the range
$$
            0.012sL\le\log(b/j)\le0.024sL .                         \tag{2}
$$
They lie between $S+4$ and $N$ and satisfy $\Delta=o(j)$. Write $K=\beta b/L$, $\beta=\Xi+\Lambda$ from [LongHarmonic](../comparison/LongHarmonic.md). Then
$$
 \frac{w_j}{Q}=K\left(\log(K/j)+\gamma_E+o_b(1)\right),\qquad
                   0.005sb < w_j/Q < 0.018sb .                      \tag{3}
$$
Indeed the following block has coefficient $a=C+j-1$. Before its sole hold the path stays nonnegative by the small-entry exclusion of PeriodBound. Its tentative passage time is $t_{j-1}+1=(j+O(1+\Delta))Q$. The orbit at that hold may differ from $r$, but the same bound $0\le v_{r'}\le\Delta$ applies. Formula (3) of LongHarmonic gives the first assertion, and $\log(K/j)=\log(b/j)-\log L+O(1)$ with $1/2<\beta\le2/3$ gives the second. The height errors are taken first, uniformly over the finite set of indices at each base.

Use disjoint unit intervals of $\log(b/j)$ with left endpoints in $4\mathbb Z$, wholly inside either
$$
 [0.012sL,0.014sL]\quad\text{or}\quad[0.018sL,0.024sL].
$$
Call these the upper and lower groups respectively, ordered by the **size of $j$**. There are $\gg sL$ intervals in each group. Endpoints $w_j$ from distinct intervals differ by at least $2KQ$ for large $b,h$.

## 3. The two charges and the first low cut

Use PeriodBound, Sections 1–2, with $J=\lfloor0.504 b\rfloor$ and
$$
                        K_s=\lfloor0.002sb\rfloor .
$$
At a fixed height of failure use the following counts for the selected witness and the indices in the chosen intervals on orbit $r$.

* In the second alternative of PeriodBound count the distinct fast positions $y_j((q-2)Q)$, calling this count $F$. Its estimate (6) bounds $F$ by a quantity with upper mean $O(u/b)$, since $\beta>1/2$. **No such position occurs in two different intervals.** In fact the proof in Section 4 there gives a difference of at most $Q+o_h(P)$ between the two $w_j$ if the positions agree. Its requirements on the endpoints are a positive lower fraction at the fixed base and the upper bound $0.8P$, both from (3). The removed clock weights at the earlier translated deadline are $b-o(b)$ because $q=o(b)$.
* In the first alternative there is a last nonnegative portion at $c_r+1$ after removing $(q-1)Q$ in time, with entry at most $JR$ and horizon $dQ$ where $d=b-q+1$. At its first low cut $a_j$ starting from index three, count the tag of the **preceding** high record. Let $t$ be the number of distinct such tags.

To justify the second count, use high-miss threshold $JR$ in one cell. The first-layer loss $Z^s_{r,h-1}$ of PeriodBound at length $K_s$ has upper mean at most $u$ by [HalfCell, Section 2](HalfCell.md), since $K_s+10+3\Delta<J$. The four-period exclusion has fixed slack by [ExceptionalPhases, Section 1](ExceptionalPhases.md), including at $c_r+1$. Its proof of projection from cut three applies to the allowed entry. A low cut exists since $w_j<0.8P$ and $d=b-o(b)$. In fact
$$
           w_j/Q-2-3\Delta-o_h(1)\le a_j
                   \le w_j/Q+2+o_h(1).                             \tag{4}
$$
For the upper bound either $a_j=3$ or the preceding high record gives position at least $(a_j-2)Q$ up to the negligible subsequent loss, by the reverse comparison below $P$. Thus there are at least three cells left. Remove $a_jQ$ from time and $(a_j-1)Q$ in position on the last excess portion if the endpoint is above that pivot. The translated entry is at most $JR$, even if the portion begins later. The continuing alternative at $c_r$ would give endpoint $(d-1)Q+O_b(h)$, so its small alternative proves the lower bound. If the endpoint is below the pivot this bound is automatic.

Consequently every such chain contains more than $K_s$ consecutive high records ending at a missing successor. By determinism, different terminal tags belong to different terminating components. Each costs at least $K_s$ in the loss by the longest-chain argument in HalfCell. Thus
$$
                      tK_s\le Z^s_{r,h-1}.                           \tag{5}
$$
The preceding record at $a_j-1$ is now justified in every case. Since $\Delta=o(K)$, (3) holds with $a_j$ in place of $w_j/Q$ and indices in different intervals have $a_j$ separated by at least $2K$.

## 4. A short step in the phase progression

Write $\sigma$ for doubling on the negative stable cycle and $p_j$ for the normalized phase after the hold before translating time. As in [HeightDensity, (7)–(8)](HeightDensity.md), the last high tag is
$$
             \sigma^{(j+v_r-1+a_j-1)Q}p_j,\qquad
                          p_{j-1}=\sigma^{P+1}p_j .
$$
Thus for equal tags we have
$$
             a_j-a_{j'}\equiv (j-j')(D+Q^{-1})\pmod u .             \tag{6}
$$
The fixed $v_r$ cancels. If $u=1$ all congruences are interpreted in the trivial group.

We claim that on every failure
$$
                       F+t(1+sb/u)\gg sL .                          \tag{7}
$$
Suppose otherwise along a sequence of growing bases with heights sufficiently large for (3)–(6), so that the left side is $o(sL)$. Only $F$ intervals can contain a fast position. Hence some upper interval and $\gg sL$ lower intervals use exclusively the first alternative on our orbit. In particular $t\ge1$.

Write all the indices of this orbit as $j=j_0+g k$ with $0\le j_0<g$ and put $\vartheta=g(D+Q^{-1})/u\bmod1$. By (6) there are $t$ constants $z_i$ on the circle such that
$$
                      a_j/u\equiv k\vartheta+z_i\bmod1
$$
for one of these constants at each first alternative. In the selected upper interval $k$ ranges through $M$ consecutive integers with $M\asymp b\exp(-v)/g$, where $v$ is its left endpoint in the logarithmic coordinate. By (3)–(4), the values of $a_j$ there lie in an interval of length at most $2K$. Hence all $k\vartheta$ there lie in a union of at most $t$ closed arcs of total length at most
$$
                    2tK/u=O\big(t(sb/u)/(sL)\big)=o(1).
$$

A complementary gap therefore has length at least $1/(2t)$. By the pigeonhole principle there is $1\le q'\le4t$ with $\|q'\vartheta\|\le1/(4t)$, using distance to the nearest integer. Following a progression of stride $q'$ from the first of the $M$ consecutive indices, the small signed step cannot cross that gap. Its total travel is less than one, so
$$
                   \|q'\vartheta\|\le 2q'/M .                      \tag{8}
$$
Here $M\gg t$ with $t/M\to0$ since $g<L^6$ and $t=o(sL)$.

In every selected lower interval take one $k$ divisible by $q'$. Such a choice exists since each interval contains more than $q'$ consecutive indices. These $k$ are $O(M\exp(-0.004sL))$. By (8), their $k\vartheta$ are within $O(\exp(-0.004sL))$ of zero modulo one. Consequently their integers $a_j$ lie within $o(K)$ of one of the progressions $uz_i+u\mathbb Z$, since $u\le b$. In $[0,0.02sb]$ there are only $O(t(1+sb/u))$ such centers including the $o(K)$ endpoint margins. Each can accommodate at most one lower interval by their separation. This contradicts the $\gg sL$ intervals and proves (7).

For each height take any one witness if present and zero counts otherwise. The two upper means and (5)–(7) give the failure density bound
$$
      O\left(\frac{u/b+(1+sb/u)\,u/(sb)}{sL}\right)
                        =O(1/(s^2L)).
$$
Together with the first case this proves (1).

## 5. Consequences

At $i=0$ this is regularity in [PhaseRouteCuts](PhaseRouteCuts.md). For each $0\le i\le S$, put $J_i=P+H-C-i$. At a successful height all natural inputs below $J_i$ at positive drift $a\le P/2$ with $(J_i-a)/D$ integral reach the indicated early table. Indeed the preceding blocks have coefficients $C+j$ when counted back from $i$, since $N+1<b$ and the prefix ends in maximal digits. Their jump bound gives the required initial offset and there are enough preceding steps to stabilize the phase. This is also the coverage definition in SimultaneousCoverage for the selected tables. The divisibility in [TileRanks](TileRanks.md) and the [LeadGraph](LeadGraph.md) bound follow. For instance, if all the rotation orbits are active, the restrictions in [MovingDeficits](MovingDeficits.md) on the case $r_*=\ell$ now apply without any additional regularity premise.

For the finite first offsets use $i=0$. Since $1/(s^2L)=s/\log L$, the success density exceeds $1-s/2$ for large bases. The proof of [PeriodBound, Section 5](PeriodBound.md) works with exponent $1-s$: choose $1-s<\gamma_2<(1-s/2)\gamma_3$ and $\gamma_3<1$, so there is a successful height between $\gamma_2\log_b k$ and $\gamma_3\log_b k$ for all sufficiently large $k$. Propagate the rank from drift near $P/3$ to $e+1$ at exponent $k-1$ by [NaturalRanks](NaturalRanks.md). The first child supplies the natural entries for the second one. Include [ZeroExit](ZeroExit.md) and sum over the finitely many labels of this base to obtain the total. $\square$

The [integer checks](verify_dense_tables.py) test the translated tags, the small-step estimate for rotation segments and the common-residue restriction on smaller indices. Neither (1) nor the unbounded quantifiers are inferred from sampled trajectories. The proof gives no explicit cutoff in $b$ and does not prove that all phases of a nonzero label meet.
