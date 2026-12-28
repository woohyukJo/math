# The meeting criterion in every base from 128 through 256

**Status.** Hand proof candidate with finite integer certificates. The additional cases below complete [RadixBand](RadixBand.md). The numerical verifications are on comparison inequalities and finite words. The proof treats unbounded starting values. It has not been formalized in Lean.

Let $128\le b\le256$ be an integer. Write $D=b-1=2^\alpha m$ with $m$ odd, and let $s=s_b$ be the base-$b$ digit sum. For every integer $e\ge0$ put $T_e(x)=x+s(x)+e$ on nonnegative integers with $x+e>0$.

**Theorem.** For every two permitted starts,
$$
 \boxed{\quad
     \exists u,v\ge0:\ T_e^u(x)=T_e^v(y)
            \quad\Longleftrightarrow\quad
       \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
      \quad}                                                       \tag{1}
$$
Different iteration counts are allowed. The base bounds in this statement are inclusive. No assertion about a uniform threshold of 128 for all larger bases follows from this finite range.

The forward implication is reduction modulo $m$. For the converse the zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). RadixBand handles 730 of the 742 remaining cycles. Here are the ingredients for the last twelve.

* A late hold with a passing fast comparison on its incoming orbit leaves a smaller right entrance. This saves two spatial cells.
* In a consecutive string of failed fast tests one may use the stronger lower bound on the fast coefficient **required by that failure**. At the first row of a longest possible string the smaller right entrance suffices.
* Two digit weights on subintervals verify the remaining tight time margins.

## 1. Data and numerical conventions

Use the negative stable lift of the physical doubling label and its rotation orbits $\mathcal P_i$ in doubling order. Use $c_i,a_i,g_i$ as in RadixBand, respectively the exact finite-peak threshold, the first unit coefficient and the first coefficient for speed $b$. Write $c=\min c_i$. On every cycle here [DigitWitness](../comparison/DigitWitness.md) and [OrderedCharge](../comparison/OrderedCharge.md) supply integers
$$
       c_-\le c_i\le a_+ \le C,\qquad
       g_-\le g_i\le c_-+0.60b,\qquad D_0=C-c_- ,
$$
and common early exit at $C$. At $a_+$ there is a trajectory reaching at least $P-o(P)$ by clock $P$ from a fixed height on each orbit.

We recall how to read the coefficients from these bounds. For every integer $c\in[c_-,a_+]$ the verifier checks a weight $0<r<1$ with
$$
  L_r r^{g_--c}\le1,\qquad r^{-(C-c+2)}+r^b<1+r,\qquad
                         L_z=\sum_{j=0}^D z^j .                     \tag{2}
$$
Use it at the true $c$. This is the width-one test of [LaunchRectangles](LaunchRectangles.md) for $N=1$, including the finite early table. The other numerical requirements there follow by RadixBand. By [UnitWeights, Sections 1–2](../comparison/UnitWeights.md) the first unit coefficients exist, have strict support and have unique tables. In fact
$$
                           c_i\le a_i\le a_+ .
$$
The proof of existence in Section 2 there works at $a_+$ since nonunit terms are strictly below one throughout the range through $C$. The near passage at $a_+$ is enough. We use $m_i=a_i-c_i$ for the individual differences.

A passing orbit means one satisfying the simple-target passage test of [LastReset](../comparison/LastReset.md) at $g_i$. The [inverse test](verify_radix_band.c) gives a length $N$ excluding $N$ consecutive failing orbits, with the closing edge required if the whole circle is tested. For the following table $y$ is the least representative on the negative lift, and $L$ is the largest representative below $D/2$. We omit $L$ when every test passes.

| $b$ | $y$ | $c_-$ | $a_+$ | $C$ | $g_-$ | $N$ | $L$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
|128|63|−1|3|3|21|1| |
|132|1|−7|4|4|55|1| |
|136|9|−7|−3|−2|32|4|36|
|136|63|−4|0|0|35|4|63|
|141|20|−10|−6|−4|36|3|40|
|142|47|−14|−9|−7|37|2|47|
|144|11|−6|−1|1|62|5|66|
|147|2|−4|0|2|51|5|64|
|147|6|−8|−4|−2|44|5|48|
|166|11|−8|−4|−3|40|4|44|
|256|1|−5|−1|2|60|8|64|
|256|127|−2|3|3|41|8|127|

When $N>1$ every rotation orbit on these ten cycles consists of one phase. For every representative $f$ immediately preceding the tag of a failing orbit, the lower bound on its assigned coefficient $\gamma=g_{i+1}$ is at least $L$. Both this fact and the exclusions of individual indices use (2) of [BackwardPhases](BackwardPhases.md), with the same candidate kept through all phases of an orbit. The common lower bound $L$ is deliberately weaker than some of the individual lower bounds printed by the inverse test.

## 2. An upper test depending on the orbit

Take an unheld nonnegative portion at coefficient $A$ on some orbit $i$. For position and time divided by $P=b^r$ use cumulative masses $V_z$ of [BernoulliLines](../comparison/BernoulliLines.md) and write $Q=P/b$. Suppose $g_i\ge F_0$, $a_i=a$, $c_i\ge d$, and put $p=F_0-a$. The data used below have $p\ge a-d$.

From an initial height at most $wQ+o(P)$ at an arbitrary clock, the following is sufficient to preclude reaching $P$ by clock $tQ+o(P)$:
$$
 \begin{gathered}
 L_z z^p\le1,\quad L_z z^{a-d}\ge1,\quad 0<z<1,\\
                  z^{a-A}(1-z^t)+z^b<z^w .                         \tag{3}
 \end{gathered}
$$
Indeed the factor on mass increments is at most $z^{a-A}$ by the unit line and the bounds for every other exponent in RadixBand, Section 2. Then (3) gives a strict gap from unit mass. The same argument applies if we replace $A$ by a larger coefficient when bounding that factor. The use of a constant extension before the start allows all the indicated entry clocks.

We also use a second version on shorter intervals. For
$$
                   p\le\log L_z/(-\log z)\le0.95 b^2
$$
the factor is at most $L_z z^{F_0-A}$. This dominates the unit term. It dominates the negative exponents since $F_0-d\le2p$. For exponent at least two use the higher line bounds as in [FastDelay, Section 2](../comparison/FastDelay.md), with $F_0\le g_i$.

For $0\le i<t$, $0\le j<b$, split the time cell with first two digits $i,j$ into two at third digit $\lfloor b/2\rfloor$. Start at $X=w/b$. On each such consecutive interval $[u,v]$, replace the upper bound $X$ by an upward rounding of
$$
    \min_z V_z^{-1}\left(V_z(X)+
                  L_z z^{F_0-A}\big(V_z(v)-V_z(u)\big)\right),      \tag{4}
$$
using two admissible weights and truncating mass at one. This is valid by induction for every record limit. If the result stays below one, compactness precludes a hit even with the indicated vanishing errors. The integer implementation is described in Section 7.

## 3. What the last hold leaves in the next block

Choose the placements of [VariableHeights, Sections 2–3 and 6](VariableHeights.md), using $D_0$ in the left allowance. The data give $D_0+N+1<0.139 b$, $g_--C\ge6$ and $2D_0+N+5\le b$. These inequalities provide the size margins in that construction. For the inner placement the forced late hold leaves a small arrival in block two, so only (2) is required to get from there to the inner list. Indeed if the hold is later than $(D_0+3)Q$ by the required margin, the translated coefficient is $c_-\le c$, with the original delayed or subcritical estimate. All other estimates in the choice of a physical height, including avoiding exceptional translates of each of the boundedly many endpoints, are unchanged. In particular we may apply the conclusion for a passing pre-hold orbit to **any** of the finitely many rows below.

Number physical blocks by $j$, decreasing towards zero. Let $i$ be the orbit after the last hold of a block and set
$$
                         q_i=j+C-a_i .
$$
For $j\ge3$ call an arrival in block $j-1$ left if its offset is at most $(D_0+j+1)Q$. A right arrival of width $w$ has offset in $[P-wQ-O_b(r),P+Dr+o_b(r)]$. Its incoming orbit in the new block is $i$ since removing $P$ clocks preserves the orbit.

With no hold after $jQ$ the arrival is left by the common test and the matched-cell argument of LaunchRectangles. If the last hold is at an input $t_*$ strictly between $jQ$ and $q_iQ$ and the **preceding** orbit passes, the arrival is also left. This is exactly the affine release in VariableHeights, Sections 4–6. It uses the actual $a_i$, the inequality $g_{i-1}-C\ge6$, and the bounds at the chosen placement. It does not require a ban on earlier holds.

For a last hold at $t_*\ge q_iQ$ one may always use a left arrival or a right arrival of width $m_i+2$ under the broad test in Section 5 below for $N>1$. Indeed the proof of [RadixBand, Section 2](RadixBand.md) only requires the mass inequality there through the first cell at $a_i$, and the terminal alternative from a polynomial entry at that coefficient. Here the number of remaining cells is $b-q_i\ge D_0+3$. The stronger special case below is all that is required for $N=1$.

**Narrow right arrival.** If the orbit before this last hold passes, the right width can be taken to be $m_i$. This assertion also works in block two, and gives a right arrival of this width or an offset of size $O_b(r)$ on the left.

For a hold later than $(D_0+j)Q+r^3$ the usual delayed estimate at $c_-$ gives the claim. Otherwise write $t_*=s_0 Q+\tau$, $0\le\tau<Q$, and $A=C+j-s_0$. Now $c_-\le A\le a_i$. Apply the two observations in VariableHeights, Section 4, with $c_-$ in the lower time margin. They use the coefficient $g_{i-1}$ on the unheld portion before the last hold. The spatial indices $g_{i-1}-A-1$ and $g_{i-1}-A$ are at least five and at most $0.60b$, and $s_0\ge2$. Thus
$$
                           (A-c_-+1)Q/b<\tau<Q-Q/b .
$$
Subtracting the time prefix on the left of this interval gives coefficient $c_--1$ on every positive portion after this reset until the next cut. All positive states through $(s_0+1)Q$ are $O_b(r)$, including a possible final sign change. All negative states have that same size by the ordinary complementary estimate. No affine release at a coefficient below $a_i$ is needed.

At this cut remove the time prefix $(s_0+1)Q$ on the remaining final nonnegative portion, with a later fresh crossing if required. Its coefficient is $A-1\le a_i-1$. If $m_i=0$ this is subcritical and the depth stays $O_b(r)$. Otherwise use the weight $z$ with $L_z z^{m_i}=1$ at the unit line, as in UnitWeights. The initial height is $o(P)$, there are at most $P-Q$ steps, and the mass factor is at most $z$. Thus in the limit the terminal mass is at most
$$
      \frac{z-z^b}{1-z^b}<
          \frac{z-z^{b+m_i}}{1-z^b}
                      =\frac{1-z^{m_i}}{1-z^b}=V_z(m_i/b).
$$
Here $1-z=z^{m_i}(1-z^b)$. A negative input on the last clock gives a small left arrival. This proves the narrow assertion.

## 4. The two final entrance checks when $N=1$

Both orbits in the case $b=132$, and the single orbit in the case $b=128$, pass. Thus block three supplies a left or a narrow right entrance to block two.

At a right entrance in block two let $a$ be the unit coefficient on the incoming orbit and $a'$ that on the next orbit in doubling order. Apply (3) with
$$
    F_0=g_-,\quad d=c_-,\quad A=C+2,\quad
       w=a-c_-,\qquad t=2+C-a'.
$$
There is no first hold by this clock on the right. We may use $a'=a$ at $b=128$ and the lower bound $a'\ge\max(c_-,a-6)$ at $b=132$, proved below. If a hold occurs later, it is the only one unless a subsequent hold is late even for $c_-$, by (2) on fresh entries. In the one-hold case the narrow assertion applies with the actual coefficient $a'$ on the post-hold orbit. Without a hold the delayed comparison in [WeightedBridge, Section 5](WeightedBridge.md) gives its left entrance in block one.

For a left entrance in block two the initial hold is before $Q$ by the fast estimate of LaunchRectangles. Again (2) on fresh entries excludes any further hold by $(D_0+2)Q+r^3$. This leaves the original two entrances into block one. Thus a left entrance there is within $Q+3Dr/2$ and a right entrance has at most the narrow width, or comes from a subcritical late hold. At a right entrance in block one use (3) with $A=C+1$, $w=a-c_-$, $t=1+C-c_-$ on the incoming orbit. Only a late hold is possible. For a left entrance use the original fast pivot and (2) for a subsequent hold. In either case WeightedBridge takes the path to the early table.

Here is the neighboring bound at $b=132$. If $a'\ge-2$ the result follows from $a\le4$. Otherwise $-7\le c_{i+1}\le a'\le-3$ with $i$ the incoming orbit index. Use [UnitMesh](../comparison/UnitMesh.md) at its upper coefficient $a'$ on $\mathcal P_{i+1}$. Its (1) holds with weight $0.935$ for every indicated pair by the rational checks, since $g_{i+1}\ge55$. Hence an upper trial succeeds at some $d'\le a'$. Use the witnesses obtained in Section 3 there for each parameter $\sigma p$ with $p\in\mathcal P_i$.

Delay such a witness by one clock with coefficient $d'+1$. It obeys the ordered upper inequality since $s(t+1)\le s(t)+1$, with normalized parameter $p$. Discard a last step beyond the deadline if needed. In the notation of UnitMesh, with successful order $h$, the deficit before this discard is at most $\Gamma_h(d')$, and a discarded step costs at most $D(h+1)+b$. Their sum is below $b^{h-1-b^5}$ by (2) there. The entry size is unchanged, and attainment of this weaker target still occurs first in the last clock cell by the same short-cell bound. Thus [FractionalTracking](../comparison/FractionalTracking.md) at speed one applies on $\mathcal P_i$ and gives a near passage at $d'+5$. This is at most $a'+5\le2<C$. The strict nonunit bound in the proof of UnitWeights again shows $a\le d'+5$. This proves the claimed inequality with room to spare. We did not apply the numerical hypotheses of UnitMesh at the larger incoming unit coefficient.

## 5. Longer strings

In the ten remaining cases $N>1$. First use the broad right width $m_i+2$ in block two. We check
$$
      L_z z^{g_--a_+}\le1,\qquad
                z^{-D_0-2}+z^{b-D_0}<1+z^2 .                       \tag{5}
$$
These are the bounds of RadixBand for this block, with $a_+$ in the first exponent since the actual $a_i\le a_+$. The delayed first-cell inequality and the broad arrival in Section 3 follow as in RadixBand, Sections 2–3. In detail, $2 z^{m_i+1}>z+z^b$ follows by multiplying the second inequality by $z^2$ and using $m_i\le D_0$. At $a_i$ all nonunit contributions are at most one because $L_z z^{m_i}>1$ and $L_z z^{g_i-a_i}\le1$. On entering block two with the broad width, (5) excludes a hold by $(D_0+2)Q+r^3$. The first-step and late-hold arguments there and in block one are unchanged. Thus any failure to reach the table requires an entrance to block two which is neither left nor broad right.

Call a row $j\ge3$ exceptional if its last hold is strictly between $jQ$ and $(j+C-a_i)Q$ and its preceding orbit fails the passage test. By Section 3, a row which sends neither a left nor a broad right entrance must be exceptional. If a nonexceptional row has a passing orbit before its last hold, the right arrival, if needed, has the narrow width. A row with no hold gives a left arrival.

Assume the table is missed. Read the rows backwards from block three. We show inductively that they give $N$ consecutive failures. Suppose row $j$, $3\le j\le N+1$, is exceptional and belongs to a string of $k=j-2$ failures down to block three. Every already processed row closer to the terminal block has only one hold. Write $f$ for the phase immediately preceding the tag of the failing pre-hold orbit of row $j$. Its index and the next $k-1$ indices must all be allowed by the inverse test. Use $F_0=L$ on this orbit, as certified in Section 1. Let $a$ be its unit coefficient and take $d,d'$ lower bounds on the finite-peak thresholds on it and the following orbit. In the first instance use $c_-$ for both. Section 6 supplies the only refinements.

For this configuration verify the upper test (3) or (4) at
$$
              A=C+j,\qquad t=j+C-d',\qquad
           w=\begin{cases}
                a-d+2 & j\le N,\\
                a-d & j=N+1 .
              \end{cases}                                         \tag{6}
$$
These inequalities include every $d\le a\le a_+$. They preclude any second or subsequent hold at the exceptional time, since the ordinary portion before the last hold would then be from a reset or sign change of size $O_b(r)$. In particular the current row has one hold. A left entrance is impossible since it would give an earlier first hold before $Q$. A right entrance within (6) is also impossible, by the same test on the first hold.

For $j\le N$ this excludes every broad right entrance. Thus the preceding row $j+1$ must be exceptional and contributes a new failing test. Its post-hold orbit is the pre-hold orbit of row $j$, because all intervening clock changes are by multiples of $P$. Hence the failures are consecutive. At $j=N+1$ a preceding row with a passing pre-hold orbit would give the excluded left or narrow entrance. If the preceding row has a failing pre-hold orbit, it already supplies the $N$th failure, even without knowing the clock of its last hold. This is the reason that the added width two can be omitted in the last line of (6). Both possibilities are impossible.

## 6. A local lower bound on three rotation orbits

Only the cycle with $(b,y)=(256,1)$ uses additional information. For its phases $2,4,8$ we use $c_i\ge-4$. The rotation orbits are singletons and every translation by a multiple of $b$ preserves the parameter. Thus the lower test in [DigitWitness, Section 5](../comparison/DigitWitness.md) can be applied separately on each orbit.

Use its short word at $-12$ and the longer word at $-5$ with floor $15D$ and initial allowance $18D$. On each of the three phases the short word returns to the floor or below. In the longer word after seven short cells the current bound is at most $18D$ and the translated coefficient is $-12$. The remaining short cells except the last are then skipped by the short-word result. The last is tested directly from $18D$ and returns to the floor or below. All arguments on explicitly tested cells are below $b^3$.

For the change of floor, first treat $15D<H\le b^6$ using the pivot $b^{11}$ in DigitWitness. The fresh allowance $12D$ fits the new starting floor, the block exponent is nine, and $H+(b^9+1)12D<b^{11}$. Thus the peak through floor $b^6$ is at most $2b^{11}$. For $H>b^6$ take
$$
      l=\max(25,1+\lceil\log_b(2H)\rceil),\quad H'=(l+1)D,\quad
      m=\begin{cases}
          11 & H'\le b^6,\\
          \max(25,1+\lceil\log_b(2H')\rceil)& H'> b^6 .
         \end{cases}
$$
Then $H'<H$ and $H+(b^{2m+1}+1)H'<b^l$, by the first case at $l=25$ and then by increments. In the second case $l>b^5$ and $b^{2m+1}\le\max(b^{51},4b^5(H')^2)$ suffices. The same return on the last $2b^m$ inputs proves the induction. This proves the local bounds.

The phase on which to take $d$ in (6) is $\sigma f$, and that for $d'$ is $\sigma^2 f$. Thus the local check is used only when the indicated phase is $2,4$ or $8$. Every other use retains $c_-$.

## 7. Reproduction and scope

Compile the C99 programs and generate the two output files as in RadixBand. Use the current [phase executable](verify_radix_band.c), which also prints the least surviving coefficient per orbit, with zero for a rejected orbit. Pass the same three arguments as in RadixBand to [verify_full_band.py](verify_full_band.py). It first repeats the joint test there. It then checks the twelve remaining cycles, the local floors, the transfer weight at 132 and each possible string used above.

For the ten longer strings there are 625 instances of (6) after the phase test. The single inequality (3) suffices in 617. The remaining eight use (4), at the following six distinct parameter choices. Heights in the last column are rounded upwards in millionths of $P$.

| $b$ | $F_0$ | $a$ | $d$ | $A$ | $t$ | $w$ | Upper height |
|---:|---:|---:|---:|---:|---:|---:|---:|
|136|36|−3|−7|3|10|4|345772|
|256|64|−2|−4|10|14|4|305345|
|256|64|−1|−4|10|14|5|320804|
|256|64|−3|−4|11|15|1|266633|
|256|64|−2|−4|11|15|2|305345|
|256|64|−1|−4|11|15|3|320804|

For each weight the verifier checks both support inequalities by enclosing integer powers, using denominator $10^{27}$. It rounds the available mass upward at each subinterval and the inverse upward on a grid of spacing $b^{-8}$, as in FastDelay. Weight proposals do not enter the proof until certified. These counts and the unbounded-order arguments above prove (1). $\square$
