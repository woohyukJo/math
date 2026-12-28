# Universal tests at all positive power speeds

**Status.** Hand proof candidate for two computability results about the auxiliary comparison. It does not classify the logical complexity of the generalized digital river conjecture.

Fix $b\ge11$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, an integer $v\ge1$, $U=b^v$, and one minimal stable rotation orbit as in [SupportedRecords](SupportedRecords.md). Use integer clocks increasing by one. The tests use
$$
 x(t+1)=F(x(t))+a-s(t),\qquad
                x(t)-t+a-1\equiv 2^t p\bmod D                       \tag{1}
$$
or the ordered upper version with $\le$ and the same phase condition, with $p$ in the given orbit. All starting clocks are allowed, and only nonnegative states are used.

**Theorem.**

1. For (1) let $g_v$ be the least integer coefficient admitting an infinite path of speed $U$ from a finite input. There is a computable nondecreasing integer sequence, eventually equal to $g_v$, uniform in $b,v$ and the orbit. Thus for any integer $A$ the assertion $g_v\le A$ is $\Pi^0_1$, a universal quantifier over a decidable finite predicate. The number of strict changes is at most
$$
        \begin{cases}
             \lceil b/2\rceil+7,&v=1,\\
             2D-\lceil b/2\rceil,&v\ge2 .
        \end{cases}                                                  \tag{2}
$$
2. For the ordered upper comparison the corresponding least coefficient $\bar g_v$ is computable by a terminating algorithm. At that coefficient there is a path obtained by translating a finite piece indefinitely. The bound $\bar g_v\le g_v$ follows by inclusion.

In either version the least coefficient of the limiting line, of a single infinite path with this speed, and of a passage from $o(S)$ to $US-o(S)$ by clock $S$ on unbounded powers are the same. The statement about the exact rule makes no assertion that an infinite path exists at **every** larger coefficient.

These results differ from [UnitTrials](UnitTrials.md), which concerns speed one and uses large-base estimates. The finite grids in the present proof can be enormous. We give no polynomial running time and no stopping rule for the last change in the exact sequence.

## 1. One trial coefficient

Write $c_-=1-\lceil D/2\rceil-3$. By [FastLines](FastLines.md) and [SharpLines](SharpLines.md) the two least line coefficients lie in the same computable interval $[l,u]$, with
$$
 l=U-vD,\qquad
 u=\begin{cases}
         \lceil b/2\rceil+8,&v=1,\\
         U-(v-2)D-\lceil b/2\rceil,&v\ge2 .
    \end{cases}
$$
For $v=1$ we deliberately start at one, even for a nonzero phase. The line equivalences except for occurrence of a single upper trajectory follow from those notes and SupportedRecords. The upper version of that occurrence is proved below.

Try the coefficients $a=l,\ldots,u$ in increasing order. At the trial for $a$ assume effective exclusions as in [FiniteWeights](FiniteWeights.md) at all integers below $a$ for speed $U$. At the first trial use the exclusions from SharpLines as detailed in FiniteWeights, Section 2. At every $w>v$ use only $l_w=b^w-wD$. We have the two supporting inequalities (1) of FiniteWeights with $l_v=a$ at $p=2U$ and $p=3U$. Indeed $c_-\ge a-p$. For $v=1$ use $\lceil b/2\rceil+8-c_-=b+10<2b$, and for larger $v$ the claim follows from $a\le U$. At $w>v$ use $l_w>b^w/2$ and $b^{w-v}/2>1+3(w-v)$ if $v\ge2$. At $v=1$, $l_2>u+3b$ for $b\ge11$, and the higher inequalities follow by increments.

Put $S=b^n$, $L=US$ and use the following finite list at this trial:
$$
 \begin{array}{ll}
  \text{entries}&0\le t_0\le S,\quad 0\le x(t_0)\le n^{12},\\
  \text{records}&\text{first hit of }L\text{ by }S,\text{ or a miss with }
                       x(S)\ge L-1-n^5 .
 \end{array}                                                        \tag{3}
$$
For an upper comparison one may enumerate all admissible integer states and transitions up to the target. Larger outputs at a first hit are bounded by the digit gain. The test of emptiness is finite for both rules.

## 2. An empty list proves a uniform exclusion

There is a computable $n_*$ at this trial such that emptiness of (3) at **any** $n\ge n_*$ implies emptiness at every larger order. Moreover it certifies an effective exclusion for $a$ at speed $U$.

Take $k$ with $a+1-Dk<c_-$. Use [FiniteWeights, Section 1](FiniteWeights.md) to obtain $\theta,\eta,\delta_0$ and a cutoff. On $[0,bS]$ start at any clock with height at most $\theta L$, decreasing $\theta$ below $1/4$ if necessary. In the $i$th interval $[iS,(i+1)S]$ use pivot $iL$, $0\le i<b$. Then
$$
                       x(t)\le(i+1)L+3b I_n,\qquad
              I_n=D(n+v+2)+|a|+3 .                                \tag{4}
$$
On nonnegative excesses until the first hit of the next pivot, prefix removal is exact with unchanged coefficient and allowed phases. Crossings from below have height at most $I_n$. Apply the early exclusion through $(1-b^{-k})S$. After a hit use nonnegative excess above the next pivot and the terminal clock prefix of weight $Dk$. The unrestricted upper coefficient is at most $a+1-Dk$, so the peak from any such crossing is at most $3b I_n$ by [SpeedB, Section 1](SpeedB.md). Thus the inherited allowance holds for the next cell. All estimates are valid up to first violation, since the positions involved are below $b^{n+v+2}$.

Suppose (3) is empty at $n$. At the penultimate cut $((b-1)S,(b-1)L)$ there cannot have been a hit of its target by its clock, nor can there be a miss within $n^5$. Either would project from the penultimate cell into (3). Indeed (4) excludes a hit before that cell, and an excess over $(b-2)L$ in it has entry at most $3bI_n\le n^{12}$ on its last portion before the event. The original entry in this cell, if any, is below that pivot.

In the final cell every crossing of $(b-1)L$ from below is now delayed by at least $n^5/I_n$ local clocks with entry at most $I_n$, also in the case of a later original start. Up to the first possible attainment of $bL$ the translated rule is unchanged. The effective late bound gives
$$
                     \text{peak through }bS\ \le(b-\eta)L .         \tag{5}
$$
Use also (4) on the earlier cells. This is strictly below $bL-1-(n+1)^5$ for large $n$. Since $(n+1)^{12}\le\theta L$ the list at $n+1$ is empty, as asserted.

All thresholds are effective. For example require the phase translation order and the cutoff for $S$ in FiniteWeights, $3bI_n\le\min(n^{12},\theta L,(1-\eta)L)$, $n^5/I_n$ above the late cutoff and $I_n\le\delta_0 U n^5/I_n$. Require also $\eta L>1+(n+1)^5$, $(n+1)^{12}\le\theta L$ and $n^5<L/2$. Each holds above a computable cutoff by polynomial comparison or domination by a power of $b$.

When (3) fails to have a record, (5) applies at every following order from the given **fractional** allowance. This is precisely the next exclusion, with $\epsilon$ at most $\eta/b$ and $2\delta\le\theta/b$, reducing $\delta$ further as required in FiniteWeights. This step is why the next weight calculation can be carried out effectively. An exclusion only from a polynomial floor at one order would not by itself supply that input.

## 3. Enumerating the failures

At a trial coefficient below the least one there must be an empty list eventually. Otherwise infinitely many lists give a limiting attainment of $U$ by time one from zero, excluded by FastLines at the least coefficient with the strict exponential factor for any smaller coefficient. At the least coefficient the line precludes the exclusion in Section 2.

Consequently one algorithm prepares the finite grids, searches (3) in order above the resulting cutoff, and moves to the next coefficient whenever a list is empty. During all computations it reports the current coefficient, initially $l$. After $s$ elementary machine steps the report $a_s$ is computable by a finite simulation. The preceding proof gives
$$
                       g_v\le A\quad\Longleftrightarrow\quad
                              \forall s,\ a_s\le A                 \tag{6}
$$
for the exact algorithm, and likewise for the ordered upper version. The total possible increases are at most $u-l$, giving (2). The absence of a stopping criterion in (6) is important even though each change certifies a permanent exclusion.

## 4. Positive certificates for the upper rule

We now prove that a true least upper coefficient has a finite witness for indefinite repetition. The subsequent search uses the same certificate as [GrowthEquivalence, Section 7](GrowthEquivalence.md) at stride one, with the specific speed $U$. We give the extraction because the least coefficient for this speed can be higher than the first coefficient of any positive growth.

At the true trial $a=\bar g_v$ no list beyond the cutoff is empty. Take arbitrarily large orders $H$ and one path in (3) at that order, ending at its record. Use
$$
        n=\lfloor H^{1/4}\rfloor,\quad S=b^n,\quad L=US,\quad
               r=H-n,\quad J=b^r .
$$
Thus the record is at the first hit of $JL$ by $JS$ or within $1+H^5$ of $JL$ there. Divide into $J$ cells of lengths $S,L$. In every such cell the cap is $(j+1)L+O_b(n)$, $0\le j<J$. Indeed the original $H^{12}$ fits $\theta L$ for large $H$. Fresh crossings of $jL$ cost at most $O_b(H)$ and also fit. When crossing the **next** pivot $(j+1)L$ in the cell, the crossing input must be at least $jL$ because the full positive step is $O_b(H)=o(L)$. After removing $jL,jS$, its crossing size is at most $D(n+v)+|a|+1$. The terminal clock prefix in (4) therefore gives an overshoot cap $O_b(n)$ independent of the number of cells. The matched prefix and terminal upper calculations remain valid since $s(j+1)-s(j)\le1$ for all $j$.

Every complete interior cell $1\le j<J-1$ is present and has endpoint at least $(j+1)L-H^4$. In fact a gap of $H^4$ below its pivot at the beginning of any cell $j\ge1$, or any missing start at that cut, delays each local crossing by $\gg_b H^3$ steps from entry size $O_b(H)$. The late estimate in Section 2 restores a gap $\eta L$ at the next boundary, precluding the record by iteration. The same argument excludes a drop below $jL-H^4$ at any input of a complete interior cell, since recovery from such a drop also delays all further crossings. These statements do not restrict the size of a downward step of an upper path in advance.

In a regular cell $b\nmid j$, a crossing of $jL$ from below in the cell has excess $O_b(n)$ because the previous position prefix has weight $s(j)-1$ and the clock prefix has weight $s(j)$. Its last nonnegative excess, continuing to the endpoint, must therefore start before local clock $V=n^2$ by the late estimate. At that cut the nonnegative excess is $O_b(V)$ by (2) of FiniteWeights, since $a$ is fixed. It is still below $L$ there. In other cells the same bound on the entry time with $H^2$ in place of $V$ follows from the crossing size $O_b(H)$.

To repeat a piece we need the local position in $[-L,L)$ throughout each cell. The lower side already holds. Use the upper clipping in [GrowthEquivalence, Section 4](GrowthEquivalence.md) on the complete cells, replacing any excess at least $L$ by the largest value below $L$ of the same residue modulo $D$. This preserves the selected interior cuts at $V$. To recall why the estimates suffice, the new input has digit sum $D(n+v)-O_b(1)$ in the cell. It can supply any required output below $L$ at a clock of digit cost below $D(n+v)-O_b(1)$, with the constant chosen large enough. At higher costs the original overshoot is $O_b(1)$, by using a fixed number of preceding inputs of cost at least $D(n+v)-O_b(1)$ and the cap $O_b(n)$. A crossing in these inputs from below has bounded overshoot, and an older overshoot decreases by at least $Dn/2$ per input while above. At the end of the cell use the costs $Dn-s(i-1)$ at distances $i$ before its end, since $v$ is fixed. In all these cases the clipped input dominates the old one in the upper inequality. Clipping an output downwards is allowed. At a cell boundary the change from bounded old excess to a bounded deficit also gives an admissible following step by the negative chart with its high borrow. The clipping uses the freedom of the **upper** rule.

Let $\ell$ be a common period of doubling on the chosen stable residues, at most $b-2$ for a nonzero cycle, and take $\ell=1$ for zero. At the regular indices
$$
           j_0=1,\qquad
                j_l=1+\ell\sum_{i=1}^l b^i,\quad 1\le l\le r-1 ,
$$
the $r$ local heights at clock $V$ cannot strictly decrease since $V=o(r)$. Take a consecutive nondecreasing pair and put $j=j_{l-1}$, $d=\ell b^l$. The cut residues agree. Lower the last output to the starting local value in the final cell. Translate the segment by $dS$ in clock and $dL$ in position for each new copy. At a nonnegative input the local rule is unchanged. At negative inputs the cell index $i$ satisfies $j<i\le j+d$ and $\nu_b(i)\le l$, so $\nu_b(i+td)\ge\nu_b(i)$ for every $t\ge0$. The signed digit contribution can only increase. This is the repetition of GrowthEquivalence, Section 5, at the required slope. It proves the existence of an infinite upper path of speed $U$.

One can enumerate all such finite pieces in parallel with the exclusion search of Section 3. At a smaller coefficient the negative search terminates. At the least one the positive search terminates. Any earlier positive certificate would itself supply the required line, which is impossible. This proves computability of $\bar g_v$. $\square$

The [checks](verify_finite_weights.py) cover finite grid comparisons, the slack at a failed trial and the indices of a repeatable piece. They do not run the unbounded search to a stopping point on the exact rule. Computing these first line coefficients does not decide whether two arbitrary physical starts meet.
