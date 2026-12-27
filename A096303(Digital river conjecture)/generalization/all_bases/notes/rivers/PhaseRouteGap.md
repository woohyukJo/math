# A phase collision when neighboring first coefficients differ by three

Work with the rotation orbits $\mathcal P_i$ of the negative stable cycle, indexed so doubling advances $i$ by one modulo $g$, as in [RecordRuns](RecordRuns.md). Let $c_i$ be their first exact unit-speed coefficients. A rotation orbit is active if its table at $c_i$ contains an early hit. Write
$$
                  M=\max_i c_i,\qquad L=\log b.
$$
The following is a sufficient condition on the coefficients. It does not require any difference of leads within an early table.

**Theorem.** Fix an upper bound on the period $\ell$. Take a sufficiently large base in terms of this bound. Suppose there are no adjacent maxima in the cyclic list $(c_i)$ and for some $i$,
$$
       c_i=M,\qquad c_{i-1}\le M-3,\qquad
                  c_{i-2}=M\ \text{or}\ c_{i-2}\le M-3 .             \tag{1}
$$
Then the number of permanent classes on this label at every drift is at most the largest proper divisor of $\ell$. For prime $\ell$ this proves coalescence on the label at every drift.

In particular, for a label of period two with two rotation orbits, a difference of at least three suffices. The case of two orbits at this period is $2\mid b$. If both orbits are active then [LowerTerminal, (6)](../comparison/LowerTerminal.md) already bounds the absolute difference by three. Consequently a counterexample for this label in sufficiently large even bases would require both orbits to be active, all their critical tags to be early, and **the two first exact coefficients to differ by at most two**. We have not proved that condition (1) occurs, or excluded a smaller difference.

The proof follows the same list through the three coefficients $M+1,M,M-1$. At $M+1$ one missing passage can still leave a large offset. A choice between several physical carries tests this offset. At $M-1$ the two selected phases are forced to have different corrections.

## 1. The row tests and the heights in use

Keep $C,a_0,\Delta=C-a_0,P=b^h,H=(b-1)h,Q=P/b$ of [SimultaneousCoverage](SimultaneousCoverage.md) and use [PhaseRouteCuts](PhaseRouteCuts.md). We have $a_0\le c_i\le C$, $\Delta=o(b)$, and $g\le\ell$ is bounded. If any phase is a miss at its first exact coefficient, or if $M=C$, the criterion of RecordRuns already gives one class. Indeed the length of the required string tends to infinity and the excluded phase or zero gap prevents that string for a suitable rotation. Thus we assume that all critical tags are early and $M<C$.

For the bounded periods in use, $\omega=1-U-a_0/b$ is bounded away from zero by [LogarithmicCount, Section 2](LogarithmicCount.md). Here $U$ is the largest translated mean fractional part on the negative stable lift. Also $\Xi\ge1-U$ by [RotationStep](../comparison/RotationStep.md) and $a_0/b=-\Lambda+o(1)$ as in [PassageExponent](../comparison/PassageExponent.md). Use
$$
                        J=\lfloor b\omega/100\rfloor .
$$
For each $B\in[M-1,M+1]$ the test at coefficient $A=B+D-1$ of PhaseRouteCuts is available. In fact $A/b=1-\Lambda+o(1)$ lies in the interior range of [FrontRows](FrontRows.md), with a fixed margin depending only on the bound on the period. Its left width in units of the row length can be taken above $2J/b$ since $1+\Xi-A/b\ge\omega-o(1)$. The other margin follows from $\Xi\le1/2$ and $\Lambda\le1/6$. We use only $0\le t\le5$ in that test, with row lengths $P/b^t$. The number $C-B$ of further complete blocks is at most $\Delta+1$, so it fits the prefix in PhaseRouteCuts.

For arbitrarily large regular heights all the additional estimates below will hold simultaneously. In particular (4) of PhaseRouteCuts gives the bound by the count of corrected phases at every indicated cut and scale. By [TileRanks](TileRanks.md), it suffices to rule out $r_*=\ell$. If this equality holds, no collision of two corrected phases can occur in any of these tests. We assume this absence for the rest of the proof.

## 2. A short list of possible displacements at $c_i+1$

For any orbit of first coefficient $c$ with $c+1\le C$, take a nonnegative exact portion at $c+1$, starting at an arbitrary clock with height at most $h^{12}$, having no hit of $P$ by $P$. At a set of heights of lower density $1-O_\ell(1/b)$, simultaneously for all these orbits and entries, the endpoint $w$ satisfies at least one of
$$
 \begin{array}{ll}
       w\le JQ,\\
       P-1-w=P/b^t+O_b(h) &\text{for some }1\le t\le5,\\
       0\le P-1-w\le P/b^5 .
 \end{array}                                                       \tag{2}
$$

To see this, use the first-layer loss $Z_{1,n}$ of [LinearClasses, Section 2](LinearClasses.md) at $n=h-1$, with high threshold $J$ and $K=\lfloor J/20\rfloor$. This loss has upper mean at most the size of the orbit. Discard orders with $Z_{1,n}\ge K$, at cost $O_\ell(1/b)$ in upper density, since $K\gg_\ell b$. Do so at all five successive orders $n=h-1,\ldots,h-5$ on all the orbits. The number of such tests is bounded in terms of the period.

At the first order use the cuts $jQ$ from $j=2$. A low cut at $j\le K+2$ gives either $w\le(j+2+3\Delta)Q+O_b(h)\le JQ$ or $w=(b-1)Q+O_b(h)$ by translation to $c$ and [LinearClasses, Section 1](LinearClasses.md). A first low cut later would terminate a chain of at least $K$ high records, contradicting the retained loss bound. If all cuts through the last are high, projection to the last cell gives a miss at order $h-1$ with **unchanged deficit** and entry at most $(h-1)^{12}$. Its phase belongs to the same orbit by the clock translation. Here and at each succeeding order use the projection of [IntermediateCounts, Section 1](../comparison/IntermediateCounts.md) with the larger threshold of LinearClasses. The allowance for the first cell is valid since the initial polynomial is negligible at that scale.

After a projection, the small alternative $w'\le JQ/b$ in this smaller problem cannot persist as a separate case if the projected miss had height at least $JQ/b$. To avoid the endpoint equality issue, the actual small bound from the low cut is **strictly below** $JQ/b$, by $K+4+3\Delta<J$ at large bases and the fixed-base height cutoff. The same reasoning applies after any further projection. Thus the first low cut gives a displacement $P/b^t+O_b(h)$, or the five projections leave deficit at most $P/b^5$. This proves (2).

## 3. Three types of launch from near the row origin

At the block of coefficient $B$ let $x$ denote its incoming offset, $\chi$ its phase and $\chi'=2^{P+1}\chi\bmod m$ its predicted outgoing phase. The comparison orbit for this launch is that containing the negative stable lift of $\chi'$. This follows from the separate first step and the deadline tag as in [NextTables, Section 3](NextTables.md). All starts below are stable from the preceding blocks.

Here are the launch rules needed in the proof.

1. **At least two above the first coefficient.** Suppose the orbit has coefficient $c$ and $B\ge c+2$, with $B\le C$. If $x$ is a bounded nonnegative integer or $H+O_b(\log h)$, the block gives the canonical record of [LowerTerminal, Section 2](../comparison/LowerTerminal.md) for that tag. In fact the initial signed depth $H+B-1-F(x)$ is in $[-2H,h^{12}]$. The first physical offset is again bounded or $H+O_b(\log h)$, and its phase is $\chi'$.
2. **At the first coefficient.** When $B=c$, an input from a known preceding canonical record gives its critical record and phase $\chi'$ on a density-one set of heights. This is the prescribed-input claim of NextTables, Section 3, using [TypicalLaunches](../comparison/TypicalLaunches.md). It is used only for the finitely many prescribed formulas, not an arbitrary selection from the interval $H+O_b(\log h)$. The output is bounded or $H+O_b(\log h)$.
3. **Three above, with a larger input.** If $c+3\le B\le C$ and $0\le x\le P/b^5$, the output is bounded or $H+O_b(\log h)$ with phase $\chi'$. No assertion of a prescribed record is needed in this case.

For the third rule, the initial negative depth recovers by $P/b^5+1$ as in Section 4 of PhaseRouteCuts. At clock $R_0=P/b^2$ a remaining negative magnitude is at most $H+o_b(h)$. All hits of $P$ by its own clock on nonnegative portions from polynomial height have bounded positive lead and bounded overshoot, by [FirstUnitCoefficient, Section 1](../comparison/FirstUnitCoefficient.md) and [PhaseBridgeEntry, Section 2](PhaseBridgeEntry.md). An initial nonnegative input and every fresh nonnegative entry are polynomial. Thus any such hit gives the stated output and time. In the absence of a hit, apply the delayed argument of [LowerTerminal, Section 3](../comparison/LowerTerminal.md) with reference $A=B-1$ on this single orbit. It uses only the arrival bound (3) there at $A\ge c+2$ and the speed-$b$ crossing on boosted intervals. Taking the last fixed shift large enough, all aligned clock shifts are multiples of $g$, so the orbit in that bound is unchanged. The initial shift $R_0$ corresponds to $L=1$ in [PhaseBridgeDelay, Sections 3–4](PhaseBridgeDelay.md). At the last fixed shift $S_0$ the propagated estimate up to shifted clock $P-2S_0$ gives depth at least $P-O_b(1)$ by physical clock $P-S_0$. Indeed the possible watched level there is $P-2S_0$ or $P-S_0$, of bounded order. Thus a negative input at the last clock $P-1$ is impossible since each loss is $O_b(h)$. At the deadline the same estimate with shifted clock $P-S_0$ gives bounded deficit. This proves the third rule.

A fourth observation concerns $B=c-1$ from the small inputs in the first rule. No hit is possible, and the deadline depth is at most $JQ$ with negative part $O_b(h)$. For $c=a_0$ use the subcritical bound. Otherwise use [FirstUnitCoefficient, (6)](../comparison/FirstUnitCoefficient.md) on the initial or last nonnegative portion, which has polynomial entry. Its peak is at most $(2+3\Delta)Q+O_b(h)<JQ$ since its table is empty. This proves the observation, with the convention of PhaseRouteCuts for an earlier negative arrival at clock $P-1$.

## 4. The forced collision

Use the regular heights that also satisfy (2) and rule 2 of Section 3. They form a set of positive lower density for all sufficiently large bases, by the bounded-period conclusion of SimultaneousCoverage and the finite exceptional-set estimates above. At the start there are $\ell$ table members with distinct phases. Through the blocks from $C-1$ down to $M+2$ all give their predicted phases, by rule 1. This range can be empty. When $M+1<C$, each incoming offset at $M+1$ is therefore a known formula from the preceding block. When $M+1=C$, use the known outputs of the initial table directly and omit the following analysis of the $M+1$ block.

Use phase indices in doubling order, so multiplication by two advances one place. For each block the predicted phases use all indices if the previous ones did. The preceding index to a predicted phase on orbit $i$ lies on orbit $i-1$. From one block to the next the orbit of a given predicted trajectory advances by one, since $g\mid P$ and the physical phase rotates by $P+1$.

In block $M+1$, a nonmaximal orbit has a known canonical output by rule 1. Take any predicted phase on a maximal orbit. Its predecessor in phase order has just such a known output by the no-adjacency assumption. The maximal trajectory is at $c+1$. A hit gives the expected small offset and phase by the upper record bound as above. Without a hit use (2) on the last nonnegative portion, or the signed small case if the depth is negative at the end. In the first case of (2) the ordinary row test $t=0$ of PhaseRouteCuts gives corrected phase $2^{-1}\chi'$ and hence a collision with the predecessor. In the second case the test at the displaced power $P/b^t$ does the same. The predecessor is in row zero at every one of these scales. Consequently absence of collision forces output at most $P/b^5$ with the predicted phase on every maximal orbit. The phase assertion also holds on the last alternative of (2), since the offset is obtained at clock $P$ after the separate first step. Thus all the phases are still present in their predicted order.

At coefficient $M$ we need only the trajectories predicted on orbits $i-1$ and $i-2$ of (1). On $i-1$, rule 3 applies to the incoming offset just bounded, since $M\ge c_{i-1}+3$. On $i-2$, if $c_{i-2}\le M-3$ use rule 3 again. If $c_{i-2}=M$, the trajectory came from orbit $i-3$, a nonmaximal orbit. Its incoming offset is therefore a known formula, so rule 2 applies. In both cases these two trajectories have small outputs and the predicted phases.

Finally take two adjacent predicted phases at coefficient $M-1$, on orbits $i$ and $i-1$ respectively. Their incoming offsets are precisely of the two kinds just treated, as the orbit number advances by one. The first trajectory is now one coefficient **below** its first exact coefficient. By the last observation of Section 3 the row test at $t=0$ corrects its predicted phase backwards by one. The second trajectory is still at least two coefficients above its first one, so rule 1 gives a row-zero output of unchanged predicted phase. These corrected phases agree, a contradiction.

Thus $r_*<\ell$. The divisor assertion and the upper bound on all permanent counts follow from TileRanks. If coalescence already followed from RecordRuns, the same upper bound on permanent counts holds directly without a conclusion about $r_*$. $\square$

The [finite checks](verify_phase_route.py) include phase indices, small and displaced corrections, and the unchanged relative deficit across projections. These computations do not supply numerical cutoffs on the base or height.
