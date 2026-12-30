# A common entrance argument for nonzero cycles

**Status.** Hand proof candidate. This is the dynamical part of the proof for a nonzero cycle at a fixed $b\ge11$. The application may give different estimates on different groups of phases. The argument taking those estimates to a meeting is the same.

The idea is to read the physical blocks backwards. A path missing the final list must have a last repetition of the clock in each of the earlier blocks. Starting at the block nearest the list, an upper bound on early progress rules out a second repetition. Consequently the groups before the last repetitions must occur in doubling order. The test on any one block needs to hold only for groups that can start the already required string.

For the rows through base 256 the [formal group calculation](../../lean/Classification/General/HoldGroups.lean) uses the time of the first entrance plus the number of signed holds so far. At a full crossing the ordinary clock contributes $P$, which is divisible by the group count. An early crossing would give a small offset. Consequently, for a bad entrance followed by a unique hold, the two pre-hold groups are consecutive.

The [conditional classification theorem](../../lean/Classification/General/EntranceCriterion.lean) now takes one input per checked row at the given base. [The comparison data](../../lean/Classification/General/GroupTiming.lean) require a linear peak bound at one coefficient per group and lower bounds on the coefficients of lines of slopes $1$ and $b$. A stronger speed bound in a later block is applied only if the actual label survived pruning. [The four physical implications](../../lean/Classification/General/PhysicalEntrance.lean) concern the existence of a hold after the lower cut, the last-hold filter, an earlier hold from the left and a fresh hold in the final block. The theorem allows either a fixed progression or a common height avoiding translated exceptions. These comparison and passage inputs are still hypotheses.

## 1. Comparison data

Fix $b\ge11$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ with fixed integer $e\ge0$. On a nonzero doubling cycle modulo $m$ take the negative stable lift modulo $D$. Its length is $\ell$. Let $G$ be the largest divisor of $\ell$ supported on primes dividing $b$. The groups are the index classes modulo $G$ in doubling order. A shift by a sufficiently large power of $b$ preserves the group, and a single doubling advances its index by one.

As in [WeightedBridge](WeightedBridge.md) use the exact rule
$$
       x(t+1)=F(x(t))+a-s(t),\qquad
       x(t)-t+a-1\equiv2^t p\pmod D .
$$
Here $p$ lies in the indicated group. Put $P=b^h$, $Q=P/b$, $R=P/b^2$ and $H=Dh$. The base and cycle are fixed as $h$ tends to infinity.

Let $c_i$ be the first coefficient at which exact peaks on group $i$ are not bounded linearly in the entry height, and $g_i$ the first coefficient admitting a limiting line of slope $b$. Supply integers $d_i,C,\gamma_i$ with
$$
        -b/4\le d=\min_i d_i,\quad
        d_i\le c_i\le C\le\lceil b/3\rceil,\quad
        C+3\le\gamma_i\le g_i,\qquad b+d-2\ge B,
        \quad B=\min(b-2,\lceil b/2\rceil+8).
$$
At $C$ require the common early condition of [WeightedBridge, Section 1](WeightedBridge.md). It allows an early negative output from clocks zero and one, and guarantees a hit by the deadline from all sufficiently large inputs at each of a fixed number of early clocks.

Choose $J\ge2$ with $J+C-d+2\le b$. A physical placement uses blocks $J,J-1,\ldots,0$ of width $P^2$ ending at the chosen boundary $Y$, with respective effective drifts $P-H-C-j$. The coefficient on an ordinary portion in block $j$ is $C+j$. Call a repetition of the clock a **hold**. It advances the normalized group index by one. An ordinary change of clock preserves it. At a change of block the phase shift by $P$ also preserves the group, except at a crossing from the last negative input, which gives a small offset directly. Details of the coordinates are in Section 3.

Let $e_i$ be 1 when the individual early condition at $C-1$ is supplied and 0 otherwise. The following simple definition of the available left width uses just two successors of the incoming group. For $j\ge1$ put
$$
 \begin{split}
    L_{j,i}&=\min(b-1,b+C+j-B),\\
    L_{1,i}&\ \gets\ \min(L_{1,i},1+e_{i+1})
                            \qquad\text{if } e_{i+2}=0 .
 \end{split}                                                       \tag{1}
$$
All indices on groups are cyclic.

Allow nonnegative right widths $w_{j,i}$ for $1\le j<J$. Accept the following offsets from the beginning of block $j$ in group $i$ as follows.
$$
 [0,L_{j,i}Q+3H/2]\qquad\text{or}\qquad
                   [P-w_{j,i}Q-O_b(h),P+H+o(h)] .                  \tag{2}
$$
Use constants large enough for the finitely many small-height bounds in the application. Width zero still accepts an $O_b(h)$ depth on the right.

## 2. The entrance theorem

An exclusion with data $(A,v,w)$ on group $i$ means that an ordinary nonnegative portion at coefficient $A$, from height at most $wQ+o(P)$ at any entry clock, cannot hit $P$ by clock $vQ+o(P)$. Require a strict gap in the scaling limit. Use this also at smaller coefficients where specified. The bounds below concern fixed integer coefficients.

**The list and the last entrance.** On every group $i$ require the two exclusions
$$
        (C,C+2-d_i,1),\qquad
              (C+1,C+1-d_{i+1},w_{1,i}).                           \tag{3}
$$
For the first use the same bounds on smaller portions when the matched prefixes are removed. This supplies the early list at $C$. Use simultaneous arbitrarily high placements merging that list as in [FiniteBridge](FiniteBridge.md). Section 5 explains when to restrict the heights.

**Groups still possible.** For each $2\le j\le J$ specify a subset $S_j$ of the cyclic group of indices. The following condition concerns the group $i$ **immediately before** the last hold. Set $\beta_2=1$ and $\beta_j=j$ for $j\ge3$. If $i\notin S_j$, require that a last hold at input clock
$$
                   \beta_jQ<t_*\le (j+C-d_{i+1})Q+h^3              \tag{4}
$$
gives an accepted entrance in block $j-1$. This includes a final negative input. It suffices that this implication hold on the chosen placements for both paths under consideration. The two ways of proving it in Sections 4 and 5 use only comparisons on the portion after the hold or on the two portions adjacent to it.

**Exclusions along a possible string.** For each $2\le j<J$ and each $i$ satisfying
$$
              i\in S_j,\quad i+1\in S_{j-1},\quad\ldots,\quad
                            i+j-2\in S_2 ,
$$
require on group $i$ the exclusion
$$
                        (C+j,j+C-d_{i+1},w_{j,i}).                  \tag{5}
$$
One can always test (5) on all groups. If the sets depend on unknown thresholds, it suffices to test all strings still possible under necessary conditions for their membership.

**Theorem.** Under these assumptions, if
$$
    \boxed{\quad \nexists i\quad i\in S_J,\ i+1\in S_{J-1},
                          \ldots,\ i+J-2\in S_2,\quad}              \tag{6}
$$
then every two starts on the given label meet at the given drift, possibly after different numbers of steps. For $J=2$ the condition is $S_2=\varnothing$.

## 3. Physical motion

A hold is defined by the signed clock. Two successive positions can lie in the same physical cell even when this clock advances. For example, take $b=3,P=9,H=4,A=0$ and local drift $5$. The move $9\mapsto15$ stays in the cell $[9,18)$, but the signed state changes from $(0,-1)$ to $(1,2)$. The [exact coordinate proof](../../lean/Classification/General/Chart.lean) and [the tracing lemma](../../lean/Classification/General/ChartTrace.lean) distinguish this return from a hold. The obstruction argument uses signed holds throughout.

[The first crossing bound](../../lean/Classification/General/BoundaryEntry.lean) is $u+j+2+C\le P+H$ for the entry offset $u$ when $j+2\le b$. The [reverse comparison](../../lean/Classification/General/ReverseChart.lean) gives depth at least $-H-h/k$ for every fixed positive integer $k$ once $h$ is sufficiently large, uniformly through the final output. At a crossing one clock early the entry offset in the next block is strictly less than $H+h/k$.

Use [FiniteBridge](FiniteBridge.md) for the finite table of early first passages at $C$. For completeness the first time exclusion gives that finite table as follows. On group $i$ use matched cells of length $Q$ in position and time. Before the first hit of the next pivot remove both matching prefixes. From a polynomial height in $h$ the next pivot cannot be reached by local time $(C+2-d_i)R$, by the first part of (3) at scale $Q$. On later excesses over the next pivot the time prefix on each remaining $R$-cell lowers the coefficient to at most $d_i-1$. Start from the crossing height $O_b(h)$ and apply the linear peak bound below $d_i$ on successive cells to keep the excess $O_b(h)$. This supplies the next inherited bound too. Project a hit in the last cell to the same lead and overshoot at order $h-1$. The nested finite sets are bounded, and [ThirdPassage](../comparison/ThirdPassage.md) excludes a lead of zero. The [formal projection](../../lean/Classification/General/MatchedCells.lean) keeps the group throughout and requires a linear peak bound only at $d_i-1$.

Take arbitrarily large admissible boundaries $Y$ with $J+1$ consecutive blocks of width $P^2$ just before them, with effective drifts $P-H-C-j$ for $j=J,\ldots,0$. The two fixed starting points enter with stable phases and at offsets at most $P+H+o(h)$. In a block write the local position as $(t+1)P-1-w$. The physical depth update on $0\le w<P$ is (1) of WeightedBridge at coefficient $C+j$. If the tentative result reaches $P$, subtract $P$ and retain the same clock. Call this event a hold. It advances the group by one, while a step without a hold, including the signed negative rule, preserves the normalized group. Crossing an entire block without a hold changes the phase index by $P$, preserving the group. The reset depth after a hold is $O_b(h)$. A negative depth has magnitude at most $H+o(h)$, by the complemented estimate of [AnyStride](../comparison/AnyStride.md).

We use the following three consequences of these rules.

* On a left entrance at offset at most $lQ+3H/2$, $1\le l\le L_{j,i}$, the first hold occurs by input clock $lR$. The pivot $P-lQ$ has effective coefficient $C+j+b-l\ge B$. Any initial deficit of at most $1+3H/2$ is repaired in the first two steps. Use [FiveSteps, Section 1](FiveSteps.md) or [SpeedB, part 1](../comparison/SpeedB.md), paying the possible extra step in the output clock.
* After a hold entering group $k$ at a clock later than $(C+j-d_k)Q+h^3$, every subsequent nonnegative portion up to a further hold or the endpoint has height $O_b(h)$. Remove $(C+j-d_k)Q$ from time. The coefficient is $d_k$ and the entry clock exceeds $h^3$. The [two-word estimate](DelayedWord.md) uses the same linear peak bound at $d_k-1$ and applies since the fresh height is $O_b(h)$. The next entrance is small on the left or has depth $O_b(h)$ on the right.
* With no hold after clock $S$ at which the unheld portion can be translated to an early coefficient on its group, a succession of aligned $Q$-cells gives a hit of the remaining simple target by its deadline and a deficit there of at most $H+o(h)$. Here $S$ is a multiple of $Q$. This uses the launch and wait of WeightedBridge, Section 4. We also use the delayed version with one or two units of spare coefficient, [CenteredCells, (11)](CenteredCells.md). The proof of that delay bound requires only the early condition at the lower coefficient on the relevant group and a boosted coefficient at least $B$.

**End of the chain.** In block zero accept the two usual widths $2H$ on the left and $O_b(h)$ on the right, as in [PhaseBridgeEntry](PhaseBridgeEntry.md). There is also one extra left entrance into block zero. At incoming group $i$ with $e_{i+1}=1$ accept offsets through $Q+3H/2$. Indeed a first hold by input clock $R$ puts the path in group $i+1$. Apply the final realignment of [CenteredCells, Section 6.1](CenteredCells.md) on that group. With no further hold, the one-unit delay gives depth at least $P-Q-H-o(h)$ at clock $P-Q$. Removing the two equal prefixes there and using the common early condition at $C$ forces another hold. This hold belongs to the finite table, since its entry after the reset or the last sign change was polynomial in $h$.

An accepted entrance in block one reaches the list. For a first hold from the right or any subsequent hold after a reset, the second part of (3) on the group just before the hold makes it late in the sense above. This gives an ordinary entrance to block zero.

For $j=1$ a right entrance with no hold uses the one-unit delay from $R$ at $C+1$ and gives a small offset. Consider a left entrance with just one hold. It puts the path in group $i+1$. If $L_{1,i}\le1+e_{i+1}$, use the delay from $(1+e_{i+1})R$ at coefficient $C+1$ with lower coefficient $C-e_{i+1}$. This gives a small offset again. Otherwise $e_{i+2}=1$ by (1). Remove $Q$ in time after the hold and use the common early condition. The offset is at most $Q+3H/2$ in group $i+1$, exactly the extra left entrance into block zero.

**Reading the blocks backwards.** Suppose two paths never meet. At one of the prescribed sufficiently high placements at least one path misses the list. Its entrance to block one is unacceptable.

Suppose the entrance to block $j-1$ is unacceptable. There must have been a hold in block $j$ after $\beta_j Q$. Indeed, for $j\ge3$, in its absence remove $jQ$ from time and apply the common early condition at $C$. The resulting offset is at most $jQ+H+o(h)$ and $L_{j-1,k}\ge j$ on every group $k$. For $j=2$ remove $Q$ from time and use the one-unit delay at $C+1$ up to $P-Q$. This gives an offset at most $Q+3H/2$. Both are accepted. Conversely a last hold later than the upper endpoint of (4) would give a small left or right arrival by the late estimate above. Thus the last hold is in (4), and its preceding group $i$ belongs to $S_j$.

If $j=J$, retain this index and stop. Otherwise all previously processed blocks $j-1,\ldots,2$ had precisely one hold each, as proved at the next step of this induction. Their preceding groups are $i+1,\ldots,i+j-2$ since the group after the last hold in block $j$ is $i+1$. A last negative input has already been excluded by the small offset it gives. Hence (5) is available at $i$.

That hold is unique. If a previous hold existed, the last nonnegative portion giving the final hold would have started from a reset or a sign change of size $O_b(h)$. This contradicts (5). Now the incoming group is $i$. A right entrance would contradict (5) as well, and a left entrance would force the unique hold before $Q$. Thus the entrance to block $j$ is unacceptable. This completes the induction from $j=2$, where there were no previously processed blocks. At $j=J$ the indices give precisely the string excluded by (6). This proves the theorem. $\square$

## 4. Using a known exit on the group after the hold

Give each group a right width $w_i\ge1$ in units of $Q$. Mark any groups for which the following two facts hold at a coefficient $a_i\in[d_i,C]$.

1. The early condition holds on the group at $a_i$.
2. At $a_i$ a nonnegative portion entering from height $O_b(h)$ at any clock and present through $nQ$, $2\le n<b$, ends either at most at $w_i Q+O_b(h)$ or at least at
$$
                      (n-a_i+d_i)Q-3H/2 .                          \tag{7}
$$

In the ordinary application take $d_i=a_i=c_i$ and $w_i=1$. The second assertion then follows from the endpoint alternative of WeightedBridge, Section 3, since $g_i>c_i$. A hit before the deadline leaves only $H+o(h)$ possible deficit by the reverse waiting estimate. Another allowed choice has $d_i=C-1$, $a_i=C$ and $w_i=3$ when the first supported unit line is at $C$. Under the hypotheses of [UnitWeights](../comparison/UnitWeights.md) with $W_0=3$, its (8) has high outcome $nQ-h^4$, which suffices for (7). This is the input from [SinglePhaseLoss](SinglePhaseLoss.md).

Use $w_{j,i}=w_i$. In this application take $i\notin S_j$ exactly when $k=i+1$ is marked and
$$
                       j+C-d_k\le L_{j-1,k}.                         \tag{8}
$$
Take a last hold putting the path in the marked group $k=i+1$. Write $q=j+C-a_k$. If that hold occurs by $qQ$, remove $qQ$ in time and use the early condition at $a_k$. This gives an offset at most $qQ+H+o(h)$ into block $j-1$. If it occurs later, the last nonnegative portion from the reset or a sign change enters from height $O_b(h)$. Remove the same prefix and apply (7) with $n=b-q\ge2$. A low outcome gives the right entrance for $k$. A high outcome gives an offset at most
$$
                    (q+a_k-d_k)Q+3H/2=(j+C-d_k)Q+3H/2 .
$$
An earlier arrival from a negative last input is small. Thus (8) gives the implication required in (4).

Condition (6) now asks that for every post-hold starting group $i$ there be some $0\le r\le J-2$ such that $i+r$ is marked and (8) holds for $j=J-r$ and $k=i+r$. At $j\ge3$ inequality (8) is automatic since $b+d-2\ge B$ and $J+C-d\le b-2$. Thus if every $N$ consecutive groups contain a mark, $J=N+2$ suffices given the size and time tests. At $j=2$ the spare coefficient in (1) can save one block. For the time tests in (3) and (5), in addition to the test at $C$, it suffices to exclude
$$
              (C+J-1,\ C+J-1-d_{i+1},\ w_i)
$$
on each group, including the same bound at smaller coefficients. Section 6 gives the implementation for [SmallBases](SmallBases.md).

## 5. Using a fast passage on the group before the hold

The other way to use (4) is to make a single choice of height suitable for both paths. We specify which parts of the comparison results at $b\ge128$ are used. This also describes the role of the conditional time tests (5).

Let $c_i\le a_i\le C$ be the first coefficient of a unit line on group $i$. A passing group is one on which the fast passage test of [LastReset](../comparison/LastReset.md) holds at $g_i$. Take $e_i=0$, $J=N+2$, with $S_2$ the whole circle and $S_j$ for $j\ge3$ the groups which do not pass. Now (6) is exactly the exclusion of $N$ consecutive failed fast tests. The indexing is by the pre-hold group. The arithmetic restriction on its preceding phase is therefore imposed one index earlier.

Use the following comparison facts under the numerical hypotheses of the applicable estimates below. They apply at the selected placements, before any assumption about the number of holds in the other blocks. Take a final hold in block $j\ge3$ with passing group $i$ just before it. Put $k=i+1$ and $q=j+C-a_k$.

1. If $jQ<t_*<qQ$, the arrival has offset at most $(j+C-d_k)Q+O_b(h^4)$. This is the release of [VariableHeights, Sections 2–6](VariableHeights.md). On the pre-hold group two observations bound the possible time within its $Q$-cell. At the next cut the possible starting heights on the post-hold group are contained in a bounded number of translates of $Dh$, determined before choosing $h$. In the interval of available heights a positive proportion merges the early list, and the exceptional set of heights for any one translate has relative size tending to zero. Removing their finite union gives a simultaneous choice. The estimate uses only the two portions at the last hold and allows an earlier hold.
2. If $t_*\ge qQ$, translate time by $qQ$. At coefficient $a_k$ use the terminal alternative from polynomial entries. It gives a right arrival of the certified width $w_k$, or a left offset at most $(j+C-d_k)Q+O_b(h^4)$. This is [UnitWeights, Section 4](../comparison/UnitWeights.md), with the corresponding delayed estimate when using a different width. A last negative input gives a small left offset.

In both items $L_{j-1,k}\ge j+C-d_k+1$, so the polynomial loss on the left is absorbed by a full cell. This proves the implication of (4). In the first item one may use a common lower floor $d$ in place of $d_k$ throughout, since the same slack holds at $d$.

Here are the sources of these facts and the widths. The numerical hypotheses on the coefficients, widths, and observation times in those results are retained in each application.

* [RadixBand](RadixBand.md) uses $w_k=a_k-c_k+2$ as a valid upper width, with width one also possible at equality. The checks in [SuffixEntrance](SuffixEntrance.md) sharpen this for $J\ge4$ in **block $J-1$ alone** to $w_{J-1,k}=a_k-c_k$. Its proof is the narrow arrival of [FullBand, Section 3](FullBand.md) on a passing pre-hold group. Only that implication in block $J$ uses the reduced width. Elsewhere use the broad widths. This explains why the final time test along a string can be easier than its predecessors.
* In [WiderGap](WiderGap.md) and [OrbitWidth](OrbitWidth.md) the early list and terminal alternatives use the supplied common or individual widths. The wider speed range changes the two pre-hold observations and the position of the inner placement. The conclusion of item 1 follows as in [WiderGap, Sections 2–3](WiderGap.md).
* [HarmonicEntrance](HarmonicEntrance.md), [OrbitWeights](OrbitWeights.md) and [AutomaticWeight](AutomaticWeight.md) obtain the same two facts with a width $W$ on the individual group. Their crossing estimate proves (3) and (5) even without a restriction on the possible string. In those applications use $d_k=c$ throughout and the time bound through $C+N+2$.

Thus both direct exits and the fast passage argument yield (4). In every application it is the same backward induction of Section 3 that turns the comparison data into a meeting.

## 6. Time exclusions for the direct exit test

For coefficient $a\le d_i+u$ set $p_*=\gamma_i-d_i$. At a weight $z\in(0,1)$ write $L_z=\sum_{j=0}^{D}z^j$. Use the cumulative digit mass $V_z$ with weights $z^j/L_z$, as in [BernoulliLines](../comparison/BernoulliLines.md). Whenever
$$
            L_z z^{\lfloor b^2/2\rfloor-\lceil b/3\rceil-p_*}<1 ,
$$
the multiplier for the increments of $V_z$ is at most
$$
                      z^{-u}\max(1,L_z z^{p_*}) .
$$
This uses the floor on the incoming group for nonpositive exponents and the speed bound on that same group at exponent one. Higher exponents use [FastLines](../comparison/FastLines.md). Start at $w/b$ in units of the target. If $L_z z^{p_*}\le1$, a sufficient strict test by time $v/b$ is
$$
                       1-z^v<z^{u+w}-z^{u+b}.                       \tag{9}
$$
The checker tries the largest multiple of $10^{-4}$ below one satisfying the first inequality, by bisection. Monotonicity is needed only for $L_z z^{p_*}$. If (9) does not hold, the same increment estimate is applied on consecutive subintervals as in [NeighborFloors](NeighborFloors.md), taking the smallest of the resulting upper heights after each cell. The two tests at $C$ and $C+J-1$ in Sections 2 and 4 suffice because both the allowed coefficient and the time to be excluded increase with $j$.

The [combined driver](verify_generated_cycles.py) derives the comparison data in [GeneratedCycles](GeneratedCycles.md), computes $J$ by (6) and (8), and uses [the chain test](verify_entrance_chain.py) for the two exclusions on each group. The order in the second test is essential. Its coefficient bound belongs to the incoming group and its deadline to the group after the hold.


On 400 labels the procedure tests 1,278 groups. All exclusions use a single mass interval on 393 labels. Five require meshes of order three and two require order four. The choice $J=2$ suffices on 18 labels. The standalone chain test can also reproduce the earlier distribution from the five lists in [SmallBases, Section 3](SmallBases.md).
