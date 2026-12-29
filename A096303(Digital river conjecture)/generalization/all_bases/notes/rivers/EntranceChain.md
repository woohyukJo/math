# A common entrance argument for nonzero cycles

**Status.** Hand proof candidate. A single condition on the cyclic order of the groups suffices for all 400 nonzero cycles in bases 11 through 127. The data consist of upper bounds, passage tests and speed bounds. Earlier notes supply those comparison facts. The same proof below takes the data to physical meetings, including the cases with alternating thresholds and with more than one coefficient still possible. The [arithmetic check](verify_entrance_chain.py) starts from the comparison data.

The key observation is that the last two physical blocks can absorb an extra clock repetition when the group reached by that repetition has one unit of spare coefficient. This gives the length of the entrance interval in the penultimate block. Earlier blocks need only send a path into one of the prescribed intervals.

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

Give each group a right width $w_i\ge1$ in units of $Q$. Mark any groups for which the following two facts hold at a coefficient $a_i\in[d_i,C]$.

1. The early condition holds on the group at $a_i$.
2. At $a_i$ a nonnegative portion entering from height $O_b(h)$ at any clock and present through $nQ$, $2\le n<b$, ends either at most at $w_i Q+O_b(h)$ or at least at
$$
                      (n-a_i+d_i)Q-3H/2 .                          \tag{1}
$$

In the ordinary application take $d_i=a_i=c_i$ and $w_i=1$. The second assertion then follows from the endpoint alternative of WeightedBridge, Section 3, since $g_i>c_i$. A hit before the deadline leaves only $H+o(h)$ possible deficit by the reverse waiting estimate. Another allowed choice has $d_i=C-1$, $a_i=C$ and $w_i=3$ when the first supported unit line is at $C$. Under the hypotheses of [UnitWeights](../comparison/UnitWeights.md) with $W_0=3$, its (8) has high outcome $nQ-h^4$, which suffices for (1). This is the input from [MissedCell](MissedCell.md).

Let $e_i$ be 1 when the individual early condition at $C-1$ is supplied and 0 otherwise. The following simple definition of the available left width uses just two successors of the incoming group. For $j\ge1$ put
$$
 \begin{split}
    L_{j,i}&=\min(b-1,b+C+j-B),\\
    L_{1,i}&\ \gets\ \min(L_{1,i},1+e_{i+1})
                            \qquad\text{if } e_{i+2}=0 .
 \end{split}                                                       \tag{2}
$$
All indices on groups are cyclic.

## 2. One criterion

Choose an integer $J\ge2$ with $J+C-d+2\le b$. Make the following two time exclusions on each group $i$. In the table exclude a hit of $P$ by clock $vQ+o(P)$ on any nonnegative portion from height at most $wQ+o(P)$ at any clock, at the indicated coefficient or below in the range used. Require a strict limiting gap.

| Coefficient | $v$ | $w$ |
|---|---:|---:|
| $C$ | $C+2-d_i$ | $1$ |
| $C+J-1$ | $C+J-1-d_{i+1}$ | $w_i$ |

The second row applies in particular with $J-1$ replaced by $j$ in both columns for $1\le j<J$. These tests use an upper bound on limiting increments at each lower coefficient. They require no ordering of exact trajectories at different coefficients.

**Entrance theorem.** Suppose for each index $i$ there is some $r\in\{0,\ldots,J-2\}$ such that, with $k=i+r$ and $j=J-r$,
$$
       \boxed{\qquad k\text{ is marked},\qquad
                    j+C-d_k\le L_{j-1,k} .\qquad}                   \tag{3}
$$
Then all permitted starts on the chosen cycle meet under $T_e$, with possibly different iteration counts.

For $j\ge3$ the inequality in (3) is automatic. Indeed $b+d-1\ge B$ and $j+C-d\le b-2$. Hence if every string of $N$ groups contains a mark, $J=N+2$ suffices whenever the two exclusions and the size bound hold. At $j=2$ equation (2) can save a block, in particular for alternating thresholds.

## 3. Physical motion

Use [PhaseBridge](PhaseBridge.md) for the finite table of early first passages at $C$. For completeness the first time exclusion gives that finite table as follows. On group $i$ use matched cells of length $Q$ in position and time. Before the first hit of the next pivot remove both matching prefixes. From a polynomial height in $h$ the next pivot cannot be reached by local time $(C+2-d_i)R$, by the exclusion at scale $Q$. On later excesses over the next pivot the time prefix on each remaining $R$-cell lowers the coefficient to at most $d_i-1$. Start from the crossing height $O_b(h)$ and apply [ExactFloor](../comparison/ExactFloor.md) on successive cells to keep the excess $O_b(h)$. This supplies the next inherited bound too. Project a hit in the last cell to the same lead and overshoot at order $h-1$. The nested finite sets are bounded, and [ThirdPassage](../comparison/ThirdPassage.md) excludes a lead of zero. This is the projection in WeightedBridge, Section 2, retaining the group throughout.

The construction gives arbitrarily large boundaries $Y$ with $J+1$ consecutive blocks of width $P^2$ just before them, with effective drifts $P-H-C-j$ for $j=J,\ldots,0$. The first fixed starting points enter with stable phases and at offsets at most $P+H+o(h)$. In a block write the local position as $(t+1)P-1-w$. The physical depth update on $0\le w<P$ is (1) of WeightedBridge at coefficient $C+j$. If the tentative result reaches $P$, subtract $P$ and retain the same clock. Call this event a hold. It advances the group by one, while a step without a hold, including the signed negative rule, preserves the normalized group. Crossing an entire block without a hold changes the phase index by $P$, preserving the group. The reset depth after a hold is $O_b(h)$. A negative depth has magnitude at most $H+o(h)$, by the complemented estimate of [AnyStride](../comparison/AnyStride.md).

We use the following three consequences of these rules.

* On a left entrance at offset at most $lQ+3H/2$, $1\le l\le L_{j,i}$, the first hold occurs by input clock $lR$. The pivot $P-lQ$ has effective coefficient $C+j+b-l\ge B$. Any initial deficit of at most $1+3H/2$ is repaired in the first two steps. Use [FiveSteps, Section 1](FiveSteps.md) or [SpeedB, part 1](../comparison/SpeedB.md), paying the possible extra step in the output clock.
* After a hold entering group $k$ at a clock later than $(C+j-d_k)Q+h^3$, every subsequent nonnegative portion up to a further hold or the endpoint has height $O_b(h)$. Remove $(C+j-d_k)Q$ from time. The coefficient is $d_k$ and the entry is late for ExactFloor, (2). If $d_k<c_k$ the ordinary linear bound already suffices. The next entrance is small on the left or has depth $O_b(h)$ on the right.
* With no hold after clock $S$ at which the unheld portion can be translated to an early coefficient on its group, a succession of aligned $Q$-cells gives a hit of the remaining simple target by its deadline and a deficit there of at most $H+o(h)$. Here $S$ is a multiple of $Q$. This uses the launch and wait of WeightedBridge, Section 4. We also use the delayed version with one or two units of spare coefficient, [CenteredCells, (11)](CenteredCells.md). The proof of that delay bound requires only the early condition at the lower coefficient on the relevant group and a boosted coefficient at least $B$.

## 4. The two entrance intervals

At block $j$ with $1\le j<J$ and incoming group $i$, accept an offset in
$$
 [0,L_{j,i}Q+3H/2]\qquad\text{or}\qquad
                   [P-w_i Q-O_b(h),P+H+o(h)] .                     \tag{4}
$$
The constants in the second interval can be taken to cover every preceding low outcome. In block zero accept the two usual widths $2H$ on the left and $O_b(h)$ on the right, as in [PhaseBridgeEntry](PhaseBridgeEntry.md). There is also one extra left entrance into block zero. At incoming group $i$ with $e_{i+1}=1$ accept offsets through $Q+3H/2$. Indeed a first hold by input clock $R$ puts the path in group $i+1$. Apply the final realignment of [CenteredCells, Section 6.1](CenteredCells.md) on that group. With no further hold, the one-unit delay gives depth at least $P-Q-H-o(h)$ at clock $P-Q$. Removing the two equal prefixes there and using the common early condition at $C$ forces another hold. This hold belongs to the finite table, since its entry after the reset or the last sign change was polynomial in $h$.

**Claim.** Every accepted entrance passes to an accepted entrance of the next block or reaches the finite table.

From the right in (4), the second time exclusion applies before a first hold. The post-hold group would be $i+1$, so any such hold is late in the sense of Section 3. The same argument applies to a second hold after a reset in any group. Thus any of these cases gives an accepted entrance to the next block.

For $j\ge2$ all other cases from (4) have no hold after $Q$, since from the left the first one occurs before $Q$. For $j\ge3$ remove $jQ$ from time and apply the common early condition. The next offset is at most $jQ+H+o(h)$ and $L_{j-1,k}\ge j$ for every $k$. For $j=2$ remove $Q$ in time and use the one-unit delay at $C+1$ on the shortened interval up to $P-Q$. The next offset is at most $Q+3H/2$, which (4) accepts.

For $j=1$ a right entrance with no hold uses the one-unit delay from $R$ at $C+1$ and gives a small offset. Consider a left entrance with just one hold. It puts the path in group $i+1$. If $L_{1,i}\le1+e_{i+1}$, use the delay from $(1+e_{i+1})R$ at coefficient $C+1$ with lower coefficient $C-e_{i+1}$. This gives a small offset again. Otherwise $e_{i+2}=1$ by (2). Remove $Q$ in time after the hold and use the common early condition. The offset is at most $Q+3H/2$ in group $i+1$, exactly the extra left entrance into block zero. The claim follows.

## 5. The obstruction is a string of consecutive groups

Suppose two earlier starts on the same label do not meet. In a sufficiently high placement at least one path misses the finite table. By the claim its entrance into every block $j<J$ is unacceptable.

For each block $j=J,\ldots,2$ this path must have a hold. Indeed in its absence use the same argument after $Q$ as in Section 4. There cannot be a second hold in a block $j<J$, by the second time exclusion on the first reset and the resulting late arrival. Therefore the groups just after the last holds in the stated blocks are consecutive, starting at some $i$.

Choose $r$ in (3), so the last hold in block $j$ puts the path in the marked group $k=i+r$. Write $q=j+C-a_k$. If that hold occurs by $qQ$, remove $qQ$ in time and use the early condition at $a_k$. This gives an offset at most $qQ+H+o(h)$ into block $j-1$. If it occurs later, the last nonnegative portion from the reset or a sign change enters from height $O_b(h)$. Remove the same prefix and apply (1) with $n=b-q\ge2$. A low outcome gives the right entrance for $k$. A high outcome gives an offset at most
$$
                    (q+a_k-d_k)Q+3H/2=(j+C-d_k)Q+3H/2 .
$$
An earlier arrival from a negative last input is small. In every case (3) gives an accepted entrance, a contradiction. PhaseBridge supplies the required unequal-time meeting. $\square$

## 6. Checking the two time exclusions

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
                       1-z^v<z^{u+w}-z^{u+b}.                       \tag{5}
$$
The checker tries the largest multiple of $10^{-4}$ below one satisfying the first inequality, by bisection. Monotonicity is needed only for $L_z z^{p_*}$. If (5) does not hold, the same increment estimate is applied on consecutive subintervals as in [NeighborFloors](NeighborFloors.md), taking the smallest of the resulting upper heights after each cell. The two maxima in the table of Section 2 suffice because both the allowed coefficient and the time to be excluded increase with $j$.

For the application, [the driver](verify_entrance_chain.py) reads the comparison data from the five lists in [SmallBases](SmallBases.md). It checks the group counts independently of the listed lengths, determines $J$ by (3), and checks the two time exclusions for each group. This replaces the separate physical entrance arguments for the small bases. The verification of the input bounds on the comparison itself still uses the linked certificates. It is important to retain the order in the second time test. Its coefficient bound concerns the incoming comparison, while the deadline is set by the group after the hold.


For the 400 labels the test uses 1,278 groups. In 370 labels a single mass interval suffices at every test. For 28 others the mesh order never exceeds three and the remaining two use order four. The value $J=2$ suffices on 16 labels. No individual choice of $J$, of a terminal block type or of the height of a physical placement is stored.
