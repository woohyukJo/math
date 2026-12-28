# Power cuts one above the exact growth threshold

**Status.** Hand argument. Sections 1–3 are unconditional at the stated bases. Sections 4–6 assume a passage property on the full negative lift. The result is a restriction on excess meeting classes. The passage property alone has not been shown to imply the meeting criterion.

Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Let $\mathcal R$ be any nonzero doubling cycle modulo $m$, of length $\ell$. An input $x$ has this label at drift $e$ when $x+e\bmod m$ belongs to $\mathcal R$. Use the stable representatives of $-\mathcal R$ modulo $D$, that is, the lifts divisible by $2^\alpha$.

On this entire lift take the minimum $c$ of the exact finite growth thresholds of [ExactFloor](../comparison/ExactFloor.md) on the minimal rotation orbits. Below $c$ every exact nonnegative portion from height at most $H$ has peak $O_b(1+H)$, uniformly in its starting clock. At $c$ the same holds for sufficiently late starts, in the sense of (2) there. All constants below can depend on the fixed comparison data. Put
$$
 \begin{gathered}
   a=c+1,\quad P=b^h,\quad d=P-Dh-a,\quad T_i=P b^i,\\
   i_0=\lceil h^{1/4}\rceil,\qquad
   I=\lfloor\sqrt{h/D}/20\rfloor,\qquad
   J=d+D(2h+I+1).
 \end{gathered}
$$
Use all inputs in $[0,J)$ on the label at $d$ with stable shifted residue modulo $D$. Let $\mathcal A_h$ be their set of distinct first offsets at $PT_2$. Call the number of permanent meeting classes at a fixed external drift $e$ on the label $N_e(\mathcal R)$. Meetings allow unequal iteration counts.

At every sufficiently large height in a set of natural density one we prove the following.

* At **every** base above, once a hold or a sign change occurs in the observed range, all subsequent first offsets at the observed cuts lie close to the two ends of $[0,P]$. The number of holds need not be bounded in advance.
* For $b\ge11$ put $p=\max(1,\lceil b/3\rceil-c)$. If $N_e(\mathcal R)>\ell$ at any fixed drift, then
$$
                 |\mathcal A_h|\gg_b h^{1/(2p+2)}.                 \tag{1}
$$
* With the additional passage property of Section 4, put $\beta=1/4$ for $11\le b<256$ and $\beta=1/2$ for $b\ge256$. In (1) one may use the exponent $\beta$. Moreover a set of at least $\gg_b h^\beta$ distinct offsets is necessary from inputs in the interval
$$
    b^r\le x<P b^{-r},\qquad
    r=\left\lfloor\frac{h^\beta}{1+\log\log h}\right\rfloor.         \tag{2}
$$
Even one representative input for each of these distinct offsets must occupy at least $h^{\beta-o(1)}$ different intervals $[b^j,b^{j+1})$.

The distinction from [PowerActivation](PowerActivation.md) is the larger coefficient, where fresh entries after a large clock no longer have a global linear bound. We use a local clock separately on each digit interval. The last conclusion keeps track of the inputs at the actual test, without assuming that a preceding choice of drift leaves those inputs unchanged.

## 1. A uniform reset estimate

For a nonnegative portion of the ordinary comparison at coefficient $c$ write
$$
          z(t+1)=F(z(t))+c-s(t),\quad z(t)-t+c-1\bmod D
                  \text{ on the negative lift}.
$$
Stop at the first negative output. Outside $H^{1/2+o(1)}$ heights in $[H,2H)$, every start with clock and height at most $h^4$ either hits $P$ or gives a negative output by
$$
                    S_h=b^{h+\lceil C E(\log(h+2))\rceil},
       \qquad E(u)=\sqrt{(1+u)\log\log(10+u)} .                     \tag{3}
$$
Indeed on an orbit with threshold greater than $c$ the linear bound gives peak $O_b(h^4)$. The last $h^6$ inputs before $S_h$ have digit cost $\gg_b h$ and force a negative output if one has not occurred already.

On a minimizing orbit use the lifetime argument of [LifetimeWindows](../comparison/LifetimeWindows.md) with the exact estimates. If a portion stays in $[0,P)$ through $S_h$, (5) of ExactFloor at the spatial power $bP$ bounds every later height by $bP+O_b(h)$. With ceiling $b^2P$ the no-restart estimate of [SquareRootReturn, Section 4](../comparison/SquareRootReturn.md) with the lengths of [AdaptivePrefixes, Section 4](../comparison/AdaptivePrefixes.md) forces the first negative clock $t_-$ to satisfy
$$
                h<\log_b t_-\le h+O_b(E(h)).
$$
Among these failures the number of possible lifetimes across the dyadic interval is at most $(\log\log H)^{1/2+o(1)}$. Use the common clock $b^{5l}$ with $l=\lceil\log_b((2H)^4+1)\rceil$ and the exact survivor count $Z(l)$ in [JumpLifetime, Section 2](../comparison/JumpLifetime.md). Each state there determines one lifetime since $c$ is fixed. Each lifetime accounts for $O_b(E(H))$ heights. This proves (3) after taking the finite union of orbits. Only the distinction between the minimum and a larger threshold is used.

Use the physical chart of [SparseRows](SparseRows.md). The position at row $t$ is $(t+1)P-1-v$. For $0\le v<P$ form $z=F(v)+a-s(t)$. If $z\ge P$, replace $v$ by $z-P$ at the same clock (a hold). Otherwise advance to $t+1$ with $v'=z$. At $v<0$ use $y=-1-v$ and $y'=F(y)+s(t+1)-Dh-a$ with the clock advanced. Measurements at row boundaries use the first arrival before any hold there. Initially one may take $t=0$ for $0\le x<J$, since $J=P+O_b(h)$ and the negative side then starts at $O_b(h)$. The shifted residue $v-t+a-1$ is the negative of the physical one and doubles also on a hold.

Up to row $bT_I$ fresh portions start at $O_b(h)$. Negative magnitudes are below $P^{0.8}$ and after reaching any positive multiple $Y$ of $P/b^l$, $1\le l\le I$, there is no retreat below $Y-P^{0.8}$ before another hold. These are precisely the bounds (3)–(4) of SparseRows on shorter ranges, also valid from the small initial negative entries by the same argument.

Divide each $[T_i,bT_i)$, $i_0\le i\le I$, into $[qT_i,(q+1)T_i)$ for $1\le q\le D$. If the arrival depth at the left endpoint is at most $h^3$, or a hold or sign change occurs in this interval, then
$$
                          v((q+1)T_i)\le O_b(h).                    \tag{4}
$$
Here an event is assigned by its input clock. Take the last nonnegative portion ending at the right endpoint, if any. A hold on the left endpoint is included. In the local clock $u=t-qT_i$ the coefficient is $a-q\le c$, with the correct shifted phase. At $q=1$ an entry by local clock $h^3$ of height at most $h^3$ contradicts (3), since $S_h<T_i$ and neither outcome fits the last portion. A later fresh entry has height $O_b(h)$ and stays of this size by the delayed estimate at $c$. For $q>1$ the linear bound always applies. In this last case a depth between $O_b(h)$ and $h^3$ inherited at the left endpoint gives only an $O_b(h^3)$ peak, but the last $h^5$ inputs force its loss of sign by the same digit estimate as above. Any fresh portion afterwards is again small. This proves (4), including a new sign on arrival at the right endpoint.

The bound propagates through all later intervals, even across the junction of two powers. At a cut $qPT_i$ a first crossing on the preceding row has offset below $P^{0.8}$, and otherwise the first offset is $P-1-v(qT_i)$. Thus after the interval containing the first event all such offsets are within $2P^{0.8}$ of $0$ or $P$.

## 2. The number of exceptional indices

Assume $b\ge11$. Choose any full trajectory through each offset in $\mathcal A_h$. Its subsequent physical first offsets are independent of the representative. Put $M=P/b^l$, $1\le l\le I$. For each trajectory at all but $O_b((1+l)^p)$ indices $i_0\le i\le I$, the first offsets $x_q$ at $qPT_i$ obey
$$
          |x_q-(P-Y)|\le8M,\quad
          Y=jM,\quad 0\le j\le b^l,\quad s(j)\le p                  \tag{5}
$$
for all $1\le q\le D$, allowing the two endpoints to be interchanged. The center can be taken common up to that convention.

Discard the one index containing the first hold or sign change from $T_{i_0}$ on, if there is such an index. Later indices satisfy (5) by (4). Before it we have a single uninterrupted portion. Use Section 2 of PowerActivation with the following coefficient calculation. If $v(T_i)$ is farther than $2M$ from all displayed depth centers, truncate its leading digits at sum $p$, decreasing the last digit if necessary. The prefix is $j'B$, with $d'$ the last positive digit of $j'$, $B\ge M$. Up to the hit of $Z=(j'+b-d')B$ the excess over the prefix has coefficient
$$
                 a+p-1=c+p\ge\lceil b/3\rceil .
$$
The time prefix is $T_i$. Spatial digits add up to this whole parent boundary since the units digit in $j'$ has not carried. [ThirdPassage](../comparison/ThirdPassage.md) forces the hit by local clock $(b-d')B\le P$. Since $s(Z)\le p$, the trajectory has moved from below $Z-2M$ to a level it cannot leave downwards by $M$ before a hold. Each such index uses a distinct center.

On close samples the running maximum of $\lfloor v/M\rfloor$ differs from the current value by at most one. There are at most seven possible values of this maximum per nearby center. Charge every strict increase during a close interval to its starting maximum. The other close intervals stay near the same center throughout. Counting the centers by $1+\binom{l+p}{p}$ gives (5), including the conversion from depth to first offset as in PowerActivation. An uninterrupted negative portion is already covered by the endpoint convention.

## 3. Using a selected index

For a fixed $e$, any chosen $q,i$ and the drifts $d'>e$ below with $d'=d+q-Dt$, $t\ge1$, use the physical placement of [PowerActivation, Section 3](PowerActivation.md). With $B=PT_i$ and $V$ the repunit of length $d'-e$, the block starting at $(Vb^t-q)B$ has local rule $T_d$ throughout width $qB$. The next width $b^tB$ has local rule $T_{d'}$. Every fixed finite list of external starts enters the first block with offsets below $d+D(2h+i)<J$. The preceding width $B$ has drift $d-1$ and cannot be skipped. The shifted residues have stabilized by then.

Average (5) over $i$ and then use the row size $P'=P/b^{s_0}$ with $l/3\le s_0\le2l/3$. Take $d'=P'-D(h-s_0)-A$ with $A$ from [ShortBand](../comparison/ShortBand.md). The required $q$ is independent of $s_0$ since all these drifts have the same residue modulo $D$. For a good trajectory, at most $O_b(1)$ scales put a nonzero digit of $Y$ in a fixed number of places just after the truncation at $s_0$. All other choices give an offset within the row tolerance of an integer multiple of $P'$ for large $l$. The row indices are at most $b^{s_0}\le\epsilon_b P'$ and the test fits since $t\gg_b P$. Exactly as in Section 4 of PowerActivation the number of classes represented by the list is at most
$$
          \ell+O_b\left(|\mathcal A_h|
               \left((1+l)^p/\sqrt h+1/l\right)\right).             \tag{6}
$$
The origin of the physical placement may change with the choice. Its entrance always belongs to the tested domain. A fixed list of $\ell+1$ disjoint starts and $l$ of order $h^{1/(2p+2)}$ prove (1).

## 4. One more assumption about ordinary passages

For this and the remaining sections assume only the following extra property at the chosen coefficient $a=c+1$ on the full negative lift. For every sufficiently large $n$, at clock zero every compatible height in $[n^2,b^n)$ reaches $b^n$ by clock $b^{n+1}$ under the ordinary exact comparison at $a$, without an earlier negative output. No other starting clock is required.

One may then set $p=1$ in (5)–(6). At a non-close sample let $B$ be its leading power, so $B+2M<v(T_i)<bB-2M$. Remove $B$ in position and $T_i$ in time. The excess has coefficient $a$ until reaching $(b-1)B$. The initial excess is larger than $(1+\log_b B)^2$ and the passage property with target $bB$ forces this smaller hit by clock $b^2B<T_i$. Exact addition is used only up to the smaller hit. This gives the same single-center charge and the asserted exponent $1/4$.

For $b\ge256$ take $J_0=\lfloor b/100\rfloor\ge2$ and the drift $d'=P-Dh-A$ of [BandRows, (4)](BandRows.md) for this $J_0$. Here $A>c+1$ by [ThirdPassage](../comparison/ThirdPassage.md). Choose $q$ so $d'=d+q-Dt$. Take $l$ fixed so $8M$ is less than both $P/b$ and the right tolerance $\epsilon_b P$. Every center of weight at most one is either $P$ or at most $P/b$. Hence (5) puts every good offset in the intervals of BandRows at row zero or one. The fixed number of cells fits in the new block, since its width is at least $B$ and the movement is $O_b(P^2)$. There are at most $\ell$ common points by the corrected residue test. Averaging only over $i$ gives (6) with the parenthesis replaced by $1/\sqrt h$ and proves the exponent $1/2$.

## 5. Counting entrances of a prescribed size

We use the first large excursion argument of [FirstExcursionCount, Section 2](FirstExcursionCount.md). Write
$$
           M_0=b^{\lceil32\log_b(h+2)\rceil},\qquad
           L_1=(1+\log\log h)^{1/2+o(1)} .
$$
In the chart of Section 1 take a **first hold** at clock $t_0\le U$ with $U$ a power between $M_0$ and $bP$. Its new depth is $O_b(h)$. From that state record the first attainment of depth $h^8$ or more by $U$, if any. The bounds in this section count distinct continuations through $PT_2$, including all later holds.

Before the first attainment, every boundary $jM_0$ reached after the hold has depth at most $O_b(h)$ or is negative. This follows by the final $2h^8$ input costs as in FirstExcursionCount. On negative portions through $2bP$, complementation of the clock at $b^2P$ gives the fixed reverse coefficient $2D-a$, so the negative magnitude is $O_b(h)$ too. If there is no attainment by $U$, there are at most $(1+\log h)^{O_b(1)}$ continuations. Indeed from a negative depth at $U$ return to the nonnegative side in bounded time using $s(U+j)=1+s(j)$ for bounded $j$. Then [SpatialCompression](../comparison/SpatialCompression.md) at scale $M_0$ on the clock from $U$ applies to every such input, also those already nonnegative. Its records occur before $PT_2$.

Otherwise let $jM_0$ be the start of the interval containing the input of the first attainment. On the final nonnegative portion in the interval, after removal of $jM_0$, the coefficient is $c+1-s(j)$. The entry height is $O_b(h)$, including a fresh entry. Thus $s(j)>1$ is impossible. For $s(j)=1$, at most $O_b(L_1)$ records are needed at this $j$, by the delayed estimate at $c$ and the exact count at pivot $b^{\lceil4\log_b(h+2)\rceil}$ in [JumpLifetime, (5)](../comparison/JumpLifetime.md). The other orbits with higher thresholds cannot contribute. The single $j=0$ costs $(1+\log h)^{O_b(1)}$ records by FirstExcursionCount, using its next interval for SpatialCompression. These points are visits before $PT_2$, since $b^2P>2bP+O(1)$. In particular, if $t_0\ge V$ throughout the group, the number of distinct offsets from the group is at most
$$
 (1+\log h)^{O_b(1)}
      +O_b\left(L_1\left[1+\log_b
                \frac{U}{\max(M_0,V)}\right]\right).                \tag{7}
$$
In fact the nonzero prefixes have $jM_0$ a power of $b$ with $jM_0\ge M_0$ and $(j+1)M_0>t_0$. Hence $jM_0>V/2$.

Two elementary bounds on $t_0$ are useful. If $x<P$ and $P-1-x\ge h^2$, the passage assumption gives the first hold by $bP$. Also
$$
             t_0\ge\frac{x+1}{Dh+|a|+1}-1                         \tag{8}
$$
because the initial gap to $P$ is $x+1$. If $0\le x<B$ where $B=b^j$, $1\le j<h$, and $a+D(h-j)\ge\lceil b/3\rceil$, then the first hold already occurs by $B$. Indeed $v(0)=P-B+(B-1-x)$. The excess over $P-B$ has coefficient $a+D(h-j)$ until the target $B$. ThirdPassage gives this assertion unconditionally, since the excess cannot turn negative before the target.

## 6. The exceptional inputs cannot lie at either end

For $x<b^r$ in (2) use (7) with $U=b^r,V=0$. For $P b^{-r}\le x\le P-1-h^2$ use $U=bP$ and the lower bound (8). Together these groups give at most
$$
 (1+\log h)^{O_b(1)}
               +O_b((r+\log h)L_1)=o_b(h^\beta)                   \tag{9}
$$
distinct offsets. The remaining inputs $P-1-h^2<x<J$ start with depth of magnitude at most $h^2+O_b(h)$ and have only $(1+\log h)^{O_b(1)}$ records by SpatialCompression at scale $M_0$. A negative initial depth here is only $O_b(h)$ in magnitude and returns in bounded time as in Section 5.

Consequently the lower bound in Section 4 still holds for the interval (2) alone. For $r\le j<h-r$ the inputs in $[b^j,b^{j+1})$ have $t_0\le b^{j+1}$ by the spatial prefix $P-b^{j+1}$ and $t_0\ge b^j/(Dh+|a|+1)-1$ by (8). Thus (7) costs only $(1+\log h)^{O_b(1)}$ distinct offsets per interval. This proves the last assertion. $\square$

The estimates are simultaneous over any fixed finite family of labels at a base, with a common set of heights by finite intersection. They do not give the passage property, an upper bound contradicting (2), or a way of identifying two different corrected phases. The [checks](verify_power_after_hold.py) test the reset rule, the two spatial prefixes, and the counting of possible powers, including partial first intervals. They do not enumerate the phase cycles.
