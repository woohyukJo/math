# A fixed-base criterion from the unit exits and one digit weight

**Status.** Conditional hand proof. The argument applies in any fixed base $b\ge11$ satisfying the hypotheses below. It removes the asymptotic estimates on the base from the four-block reduction in [RaisedCoefficient](RaisedCoefficient.md). The early exits at the exact thresholds are hypotheses.

Write $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ at fixed $e\ge0$. Fix a nonzero physical label $\mathcal R$ under doubling of $x+e\bmod m$. Partition the stable lift of $-\mathcal R$ modulo $D$ into minimal orbits $\mathcal P_i$ under multiplication by $2^{b^n}$ at sufficiently large $n$.

For each orbit let $c_i$ be its threshold $a_{\rm f}$ in [ExactFloor](../comparison/ExactFloor.md), the first coefficient at which a linear bound on exact peaks from arbitrary entry clocks fails. Let $g_i$ be its first coefficient for the line of slope $b$ in [FastLines](../comparison/FastLines.md). Put
$$
                   c=\min_i c_i,\qquad g=\min_i g_i.
$$

## 1. Hypotheses and conclusion

At coefficient $a$ on an orbit or on the full lift, the **early exit condition** concerns the exact rule
$$
            x(t+1)=F(x(t))+a-s(t),\qquad
               x(t)-t+a-1\equiv2^t p\bmod D                        \tag{1}
$$
with allowed $p$. Take nonnegative entry heights below the target $P=b^h$. For every sufficiently large $h$ require the following with fixed $I\ge2$ and $M$.

* From clock zero or one, hit $P$ by clock $P$ without a previous negative output, or give a first negative output by clock $I-1$.
* From any clock zero through $I$ and height at least $M$, hit $P$ by clock $P$ without a previous negative output.

Assume this condition at each $c_i$ on $\mathcal P_i$, and at a common integer $C\ge\max_i c_i$ on the full lift. Take
$$
        \Delta=C-c,\quad A_1=\lceil b/2\rceil+8,\qquad
        c+D\ge A_1,\qquad C\le\lceil b/3\rceil,\qquad
        \Delta+3\le b-2 .                                           \tag{2}
$$
The common exit at $C$ is automatic for $C=\lceil b/3\rceil$ by [ThirdPassage](../comparison/ThirdPassage.md). One may use a smaller $C$ when the condition is known there. With coincident thresholds and $C=c$ the common test just repeats the individual tests.

Use **one** real number $0<r<1$, $L=1+r+\cdots+r^D$, satisfying
$$
        \boxed{\qquad L r^{g-c}\le1,\qquad
                         r^{-\Delta-2}+r^b<1+r .\qquad}             \tag{3}
$$
The first test may use any proven lower bound for $g$.

**Theorem.** Under these hypotheses all starts of label $\mathcal R$ meet under $T_e$, for every fixed $e\ge0$, allowing unequal iteration counts. In particular if $\Delta=0$ then $g-c\ge6$ suffices for (3), using $r=7/9$. Both inequalities in this example follow using $L<9/2$ and $b\ge11$. For example the lower bound $g\ge2$ alone suffices at $c\le-4$ when $\Delta=0$. In the displayed base range the bound $c+D\ge A_1$ follows from [UpperDigit](../comparison/UpperDigit.md) whenever $b-\lceil3b/8\rceil\ge A_1$.

This is a per-label criterion. The common coefficient and the individual coefficients can differ. No exact exit at any intermediate coefficient is used.

## 2. What the one weight controls

Every limiting line coefficient on the full lift is at least $c$ by the linear peak bound below $c$. To see this on the lift take a subsequence with a fixed minimal orbit. For slope $b$ the coefficient is at least $g$. For slope $b^v$ with $v\ge2$ it exceeds $b^v/2$ by FastLines. With $\lambda=-\log r$, the first part of (3) gives
$$
                          p=\log L/\lambda\le g-c .
$$
In particular $c+vp\le b^v/2$ for $v\ge2$. Indeed $c\ge1-\lceil D/2\rceil-3$ and $g\le A_1$ by FastLines, so $c+vp\le v A_1+(v-1)(\lceil D/2\rceil+2)$. This is below $b^v/2$ at $v=2$, $b\ge11$, and remains so by increments. Thus [BernoulliLines, (4)](../comparison/BernoulliLines.md) gives on every record limit at coefficient $a$
$$
        V_\lambda(f(t_2))-V_\lambda(f(t_1))
                \le r^{c-a}\big(V_\lambda(t_2)-V_\lambda(t_1)\big).  \tag{4}
$$

For $P=b^h$ let $Q=P/b$, $R=Q/b$, $H=Dh$. Two consequences are needed.

**An early exclusion.** From a nonnegative entry of height at most $Q+o(P)$ at any clock, at $a=C+1$ or $C+2$, no nonnegative portion attains $P$ by clock
$$
                              (\Delta+2)Q+h^4 .                     \tag{5}
$$
Otherwise scale by $P$. The constant extension before entry and (4) give
$$
           1\le V_\lambda(1/b)
                + r^{-\Delta-2}V_\lambda((\Delta+2)/b) .
$$
Multiplication by $1-r^b$ contradicts the strict part of (3). The same exclusion holds at $C$, on any spatial power in place of $P$. No period averaging enters this estimate.

**A finite early table.** All first hits at $C$ by clock $P$, from any polynomial height in $h$ at any clock, have uniformly bounded lead and overshoot. Indeed use cells of length $Q$ and pivots $iQ$ at $iQ$. On any nonnegative portion above the pivot before the next one, the two prefixes remove exactly, preserving (1). By (5) on this smaller power the next pivot cannot be reached by local clock $(\Delta+2)R$. Above that next pivot on each later $R$-cell the exact coefficient on the excess is at most

[The projection proof](../../lean/Classification/General/Projection.lean) shows that subtracting the two matched prefixes preserves the lead and overshoot exactly. If the last-cell entry estimate holds and the hit occurs strictly beyond the last cell's left endpoint at every order above $N$, it suffices to bound the pair at order $N$. The [physical capture argument](../../lean/Classification/General/ProjectionTrace.lean) uses a fresh signed hold, and [the inverse calculation](../comparison/ThirdPassage.md#4-the-lead) supplies positivity of the lead. [The matched-cell argument](../../lean/Classification/General/MatchedCells.lean) derives both estimates from an early exclusion and a linear peak bound at just one lower coefficient per group. [The timing reduction](../../lean/Classification/General/EarlyTiming.lean) for the checked rows derives that early exclusion from bounds on the mass increments of actual first-hit samples. The fixed-coefficient peaks, line bounds and the fresh signed hold are still required.
$$
                          C+1-(\Delta+2)=c-1 .
$$
For this statement use only inputs with excess below $Q$, where the position prefix adds exactly. The crossing heights are $O_b(h)$, so the linear bound on exact peaks through $c-1$ gives excess $O_b(h)$ throughout, by induction over the bounded number of subcells. This excludes a first excess $Q$ and also proves the inherited entry bound for the next $Q$-cell. Thus the same hit pair at $P$ projects to a hit at $Q$ from the last nonnegative excess in the final cell, as in [PhaseBridgeSeveral, Section 2](PhaseBridgeSeveral.md). Taking the original polynomial allowance large enough to cover $O_b(h)$ at order $h-1$ gives nested finite sets. The lead is positive by ThirdPassage, since $C\le\lceil b/3\rceil$ and the label is nonzero.

## 3. An endpoint alternative at the individual thresholds

At $c_i$ the early condition on the orbit gives growth from a fixed finite entry to each power by its own clock. In particular the first exact macroscopic coefficient is $c_i$ by the preceding-coefficient linear bound. Its fastest line has speed one. Indeed the speed is at least one by the passages and [CriticalSpeed, Section 4](../comparison/CriticalSpeed.md), and $c_i\le C<g\le g_i$ excludes slope $b$ by (3). To check the strict inequality, $r^{-\Delta-2}<1+r-r^b<L$ implies $g-c>\Delta+2$. Larger slopes are excluded by Section 2.

Consequently on the exact rule at $c_i$ from polynomial entry height $O_b(h)$ at any clock through $dQ$, $2\le d\le b$, a portion nonnegative through that endpoint has
$$
                  x(dQ)\le Q+O_b(h)
                 \quad\text{or}\quad
            \text{a hit by }dQ\text{ or a bounded miss at }dQ      \tag{6}
$$
where the hit and miss refer to target $dQ$ in the second alternative. For precision, use [ExactAttainment](../comparison/ExactAttainment.md) at the first cut $(Q,Q)$. A record there continues to the simple multiple as in Section 4 of that note. Without a record, the gap exceeds $(h-1)^5$ or the original entry is later. A nonnegative excess over $Q$ until the next proposed attainment of $2Q$ now has coefficient $c_i$ on subtracting $Q$ also in time. The gap delays every crossing by $\gg_b h^4$ steps on this local clock, with crossing height $O_b(h)$. The delayed linear estimate of ExactFloor applies, precluding $2Q$ and proving (6). All rotations here use high power multiples preserving the given orbit.

## 4. The delayed comparison with one possible extra step

We detail a fixed-base change to [PhaseBridgeDelay, Sections 3–4](PhaseBridgeDelay.md). The use is at coefficient $C+1$ on a signed interval ending at $E=P$ or $P-Q$, from clock $R$ with any permitted signed depth and no later hold. For nonnegative inputs below $P$ use (1). For a negative input $w$ use
$$
                    w'=w+H+C+1-s(i+1)-s(-1-w).                   \tag{7}
$$
An earlier small arrival on the last negative input of the physical block is allowed. All negative magnitudes are at most $H+o(h)$, by complementing the physical clock and [AnyStride, (2)](../comparison/AnyStride.md). The resulting conclusion, in absence of such an early arrival, is
$$
                       w_E\ge
       \begin{cases}
              P-O_b(1),& E=P,\\
              P-Q-H-o(h),&E=P-Q .
       \end{cases}                                                  \tag{8}
$$

Use a current shift $U$, initially $R$. For $t=i-U$ the coefficient on nonnegative inputs is $C+D\nu_b(\lfloor t/U\rfloor+1)$ by digit addition. At a multiple $B$ of $U$ in shifted time, launch from $w\ge B$ or from deficit at most $5D\nu_b(B)/4$ below it, using that allowance only for $B>0$. In a cell without boost the early condition at $C$ gives a hit of the next aligned level. Indeed a deficit in the allowance recovers by clock one or gives a large entry at clock two, by the decrease $D\nu_b(B)-O_b(\log(2+\nu_b(B)))$ on each of these steps. A short loss gives bounded deficit and then a large entry by clock $I$. At $B=0$ use (7) and the allowed initial negative magnitude instead. With a positive boost the coefficient is at least $C+D\ge A_1$, so [SpeedB, part 1](../comparison/SpeedB.md) gives a hit by $U/b+1<U$ from local clocks zero, one or two. All extra gains from larger boosts are allowed there.

During a wait below a reached level $Y$ of order $l=\nu_b(Y)$, where $Y$ is a multiple of $U$, use the reverse upper rule at coefficient $-C$ with decreasing clock $Y-1-t$. A fresh deficit is at most $Dl+O_b(1)$ and hence never exceeds $Dl+o_b(l)$ before that deadline. If the clock and a state above it have a higher differing place, watch the next multiple at that higher place as in PhaseBridgeDelay, Section 3. Its time is at least the original watched time and the same estimate holds at its own order. Consequently at every requested aligned shifted time $E'$ the state is at least some multiple $Y\ge E'$ of $U$ below $P$, up to deficit at most $5D\nu_b(Y)/4$. The estimate uses a sufficiently large fixed lower cutoff for $U$.

To change $U$ to $U/b$, at the successive physical times
$$
                         I'=b(R+R/b+\cdots+U)
$$
the shifted time $B=I'-U$ has order $\nu_b(U)$ and the boost is exactly $D$. At this time the state is at least $B$ or within the preceding allowance. For a watched level strictly above $I'$ use $Y-I'\ge(1-1/D)b^{\nu_b(Y)}$ by the low zero and one digits of $I'$. At $I'$ itself its allowance is less than $U$. Therefore SpeedB gives a state at least $I'$ by physical time $I'+U/b+1$. If reached by $I'+U/b$, one may start the next shift by the waiting argument at $I'$ as usual. **If the first reach occurs one step later**, the new shifted clock is $I'+1$ and the state is at least $I'$. Launch directly from local clock one in its aligned cell. This is one of the clocks in the early condition, and also in SpeedB if the next cell has a boost. No deficit recovery is needed at this input. The next change occurs strictly later. This removes the need for a sharpened fast deadline.

All changes fit well before $P-Q$, since $I'\le P/(b-1)$. Finish with fixed large shift $S$ at shifted time $E-S$. If $E=P$ the only possible watched level is $P-S$. If $E=P-Q$ the level $E-S$ has fixed order, the level $E$ gives deficit at most $H+o(h)$, and a higher level is above $E$ even after its deficit since $Y-E\ge b^{\nu_b(Y)}$. This proves (8). These uses of the two signed clocks agree through the last required input also for a portion obtained by subtracting $Q$ from the original clock, as in [PhaseBridgeBlocks, Section 2](PhaseBridgeBlocks.md).

## 5. Four consecutive physical blocks

Take the placement of [FiniteBridge](FiniteBridge.md) for the finite early table at $C$ from Section 2. With the same notation the four blocks before $Y$ have width $P^2$, ordered $3,2,1,0$, with respective drifts $P-H-C-j$ in block $j$. Fixed earlier starts enter at stable phases and offsets at most $P+H+O_b(1)$ by the prefix and jump bounds of PhaseBridgeBlocks. These upper bounds also hold at intermediate entrances. Write the local position as $(t+1)P-1-w$. The signed rule is (1) and (7) with the actual coefficient $C+j$ in place of $C+1$. On tentative depth at least $P$ hold the clock and subtract $P$. The reset and sign changes have size $O_b(h)$, and any negative magnitude is at most $H+o(h)$ by AnyStride. If the input at $P-1$ is negative one already enters the next block at offset at most $H+o(h)$. Otherwise the offset is $P-1-w_P$. Each unheld comparison uses one fixed minimal orbit until a hold, which can change that orbit.

In block two, at clock $(\Delta+2)Q$ the coefficient after time translation is $c$, and a reset could be early on the local clock. Accordingly, in blocks one and two call a hold late at or after
$$
                              (\Delta+2)Q+h^3 .                     \tag{9}
$$
A late hold gives an arrival at offset at most $H+o(h)$ or in $[P-O_b(h),P+H+o(h)]$ in the next block. Indeed the delayed linear bound at $c$ applies to fresh depths $O_b(h)$, and in all later cells the coefficient is strictly smaller. In block one it is already smaller on the first cell. Formula (5) precludes a second hold by (9) after any first hold in either block.

**Block three.** Look at the last hold, or use the initial entrance if there is none. Let $i$ be the orbit on the final unheld portion and $q=3+C-c_i\le\Delta+3$. If this portion has begun by $qQ$, translate the clock by $qQ$. The coefficient becomes $c_i$ through the end. The early condition gives a hit of $P-qQ$ by the deadline in the depth coordinate, allowing the initial short signed recovery. To justify the simple multiple apply the launch and wait argument in Section 4 on consecutive aligned $Q$-cells with coefficient $c_i$ and no extra shift or boost. The matching shifts preserve $\mathcal P_i$. After a hit the deficit at the deadline is at most $H+o(h)$, by the same reverse estimate below the simple target. Therefore the offset entering block two is at most $qQ+H+o(h)$.

If the last hold is later, the terminal nonnegative portion, when needed, starts at $O_b(h)$ from this reset or a sign change. Apply (6) in the same translated coordinates with $d=b-q\ge2$. Its high outcome gives the preceding left bound, including a bounded miss, and its low outcome gives an offset at least $P-Q-O_b(h)$. Thus block two receives one of the following ranges:
$$
          [0,(\Delta+3)Q+3H/2],\qquad [P-Q-O_b(h),P+H+o(h)] .       \tag{10}
$$

**Block two.** In the second range of (10), (5) excludes any hold by (9). In the first range put $j=\Delta+3$. The initial depth is at least $P-jQ-1-3H/2$, so the excess over $P-jQ$ is nonnegative by clock two unless a hold already occurs. Indeed on negative excess the deficit loses $H-O_b(\log h)$ on the first two clocks. Its comparison after reaching the pivot and before the hold has coefficient
$$
                          C+2+b-j=c+D\ge A_1 .
$$
SpeedB gives a hit of $jQ$ on this excess by clock $jR+1$, so the **held input clock** is at most $jR<Q$. In either range a late hold gives the late conclusion. In its absence we can subtract $Q$ from the clock, leaving coefficient $C+1$, and apply (8) from local clock $R$ to $P-Q$. Thus block one receives an offset at most $Q+3H/2$ or in $[P-O_b(h),P+H+o(h)]$.

**Block one.** The second range again excludes holds by (9). In the first range use the pivot $P-Q$ and coefficient $C+1+D$ on the excess, as in the preceding paragraph. The hold is by input clock $R$. With no later hold use (8) on the full clock. A late hold already has the desired bound. Thus block zero receives an offset at most $2H$ or in $[P-O_b(h),P+H+o(h)]$.

**Block zero.** In the first range the initial offset has a negative output relative to its advancing row in the first three updates, giving a hold at index zero, one or two. In the last case it gives a reset $H-O_b(\log h)$. In the second range use the signed depth from the start. As in [PhaseBridgeEntry, Section 4](PhaseBridgeEntry.md), the common early condition at $C$ supplies a hit from polynomial entry size. The large-entry clause is used at clock two or after a short loss. Its lead is positive and bounded by Section 2. The prescribed placement merges every member of that table. The placements reach arbitrarily far beyond both starts, proving the theorem. $\square$

The [checks](verify_weighted_bridge.py) test (3), the coefficients, the extra step in the change of shift, and the first and last held clocks. The proof imposes the early condition only at the listed coefficients. Establishing that condition at every exact threshold is still open.
