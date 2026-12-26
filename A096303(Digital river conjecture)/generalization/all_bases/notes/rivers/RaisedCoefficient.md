# Raising the last coefficient to remove the second terminal list

Write $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a fixed integer $e\ge0$. Fix one nonzero doubling cycle $\mathcal R$ modulo $m$. Use the stable lift of $-\mathcal R$ modulo $D$, that is, the unique lifts divisible by $2^\alpha$. Denote the lifted cycle by $\mathcal P$.

**Theorem.** For every sufficiently large radix the following implication holds. Partition $-\mathcal R$ into sets $\mathcal P_r$ with $2\mathcal P_r=\mathcal P_{r+1}$, indices modulo $g$, where $g$ divides a power of $b$. Assume the [early exact exit hypothesis](../common/RepeatedPassages.md) on each set at its own unit-clock upper threshold $a_r$. Then there is a **single meeting class** of $T_e$ on the label $\mathcal R$ for every $e$. The thresholds can differ. No condition on the count of positive offsets is needed.

The assumption is used only in Section 5. Sections 1–4 give a reduction without that assumption, leaving one interval of possible first repetitions in the fourth block from the end. In particular the argument below does not assert early exact exit at the threshold in arbitrary bases.

## 1. A cost with two useful bounds

Let $\Lambda$ be the threshold of [RotationIteration](../comparison/RotationIteration.md) for the uniform measure on $d/D$, $d\in\mathcal P$. Use the shrinking margin $\eta_b$ of [FasterMargin](../comparison/FasterMargin.md). Put
$$
       \delta=\lfloor b(\Lambda-\eta_b)\rfloor,\qquad
       C=1-\delta,\qquad L=1-\lceil b(\Lambda+\eta_b)\rceil .
$$
Write $a_0$ here for the unit-clock ordered upper threshold on the **whole stable cycle** $\mathcal P$ modulo $D$. We will index the sets in the conditional theorem separately in Section 5. We have
$$
 L<a_0\le C,\qquad
 \Delta=C-a_0\le 2b\eta_b+1,\qquad
 |\delta|\le b/5,\qquad \Delta+5\le J_b , \tag{1}
$$
for all sufficiently large $b$. Here $J_b$ is the allowance in [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md). Indeed $-1/8\le\Lambda\le1/6$ by [BroadRows](BroadRows.md). The bounded half of FasterMargin excludes growth from every fixed floor at coefficient $L$, and the other half gives a growing exact path at $C$ from a fixed input of nonnegative count. Use [GrowthEquivalence](../comparison/GrowthEquivalence.md) for the threshold. Finally $\eta_b=o((\log b)^{-4})$ and $J_b\gg b/(\log b)^4$.

Take $P=b^h$, $H=Dh$, $Q=P/b$, $R=Q/b$, with $h$ sufficiently large after fixing $b$. Two consequences will be used.

* At $C+j$, $0\le j\le3$, a stable nonnegative portion from height at most $J_b Q+o(P)$ cannot attain $P$ by clock $(\Delta+5)Q$, even with an arbitrary entry clock. This is the first conclusion of PhaseBridgeSubdivisions, with coefficient increment $\Delta+j$. We can apply it at any sufficiently large spatial power.
* At $C,C+1,C+2,C+3$ the exact nonnegative comparison has the early exit property on the whole stable cycle, proved next. Unlike the first bound, this conclusion uses early clocks.

## 2. Removing the restriction on the initial count

At coefficient $C+j$ use the cost $\delta'=\delta-j$ and phases $d_i\in[1,D)$ representing the stable cycle in doubling order. Write
$$
 x_{i+1}=F(x_i)+1-\delta'-s(i),\qquad
 x_i=i+\delta'+d_i+Dn_i . \tag{2}
$$
From any clock $i\le\lfloor\sqrt b\rfloor$ and nonnegative count $n_i$, [AllDepthThreshold, Section 1](../comparison/AllDepthThreshold.md) with FasterMargin gives the upper hit of $E=q b^k$, $1\le q\le D$, $k\ge1$, by clock $E$ without a preceding negative output, if the nonnegative start is below $E$.

Let $t_b=\lceil\log_2 D\rceil+1$. Among the phases at any $t_b$ consecutive clocks there is a $d_i\le D/2$. Otherwise $D-d_i$ doubles on every transition in this interval, which is impossible since it starts at least one. In particular, for a nonnegative portion starting at clock zero, one or two, by clock $t_b+1$ it has either exited, or already had a nonnegative input with
$$
                          i+\delta'+d_i<D .
$$
Indeed $t_b+1+b/5+D/2<D$ eventually. At that input $n_i\ge0$ by integrality. It follows that any lower exit before an upper hit is a short one, by clock $t_b+1$. Its depth is bounded by a constant depending only on $b$. For $I=t_b+3\le\lfloor\sqrt b\rfloor$ all starting heights at least $2b$ from any clock $0,\ldots,I$ have nonnegative count. This proves the second assertion of Section 1.

For a signed physical comparison with no repetition, use the local depth $w$ and clock $i$ in the block of width $P^2$, with position $(i+1)P-1-w$ and coefficient $c=C+j$. The tentative update is
$$
 W=\begin{cases}
 F(w)+c-s(i),&0\le w<P,\\
 w+H+c-s(i+1)-s(-1-w),&w<0.
 \end{cases} \tag{3}
$$
When $W\ge P$ repeat the index and use $W-P$. Otherwise advance the clock. The normalized phase of the depth is the negative of the shifted physical phase after division by $2^i$ in the stable group. In particular each uninterrupted nonnegative portion obeys the required residue condition. For $w<0$ the magnitude $-1-w$ has the decreasing-clock rule of [PhaseBridgeDelay, Section 1](PhaseBridgeDelay.md). It stays at most $H+o(h)$ when the entry obeys the same bound. A short lower exit in (2) therefore gives a large positive height $H+O_b(1)$ one step later, within the allowed early clocks. An initially negative depth of magnitude at most $H+o(h)$ gives a nonnegative input at clock one or leaves negative magnitude $o(h)$ there and gives a large positive input at clock two. The same reasoning on a translated clock applies when the first few clock digit sums differ from the local ones by the subtracted constant.

**Bounded first hits.** At $C$ every hit of $P$ by clock $P$ on a nonnegative portion of polynomial initial height in $h$ has
$$
                        1\le\tau=P-i_{\rm hit}\le T,\qquad
                        0\le w_{\rm hit}-P\le W_* , \tag{4}
$$
for fixed bounds. To see this apply the proof of [PhaseBridgeSeveral, Section 2](PhaseBridgeSeveral.md) with $C$ in place of the terminal coefficient and $a_0$ for the subcritical bound. In each $Q$-interval the first assertion of Section 1 excludes the next pivot through local clock $(\Delta+5)R$. On the later $R$-cells the coefficient on the excess above that pivot is at most $C+1-(\Delta+5)<a_0$. Thus all such excesses have size $O_b(h)$ by the linear peak below $a_0$. Removing the last equal prefixes of time and space preserves the hit pair and reduces the exponent by one, giving boundedness. A hit exactly at the deadline is excluded by [PhaseBridgeEntry, Section 2](PhaseBridgeEntry.md), since $C\le1+b/5$. This argument uses no exit assumption at $a_0$.

## 3. A criterion at block 2

Use the placements from [PhaseBridge](PhaseBridge.md) for the finite rectangle (4), with coefficient $C$. The four consecutive blocks of width $P^2$ before the outer cut $Y$, indexed $3,2,1,0$, have effective drifts $P-H-C-j$. All earlier starts in a fixed finite set enter block 3 at offsets at most $P+H+o(h)$, with stable shifted phases, by the preceding block and digit length bounds of [PhaseBridgeBlocks](PhaseBridgeBlocks.md). These same bounds on the offsets apply at each of the next entrances.

Write
$$
                 M=\lfloor b+C+2-\lceil b/2\rceil-8\rfloor .
$$
For sufficiently large $b$, $\Delta+3\le M\le D$. It suffices to bring all paths to block 2 with offset in
$$
 [0,M Q+3H/2]\qquad\text{or}\qquad[P-J_b Q-o(P),P+H+o(h)] . \tag{5}
$$
In the second interval the error on the left may be any fixed uniform $o(P)$.

Here are the details. In blocks $1,2,3$ any repetition at an index at least $(\Delta+4)Q$ leaves only $O_b(h)$ nonnegative depths afterwards. Remove the clock prefix on each remaining $Q$-cell to get coefficient at most $C+3-(\Delta+4)<a_0$, with resets and sign changes of size $O_b(h)$. Thus an arrival in the next block has either offset at most $H+o(h)$ or offset in $[P-O_b(h),P+H+o(h)]$. After **any** repetition, a further one by $(\Delta+5)Q$ is excluded by Section 1, since every fresh entry has polynomial height. In particular a second repetition always gives the preceding late conclusion.

In block 2, from the left interval in (5) the first repetition occurs before $Q$. This is [PhaseBridgeBlocks, Section 3](PhaseBridgeBlocks.md) with pivot $P-MQ$. The excess has coefficient $C+2+b-M\ge\lceil b/2\rceil+8$, so [SpeedB, part 1](../comparison/SpeedB.md) applies. From the right interval the first assertion of Section 1 excludes any early repetition. If there is no late repetition, on subtracting $Q$ from the clock we have coefficient $C+1$ until the end at $P-Q$. On the full block 1 the same coefficient is present without subtraction.

We spell out the delayed comparison used in these two blocks. From clock $R$ with no further repetition, a signed comparison at $C+1$ ends with depth at least $P-Q-H-o(h)$ at $P-Q$, or at least $P-O_b(1)$ at $P$. These are precisely [PhaseBridgeSeveral, Section 3](PhaseBridgeSeveral.md) with base coefficient $C$ and shift multiplicity one. Its proof needs only the early exits at $C$ on the set in use and the boosted bound at $C+D$. The former holds by Section 2 and the latter by SpeedB, part 2, since $1-C=\delta$. In detail the shifted clock at distance $U$ has coefficient $C+D\nu_b(\lfloor t/U\rfloor+1)$ on nonnegative depths. On a cell with no boost use (2) and the short-loss recovery at the aligned position, and with a boost use SpeedB. At the prescribed carries the boost reaches the next pivot in $U/b$ steps, so the shift can be shortened from $R$ to a fixed large power by factors of $b$. The waiting bound from [PhaseBridgeDelay, Section 3](PhaseBridgeDelay.md) gives the stated endpoint estimates. This step does not use subcriticality at $C-1$.

Consequently block 1 receives an offset at most $Q+3H/2$ or in the right interval with $O_b(h)$ error. From the first range the first repetition is by $R$ using the pivot $P-Q$ and SpeedB, part 2, at $C+D+1$ as in PhaseBridgeDelay, Section 5. From the other range there is no early repetition. The delayed comparison on the full clock or a late repetition gives block 0 an offset at most $2H$ or in $[P-O_b(h),P+H+o(h)]$.

In block 0 the first range gives a reset at index zero, one or two by the short calculation of PhaseBridgeEntry, Section 4. In the second range start immediately with the given signed input. Section 2 forces a hit from polynomial height by clock $P$. By (4) it is an early pair in the prescribed rectangle. PhaseBridge identifies every such arrival, allowing different iteration counts. This proves the criterion.

## 4. The remaining interval without any exact exit assumption

In block 3 the only case not covered is a **first** repetition at
$$
                 3Q<i<(\Delta+4)Q \tag{6}
$$
with no later repetition and with the arrival outside (5). Indeed a late or a second repetition was treated in Section 3. With no repetition or a first one by $3Q$ and none afterwards, subtract $3Q$ from the clock. The remaining coefficient is $C$ on $[0,P-3Q)$. The early exit and recovery of Section 2 force attainment of $P-3Q$ by that deadline. On any subsequent fall below this level the deficit is initially at most $H+O_b(1)$ and has the reverse bound $H+o(h)$ as in PhaseBridgeBlocks, Section 4. This yields the left interval of (5).

Thus a sufficient condition for coalescence in sufficiently large bases is that no uninterrupted path from such a reset gives an intermediate final depth between the two ranges of (5). It suffices to check the last nonnegative portion ending at clock $P$. An arrival on the negative side before that clock is already small. The length of (6) in units of $P$ is at most $(2b\eta_b+2)/b$.

## 5. Closing (6) under the separate exit hypotheses

Now take the partition of the theorem. Denote its thresholds by $a_r^{\rm part}$ to avoid confusion with $a_0$ above. By projection and the exact growing input with stable phase, each threshold is also the ordered upper threshold on its stable lift, as in PhaseBridgeSeveral. Hence $a_0\le a_r^{\rm part}\le C$. The upper inequality follows by using a fixed input of nonnegative count in (2) in the chosen set.

In block 3 after the first repetition let $r$ be the active set and take
$$
                         q=3+C-a_r^{\rm part} .
$$
We have $3\le q\le\Delta+3$. With no later repetition, if the reset is at or before $qQ$ use the assumed exit at coefficient $a_r^{\rm part}$ on subtracting $qQ$ from the clock. The aligned-multiple conclusion and retention in PhaseBridgeBlocks, Section 4, give an offset at most $qQ+H+o(h)$.

Otherwise the final nonnegative portion, if needed, starts above local clock zero on this translated comparison at its threshold. Its initial height is $O_b(h)$. If the entry is later than $h^3$ its height remains $O_b(h)$ by the late bound at the threshold. For an entry by $h^3$ apply [PhaseBridgePowers](PhaseBridgePowers.md) with $E=P-qQ$. Either it reaches $E$ by the deadline, with the preceding retention bound, or the final depth is at most $Q+O_b(h)$. Both outcomes give (5). This proves the theorem by Section 3, since every finite pair of starts is covered at sufficiently large placements. $\square$

The use of $C$ changes the final placement. It does not exclude a positive offset in the earlier placement at $\max_r a_r^{\rm part}$. The bound in [TargetPassage](TargetPassage.md) pertains to that earlier coefficient. The [integer checks](verify_raised_coefficient.py) test the starting count, shifts, and signed local rules. They do not estimate the asymptotic cutoff.
