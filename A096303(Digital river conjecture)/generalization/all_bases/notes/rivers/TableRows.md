# Entering an early table in known phase order

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd. Fix a nonzero doubling cycle $\chi_i$ modulo $m$, indexed by $G=\mathbb Z/\ell\mathbb Z$. Take the full-cycle ordered threshold $a_0$, raised coefficient $C$ and $\Delta=C-a_0$ on the negative lift, with $J_*$ as in [ExponentialGrid](ExponentialGrid.md). Use
$$
     P=b^p,\qquad Q=P/b,\qquad R=Q/b,\qquad H=Dp
$$
at large integer $p$ in this fixed base. In a block of width $P^2$, coefficient $B$ means drift $P-H-B$ in its local coordinates.

We give experiments of [SharedColors](SharedColors.md) with two origins. The first gives the actual stable table in a known order, even at heights $p$ where that table is not known to cover the usual entrances. The second reads the change in the number of steps by correcting for a physical row. This makes [CyclotomicRanks](CyclotomicRanks.md) applicable to the full transition.

## 1. Starting late in the preceding block

Choose a nonnegative $q$ with $q\not\equiv b-1\bmod b$. Put
$$
 i_0=\lceil P/5\rceil,\quad Z_1=qP^2+i_0P,\quad
                 d_0=P-H-(C+1)-s_b(q).
$$
Use a fixed $l$ with $b^l\ge q+3$, the width $W=b^l P^2$ and the **one** physical rule $T_{d_0}(x)=x+s_b(x)+d_0$ throughout. The two blocks with prefixes $q,q+1$ have coefficients $C+1,C$. With $0<\eta\le1/(100b)$, every point
$$
               y=Z_1+jP+u,\qquad 0\le j,u\le\eta P
$$
on the label visits a listed point of $E_C$ in the second block. It first crosses $(q+2)P^2$ after exactly
$$
                              2P+1-i_0-j                            \tag{1}
$$
steps. Consequently the exit phase is $2^{2P+1-i_0-j}(y+d_0)$ modulo $m$. With the same corrected phase $2^{-j}(y+d_0)$ two entries visit the very same listed point. This proves the required row property. In particular the row-zero representatives give **all** listed points and preserve every phase-index difference.

**Proof.** Start at clock $i=i_0+j$ and depth $P-1-u$ in the first block, also for $u=0$. As in [NestedPlacements, Section 1](NestedPlacements.md), a hold at some input before $P$ is compulsory. Indeed before a hold the complement of the depth below $P$ starts at $u$ and stays at most $u+o_p(P)$ by the decreasing-clock bound of [AnyStride](../comparison/AnyStride.md), using first crossing. If there is no hold yet at $tQ$ for $t=\lceil(i+\alpha)/Q\rceil$, the depth is at least $tQ+2b$ since $tQ\le P/4$, and the phase is stable. Subtract $tQ$ in both coordinates until the hit. The coefficient remains $C+1$ and the nonnegative-count comparison of [RaisedCoefficient, Section 2](RaisedCoefficient.md) forces the target $(b-t)Q$ by its own clock.

Every hold here is late since $i\ge P/5>(\Delta+4)Q$. After the first hold the positive depth is $O_b(p)$ and the negative magnitude is at most $H+o(p)$ by RaisedCoefficient, Section 3. For a hold before stabilization, the next at most $\alpha$ steps change the reset by only $O_b(p)$ and cannot give another hold. Thus there is just one hold. The first crossing of the boundary has one of the following forms:
$$
 \begin{array}{c|c|c}
 \text{clock}&\text{offset }x&\text{steps from }y\\ \hline
 P-1&0\le x\le H+o(p)&P-i\\
 P&P-O_b(p)\le x\le P+H+O_b(1)&P-i+1 .
 \end{array}
$$
A hold on the last input counts as one step with unchanged clock.

In the $C$ block, the small entrance gives one initial reset at clock zero, one or two by [PhaseBridgeEntry, Section 4](PhaseBridgeEntry.md), whereas the other entrance already has polynomial signed depth. The early table argument of [RankIntervals, Section 1](RankIntervals.md) applies. The listed point at distance $\tau P+1+w$ from the right boundary takes $P+1-\tau$ or $P-\tau$ steps from the respective entrances. In both cases there are exactly $\tau$ further steps until crossing since its computed first offset is $H+O_b(\log p)>0$ by [NextTables, Section 3](NextTables.md). This proves (1). The table has a unique point for each resulting phase. $\square$

## 2. Reading the next carry

Choose any $0\le t\le\Delta+1$ and put $q=b-2-t$. After the two initial blocks the coefficients run through $C-1,\ldots,B=C-t$, with no further blocks when $t=0$. Take the second origin $Z_2=b P^2$ and $l=2$. The carry at $Z_2$ gives local coefficient
$$
                         A=B+D-1=b+B-2 .
$$
These choices work with $M=2$ in SharedColors. At this second origin the row property is [LinearRows](LinearRows.md) with its Section 1 extension, taking $\eta$ small enough at the fixed base. Indeed $A/b\ge5/6-o(1)$ and $2-U-A/b=\omega+o((\log b)^{-2})$ with $\omega\gg(\log b)^{-2}$ as in [PhaseRouteGap, Section 1](PhaseRouteGap.md). We use its fixed multiple of $(\log b)^{-2}$, which the proof permits. In particular a point $Z_2+x$ of phase $\chi_i$, with $x=O_b(p)$ or $x=P+O_b(p)$, meets the second representative of index $i$ or $i-1$ respectively.

**A larger left allowance.** If the phase modulo $D$ is already stable, the correction to $i-1$ also works whenever
$$
                0\le P-1-x\le \lfloor J_*/4\rfloor Q .             \tag{2}
$$
This covers the terminal small alternative of [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md), since $\Delta=o(J_*)$. The signed small window on the other side of the row is left unchanged.

To verify (2), assign clock zero and depth $P-1-x$. A representative of the row-zero test takes one ordinary step to its clock zero, of signed depth $O_b(p)$. Follow the depth at local clock intervals of length $Q$. In cell $j=0,1,2,3$ the coefficient is $A-j$, and each hold counts as one extra physical step. In comparing two paths we match their normalized phases after stabilization. We show that the first three cells each have exactly one hold and leave depth $O_b(p)$ after the third. Thus in the fourth cell the canonical record of LinearRows identifies the two paths when the corrected phases agree. All meetings occur below $W$.

Here are the estimates. Write $s_0=\lfloor J_*/4\rfloor$ and $\theta=(\log b)^{-3}$. The upper estimates of [SpeedBRecords, Sections 1–2](../comparison/SpeedBRecords.md) apply also at $A-j+s'$ for $0\le s'\le s_0$ as in LinearRows, since $s_0/b=o(\omega)$ and $A-j+s'\ge0.8b$. On negative parts the absolute depth remains $O_b(p)$ by [WideLinearRows](WideLinearRows.md). A cell starting with signed depth $O_b(p)$ has a canonical hit at $Q-O_b(1)$ with positive lead by LinearRows. The reset thus leaves only $O_b(p)$ at that cell's end. For the row-zero representative the preliminary stabilization uses only a fixed number of clocks and fits the hypotheses there.

At a nonnegative start the hit has positive lead by the speed-$b$ lower bound of LinearRows, Section 1, which uses no upper bound on the initial position before a hit. Starting at most at $s'Q$, a hit cannot precede $(b-s')R-O_b(1)$. In fact remove $s'Q$ in position from the last nonnegative portion over that pivot, with entry zero or $O_b(p)$. On each successive clock interval of length $R$ and position interval of length $Q$ the upper projection of SpeedBRecords for the adjusted coefficient applies. It gives excess $O_b(p)$ at matching cuts and a bounded lead for the final hit, just as in [FrontRows, Section 2](FrontRows.md). To see the excess assertion, inside each such cell split into $b^3$ equal pieces as in SpeedBRecords. The last piece has clock prefix weight at least $2D$ after removing the cell origin, so after a crossing the upper coefficient above the next position pivot is at most $A-j+s'+1-2D$. This is below $-\lceil D/2\rceil-3$. The first crossing can only be in that last piece by the propagated small allowance.

Use $s'=s_0$ in the first cell. At $(b-s')R$ or the later actual reset, start with $O_b(p)$ depth. After subtracting $(b-s')R$ from time the coefficient is $B-2+s'$. The remaining $s'R$ clocks cannot attain $Q$ by ExponentialGrid at the smaller scale, since $\Delta+s'\le J_*$. A coefficient below $a_0$ would give the subcritical bound directly. Every fresh nonnegative portion satisfies the same exclusion. Thus no second hold occurs and the next depth is at most $Q$.

Use $s'=1$ in the second cell if the start is nonnegative. The remaining coefficient after the same subtraction is $B-2$ and the time horizon is $R$. The one-cell bound of FirstUnitCoefficient, Section 1, gives peak at most $R+O_b(p)$, or use the subcritical bound below $a_0$. Hence there is still just one hold.

The third cell now starts with positive part below $\theta Q$ since $R=Q/b$. Use the invariant allowance (2) of SpeedBRecords with time length $R$ and position length $Q$. After removing matched prefixes it propagates the same allowance at each cut, also for fresh crossings. The hit of $P$ can occur only in the last clock interval $R$. In that interval the normalized speed bound of [SpeedBCeiling, (7)](../comparison/SpeedBCeiling.md) on the excess above $(b-1)Q$ puts the hit in the last $2\theta R$ clocks, since $b^{-1/12}=o(\theta)$. The two leading clock digits at every remaining input have sum at least $2D-2b\theta-2$. Thus the coefficient on each positive portion after reset is again below $-\lceil D/2\rceil-3$ after removing the two clock digits, giving $O_b(p)$ throughout by [SpeedB, Section 1](../comparison/SpeedB.md). This proves the third-cell assertion including uniqueness of the hold. On signed inputs, removing $jQ$ at cell $j$ is valid even for the last update with clock weight $s_b(i+1)$, since $j+1<b$. This proves (2).

## 3. A binary transition test

Index the first representatives by the **predicted phase** $\chi_i$ at $Z_2$, using (1) with $j=0$ followed by $P+1$ steps per subsequent block. This relabeling is one rotation of $G$. Suppose the prescribed continuations have used the predicted number of steps up to the entrance of block $B$ and enter it with offsets in $[0,H+O_b(\log p)]$. When $t=0$ the initial exit itself already gives all the predicted phases and only row zero is needed. Otherwise apply [PhaseRouteGap, Section 2](PhaseRouteGap.md) at $B$.

* On an orbit with $B<c_i$ the small alternative or a departure one step early forces the corrected index $i-1$, by (2) and the small window at zero. Indeed the small alternative gives depth at most $(2+3\Delta)Q+O_b(p)$, or negative magnitude $O_b(p)$.
* On an active orbit with $B\ge c_i+2$ the signed table yields the corrected index $i$.
* At $B=c_i$ an ordinary early hit or bounded miss also gives $i$. For an entrance from a prescribed hit or miss in a fixed finite list, this is guaranteed on a density-one set of $p$ by [NextTables, Section 3](NextTables.md).

In these statements $c_i$ denotes the first unit coefficient on the orbit of the negative lift of the predicted phase, and the conclusions concern each indicated representative separately. At an unclassified entry, one may still use the actual calculation through the carry. No automatic outcome at $B=c_i+1$ is assumed.

Whenever all representatives have one of the two corrections there is a map
$$
                         f(i)=i-\mathbf1_{i\in B_1}
$$
to the second origin, where $B_1$ records the one-step corrections. By SharedColors the two colorings obey $\gamma_1=\gamma_2\circ f$ for all but $o(n)$ exponents up to $n$ on the sequence there, whenever this experiment is available. In particular the balance and interval restrictions of [CyclotomicRanks, Sections 3–4](CyclotomicRanks.md) apply. Even if just some representatives are classified, every resulting identification at the first origin must satisfy its order restriction.

The [finite examples](verify_table_rows.py) test (1), the two types of entrance and the matching of the exit phases. They do not certify the asymptotic estimates or force a nonconstant correction.
