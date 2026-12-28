# Advancing wraps with a macroscopic negative displacement

Keep the notation of [AdvancingWraps](AdvancingWraps.md). In particular $M=b^h$, $Q=M/b$, $R=Q/b$, $H=Dh$, and $A=C+j$ with $j$ decreasing from $j_*=\lfloor0.88K\rfloor$. Keep one rotation orbit $\mathcal P_0$ on the negative stable lift. Write $c$ for its first exact unit coefficient.

**Theorem (hand proof candidate).** There is a fixed $\delta_b>0$ such that the density bounds in (4) of AdvancingWraps still hold with all the following changes together.

* The list runs down to **block 2**. The required visit in that block is $w=M+w_*$ at clock $M-\tau$, with $(\tau,w_*)$ in the table $E_{C+2}$ of [TwoSlopes](TwoSlopes.md).
* Allow any integer $0\le l\le\delta_b M$ and initial input
$$
                         -4D\delta_b M\le w\le M+2H .
$$
* At all wraps $w\ge M$ choose one of the following conventions, fixed on the whole list. The ordinary lines $w<M$ are unchanged from (1) of AdvancingWraps.
$$
 \begin{array}{ll}
    \xi=0:& w'=F(w-M)+A+1-Dl-s(t-1)\quad (t>0),\\
           & w'=F(w-M)+A+2-Dl-H\quad (t=0),\\[2pt]
    \xi=1:& w'=F(w-M)+A+2-Dl-s(t)\quad (t\ge0).
 \end{array}                                                       \tag{1}
$$
At a good height the conclusion is simultaneous over both conventions and all the indicated inputs and $l$. We call these heights regular for (1). The equality statement for two paths uses the **same** choice of $\xi,l$. The purpose is to obtain long intervals of exponents in [ExponentBands](ExponentBands.md). The second convention will also apply to a signed comparison in its own right.

## 1. Returning before a specified cut

The phase rule and the exclusion of a hit exactly at the last output of a block are unchanged. Indeed the new line in (1) gives the same doubling, and the positive part just after a wrap is still $O_b(h)$. The negative part need no longer be logarithmic.

Let $k$ be a sufficiently large fixed integer, $W=b^{h-k}$ and take $\delta_b=b^{-k}/(100D)$. Each initial negative magnitude and each new negative magnitude is at most $W/8$ for large $h$, since a wrap contributes at most $Dl+H+O_b(1)$ and a fall from a nonnegative state below $M$ contributes at most $H+O_b(1)$. The reverse estimate of [AnyStride, (2)](../comparison/AnyStride.md) on each negative portion gives magnitude below $W/4$ at every clock. This remains true through the fixed number of blocks at the given base by iteration with error $o_h(W)$. For portions entering from nonnegative states below $M$ we have the sharper magnitude $H+o_h(H)$ until a new wrap.

**Return claim.** An uninterrupted negative run cannot use $R/4$ consecutive inputs inside a block. To see this, such an interval contains a full aligned word of length $S=b^{h-4}$, since $2S<R/4$. Put $z=W+w$ on negative inputs in this word, and write its clock as $p S+i$, $0\le i<S$. Then
$$
                     z'=F(z)+Dk-1+A-s(p)-s(i) .                   \tag{2}
$$
This follows by complementation below $W$, and $s(p)\le4D$. Choose $k\ge7$ large enough that all these coefficients exceed the constant in AnyStride, Section 2. Its increasing-clock bound forces $z$ to reach $W$ within $2W<S$ clocks. The sign changes, proving the claim. Once there is a nonnegative input, all later negative magnitudes before the next wrap are at most $H+o_h(H)$ by the sharper bound above.

Consequently, after a hit at least $R/2$ clocks before a proposed restart, the wrap has been completed and any negative depth at the restart is of the usual small size, provided there was no other intervening hit. The same holds at any restart at least $R/2$ clocks inside the block with no preceding hit there. A negative input continuing across the left endpoint is covered by (2) inside the new block.

## 2. Recovering the terminal table

Use the two acceptable ends in (5) of AdvancingWraps. As there a late hit, at or after $(j+\Delta+1)Q$, leaves a terminal state with positive part $O_b(h)$. Its negative magnitude can be larger as in Section 1. A second hit must be late, since the fresh nonnegative entry after a wrap is still $O_b(h)$. From the small end of (5) there is no early hit. From the large end, for $j\ge4$, there is a hit by $Q$ as in that note, including a possible initial hit at zero.

Thus in a block $j\ge4$ with acceptable entrance, either the output has positive part $O_b(h)$ or, on removing $2Q$ from the clock after that early hit or with no hit, we have the simple-target bound at $C+j-2$. By the return claim the new signed entry has the usual lower bound. The result is
$$
                     w(M)\ge M-2Q-H-o_h(H)
$$
in the absence of a further hit. This is acceptable in the following block. This proof never asks for a launch while a large negative displacement is still waiting to return.

In block 3 from this large end one hits by $2R$. In detail subtract $M-2Q$ from the position. If below it, the deficit is at most $H+o_h(H)$ and recovers within two initial steps by complementation just as at $M-Q$ in [PhaseBridgeDelay, Section 5](PhaseBridgeDelay.md). On the excess the coefficient is $C+3+b-2$, so [SpeedB, part 2](../comparison/SpeedB.md) applies to target $2Q$ with room in the coefficient range. At the other end a small positive part $O_b(h)$, or a negative start, excludes any such early hit. A later hit after an early one is late. Otherwise use the delayed bound with shift $3R$ and reference $C$ as in [PhaseBridgeSeveral, Section 3](PhaseBridgeSeveral.md). The signed entry at $3R$ is small if negative by Section 1. The verification of the signed convention in AdvancingWraps applies with $3R$ in place of $2R$. The output at $M$ is at least $M-O_b(1)$ if there is no late hit.

In block 2 the entrance thus has positive part $O_b(h)$ or is within a bounded distance below $M$. In the latter case a hit occurs in one step. An initial hit at zero is harmless as well. Take the last such wrap, if needed, and use its first subsequent nonnegative entry, or use the small nonnegative entrance or first return in the other case. This gives a polynomial start at an arbitrary clock before $2R$ by Section 1. By a polynomial start here we mean height $O_b(h)$, including fresh entries after a negative output. The small-floor upper proof of TwoSlopes, Section 1, excludes a hit of $M$ before the last $Q$-cell from any of these starts. At $M-Q$ the excess over $M-Q$ is at most $O_b(h)$ by the same proof. For the lower bound use the shortened horizon of PhaseBridgeSeveral with shift $2R$ from clock zero of this block and terminal clock $M-Q$. This gives
$$
                  w(M-Q)\ge M-Q-H-o_h(H).
$$
The delay is legitimate by the return claim. No further hit could have interrupted it by this time.

On the last $Q$-cell remove the matched prefixes at $M-Q$. The signed input then satisfies the usual small bound at order $h-1$, and the local coefficient is $C+2$. The initial signed recovery and the count argument of [RaisedCoefficient, Section 2](RaisedCoefficient.md) force the early table $E_{C+2}$ at this last cut. The last cell's tag is exactly the full deadline tag, since both subtracted prefixes are equal. This proves the desired test whenever one entrance at $j\ge4$ is acceptable.

## 3. Moving the observation one short period to the left

A witness to failure must have intermediate outputs at every $j\ge5$. Write $w_j$ for the output of block $j$ and $T_j$ for its hit time. There is precisely one hit, with a positive ordinary segment before it. Put $q=j+C-c$. We have
$$
                 (q-2)Q-R/2<T_j<qQ .                               \tag{3}
$$
For the upper bound, a hit at or after $qQ$ gives the small-or-continuing alternative at $c$ on the final nonnegative portion, as in AdvancingWraps. For the lower bound, after a hit by $(q-2)Q-R/2$ the signed restart at $(q-2)Q$ is allowed by Section 1. Use [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) at $c+2$ if $c+2<C$, and the simple lower bound at $C,C+1,C+2$ otherwise. Retention excludes the intermediate endpoint. The same restart with no hit at all excludes that case. Multiple hits would make the last one late. Positivity before the hit follows from the fresh-entry exclusion through $(j_*+\Delta+6)Q$.

The extra $R/2$ in (3) has negligible effect on the passage law. In particular both (7) of AdvancingWraps and its coarse form still apply in the two intervals of block indices used there. Indeed the time error in units of $Q$ has increased by at most one, which is included in the stated error in the inversion.

At each such index split the alternatives exactly as before at $(q-1)Q$:

* A hit there or later, or an earlier hit with value at that cut at most $JR$, gives the same first alternative, with the same $J$ and loss as in AdvancingWraps. A hit one step earlier produces its wrap output right at the cut. Only the positive part of this output needs a bound.
* In the other case $T_j<(q-2)Q+3R$, since a later hit permits removal of that prefix at coefficient $c-1$ on the resulting positive portion through $(q-1)Q$. This would leave less than $JR$ by the small bound at that coefficient.

In the latter case take the observation at
$$
                           U_j=(q-2)Q-R .
$$
This is **strictly before** the hit by (3). From here to the hit there are at most $4R$ steps. In the coordinates with time origin $(q-3)Q$ the ordinary coefficient is $c+3$ through the end of the $Q$-period or through the hit. For the next $Q$-period, if needed, use $c+2$. Applying [TightSpeed, (1)](../comparison/TightSpeed.md) at depth two to the one or two pieces gives
$$
                           M-6Q\le w(U_j)<M .
$$
Here and below $w(U_j)$ denotes the value inside the current block. The length of the observation from $(q-3)Q$ to $U_j$ is $Q-R$. Therefore [ShortFastPulse](ShortFastPulse.md), with $s_0=1$ and $m_0=6$, gives the same loss and count bounds as the second alternative of AdvancingWraps.

Equality of the observed values for two indices implies $D(j-j')\equiv0\bmod u$ since the same $R$ was subtracted from both observation clocks. Their weighted phases are compared on the same orbit. The continuations agree through the earlier translated endpoint: the time translation between the two clocks is still $(j-j')Q$, and both wrap conventions in (1) respect the translation since the wrap occurs after the observation. The comparison of the two endpoints in AdvancingWraps is unchanged. In particular a single datum confines the corresponding rotation to one of the same short arcs.

Applying the two rotations in that note, with a single witness at each failed height, proves both bounds (4) there. No simultaneous loss over the possible displacements or the two wrap conventions is needed. $\square$

The [integer tests](verify_wide_wraps.py) check the translated negative runs, both update conventions, the shortened observation and the changing clock origin. These are local checks of the formulas.
