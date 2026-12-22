# The two base-seven rivers

For every nonnegative drift $e$ and every pair of nonnegative integers with $x+e>0$, $y+e>0$, put $T_e(u)=u+s_7(u)+e$. Then
$$
 \exists i,j\ge0,\quad T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 (3\mid x+e\iff 3\mid y+e).
$$
In particular $R_7(e)=2$. The [final Lean theorem](../../classification/lean/Classification/Seven/Complete.lean) proves this without a transfer hypothesis. [Audit.septenary](../../classification/lean/Audit.lean) uses the digit recurrence and an independent definition of iteration.

The shifted residues double modulo three, with cycles $\{0\}$ and $\{1,2\}$. The [zero-cycle theorem](../../zero_cycle/AlignedZero.md) settles the first cycle. To merge the second, the global [four-block construction](../all_bases/common/LeanBlocks.md) allows a different time of entry for each orbit.

## Domains

Put $h=7^\ell-300\ell$, $P=7^h$, $Q=P/7$, $R=P/49$ and $L=P/343$. Take $\ell$ sufficiently large for the drift and the initial range under consideration. The four successive blocks of width $P^2$ have local drifts $P-6h-c$, with $c=4,3,2,1$ in that order. Let
$$
 J=[P-7^{h-5},P+7h].
$$
The following table records the allowed offsets upon first entry. The [three transfer lemmas](../../classification/lean/Classification/Seven/Rows/Feeds.lean) send each domain into the next.

| Block | Incoming offsets |
|---|---|
| 4 | $[0,P+6h]$ |
| 3 | $[0,3Q+7h]\cup J$ |
| 2 | $[0,Q+48h]\cup J$ |
| 1 | $[0,7h]\cup J$ |

The nonzero label is represented after alignment by shifted residues 2 and 4 modulo six. [Crossing a block](../../classification/lean/Classification/Seven/Transport.lean) preserves this pair with the updated drift.

## The signed clock

Write the local position as $(i+1)P-1-w$. The tentative height is
$$
 w'=\begin{cases}
 w+s_7(w)+c-s_7(i),&w\ge0,\\
 w+6h+c-s_7(-1-w)-s_7(i+1),&w<0.
 \end{cases}
$$
A reset subtracts $P$ from $w'$ at the same index when $w'\ge P$. Otherwise the index advances. The [trajectory construction](../../classification/lean/Classification/Seven/Rows/Build.lean) proves that two consecutive resets are impossible and that the first height $v_i$ at each index satisfies $-1-7h\le v_i<P$. In particular these states are reached under the ordinary local map. The [first physical exit](../../classification/lean/Classification/Seven/Rows/Cross.lean) has offset at most $7h$ or exactly $P-1-v_P$.

After a reset at or beyond $(c-1)Q+P/7^6$, the [remaining clock prefixes](../../classification/lean/Classification/Seven/Rows/Quiet.lean) keep the positive part of $v_P$ strictly below $7^{h-5}$. This gives the required right interval. The other way to finish is to retain a high level. Once an eligible level is reached, the [retention lemma](../../classification/lean/Classification/Seven/Rows/Retain.lean) limits its subsequent loss to $7h+1$ on a reset-free interval.

## The split in block four

The [split theorem](../../classification/lean/Classification/Seven/Rows/Split.lean) gives
$$
 v_Q\ge R-7h-1\quad\text{or}\quad v_Q\le4L+7^{h-19}.
$$
Only the last subinterval $[6R,Q]$ is needed. If $R$ is attained there with no further reset before $Q$, use retention. Otherwise take the [last uninterrupted segment](../../classification/lean/Classification/Seven/Rows/Segment.lean) above $3L$ ending at $Q$, if present. Subtract $6R$ from the clock and $3L$ from the height. The coefficient becomes one and the segment stays below $4L$. A checkpoint before the target clock would force a hit of $4L$ by that clock. Consequently the inputs strictly lag. The initial clock cannot be zero, so the segment starts with height at most $6h+6$.

At local clock $L$ the [lag bound](../../classification/lean/Classification/Seven/Lag.lean) gives height at most $L/2$ if the segment is already present. An entry after $L$ has this same bound at its own clock. The [remaining comparison](../../classification/lean/Classification/Seven/Rows/Gap.lean) then ends at most at $L+7^{h-19}$ in the translated coordinates. This proves the split.

## The three transfers

In block four, a large height at $Q$ forces a reset before $3Q$ by [the large-input theorem](../../classification/lean/Classification/Seven/Early/Trigger.lean). Either its successor or the small input at $Q$ satisfies the [coefficient-three delay](LeanSevenWindow.md) after removing $Q$ from the clock. Thus any reset from $3Q$ onwards is late. If there is none, the [fresh clock](../../classification/lean/Classification/Seven/Rows/Fresh.lean) forces attainment of $4Q$ by clock $P$. Retention gives the required offset at most $3Q+7h$.

In block three the left interval forces a [reset before $Q$](../../classification/lean/Classification/Seven/Rows/Large.lean). The right interval is already small in the height coordinate. In both cases the same delay excludes a reset between $Q$ and $2Q+P/7^6$. With no later reset, the fresh clock at $Q$ forces attainment of $6Q$, and the left offset is at most $Q+7h$.

In block two a left input forces a reset before $P/49$. The [signed return theorem](../../classification/lean/Classification/Seven/Late/Force.lean) then forces [another reset](../../classification/lean/Classification/Seven/Rows/Again.lean). A right input forces at least one reset. In either case the relevant reset must be late by [shifting the clock by one](../../classification/lean/Classification/Seven/Grid/Shift.lean) and applying the coefficient-three delay. These alternatives are combined in the [endpoint lemmas](../../classification/lean/Classification/Seven/Rows/End.lean).

In block one the [terminal carry](LeanSevenTerminal.md) puts every allowed input on one river. The two possible exits differ by one step after the carry. This proves sufficiency. A positive representative for each of the two labels gives the exact count.

## Uniform statement through base ten

[Classification.throughTen](../../classification/lean/Classification/ThroughTen.lean) now proves the conjectured criterion for $2\le b\le10$. For every factorization $b-1=2^a m$, meeting is equivalent to intersection of the two doubling orbits of $x+e$ and $y+e$ modulo $m$. Choosing $m$ odd makes these orbits cycles. The proof first obtains the equal-residue statement for each base and then applies the common [alignment lemma](../../classification/lean/Classification/Cycles.lean). The corresponding unrestricted assertion for all bases remains open.
