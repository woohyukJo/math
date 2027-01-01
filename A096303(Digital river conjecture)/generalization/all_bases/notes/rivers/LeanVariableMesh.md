# Tracking a short word at variable order

For each $b\ge128$ the order used in Lean is
$$
 n=24+\max(0,\lfloor\log_2(b-1)\rfloor-22)
   =\max(24,1+\lceil\log_2 b\rceil).
$$
This extends the [mesh tracking](../comparison/MeshTracking.md) proof
to an arbitrary period. The lemmas here are kernel proofs.
They do not supply the comparison inequalities for every base.

## Choosing the last children

Write $\ell=Gu$ for the period and its group count. The
[half-period lemma](../../lean/Classification/General/RadixHalf.lean)
gives $2u+2\le b$. When $G\ge2$ this follows from $\ell\le b-2$.
For odd $b$ every stable representative is even. For even $b$
with $G=1$ the period is odd, so the cycle is disjoint from its
negative. Either count suffices.

At the [chosen order](../../lean/Classification/General/PreMeshDepth.lean),
$\ell<b\le 2^{n-1}$. A jump of $b^{n-1}$ clocks generates a
rotation group. The [last lap](../../lean/Classification/General/RadixLap.lean)
therefore contains a choice of $l$ terminal children attaining
any prescribed phase and satisfying $1\le l$, $2l+2\le b$.

## A common bound on the deficit

Two rows suffice to bound $y+s_b(y)$ for $0\le y\le X<b^2$.
With $p=\lfloor X/b\rfloor$ put
$$
 R_b(X)=\max(X+p+X\bmod b,\;bp+p+b-3).
$$
A fresh deficit at clock $t$ is bounded by a periodic ceiling $B_t$
provided $B_t\ge nb$ and
$$
 R_b(B_t)\le B_{t+1}+\lfloor b/2\rfloor+7+b-1-(t\bmod b).
$$
[The two-row estimate](../../lean/Classification/General/PreTrackRow.lean)
and [the variable-order ceiling](../../lean/Classification/General/PreTrackBand.lean)
give $nb\le B_t\le(n+6)b$ uniformly.

When $n=24$, use units of $b/256$. For $256X\le sb$,
$$
 256R_b(X)\le
 (256\lfloor s/256\rfloor+\max(256,2(s\bmod256)))b
       +256\lfloor s/256\rfloor.
$$
Rounding the additive error with $b\ge128$ gives two fixed
recurrences. Starting from $7424$, the first ten updates reach
$6181$. The ceiling $6272$ is invariant up to the last eighteen
clocks. Starting those clocks at $6272$, the last update gives
$7421\le7424$. Both short recurrences are checked by kernel
reduction. This replaces the separate length-$b$ scans for
$b=128,\ldots,256$.

When $n>24$, write $w=t\bmod b$. The first two bounds at $w=0,1$
are $nb+b$ and $nb+\lfloor b/2\rfloor+n$. Thereafter use
$$
 nb+\lfloor b/2\rfloor+2^j-j-1,\qquad j=\max(0,w+n-b-6).
$$
The increment rule for $2^j-j-1$ absorbs the doubled error.
The inequality $16\cdot2^{n-6}\le b$ keeps the error in one row
and permits the wrap to $w=0$.

## How a hit gives a lower bound

[CellBound.words](../../lean/Classification/General/RadixProject.lean)
takes a hit on a stabilized list, a coefficient $f\le b$ and
the two cell bounds of [MeshPassage](../comparison/MeshPassage.md).
It suffices to supply them for $h\ge n-1$ and starting heights at
most $(h+2)(b(h+3)+1)$. The upper bound is strictly less than
$2b^{h+1}$ and the deadline allowance above $b^{h+1}$ is
$(b-1)(h+1)+f$. The [projection](../../lean/Classification/General/PreFloorStage.lean)
retains these bounds under descent, with no bound on the original
order. The theorem assumes the two cell bounds.

For $6\le f$, $2f\le b+3$, $f+1\le a\le f+b$,
[PreTrack.bounded_of_step_le](../../lean/Classification/General/PreTrack.lean)
then bounds the deficit of a signed miss by a constant independent
of the terminal order. It suffices to give the correct phase and
a lower bound by the signed update on the active range. The
ordinary exact update is a special case.

## The adjacent price without an extra witness

Suppose two adjacent inverse-test groups fail. Their fast prices
refer to the next two rotation groups. Let $g$ be the second price
and suppose the first is $a+1\ge g+2$. The ordinary launch $x$
at the first price can be continued nonnegatively by the safety
hypothesis at that very price. The failed second group supplies
short words at $g$. Only the hit, cell and continuation estimates
of [LocalLine](../../lean/Classification/General/RadixTwoLists.lean)
are needed to obtain them.

Set $P=b^h$, $B=bP$. In cell $0\le q<b$ put
$$
 y_q(t)=x(qP+t+1)-qB,\qquad 0\le t\le P.
$$
Since $s_b(qP+t+1)\le q+s_b(t)+1$ for $t<P$, the
[translated path](../../lean/Classification/General/RadixShift.lean)
satisfies the lower step inequality at coefficient $a$ while
$-B\le y_q(t)<B$. Complementing the bottom $h+1$ digits
gives the signed update when $y_q(t)<0$. The initial phase
is shifted by $qP+1$, so it lies in the second group.

If there is no hit in this cell, the tracked deficit is bounded
independently of $h$. Following a hit, use the reverse estimate.
Either way [the next cell](../../lean/Classification/General/RadixShiftCell.lean)
starts with $2y_{q+1}(0)\ge-3(b-1)(h+1)$. After $j+1$ cells
this gives a lower bound at $(j+1)P+1$. One digit-sum bound
removes the extra clock and gives
$x((j+1)P)\ge jB$. This contradicts failure at the first price.
Consequently [the price drop](../../lean/Classification/General/RadixSlope.lean)
is at most one. The argument also covers the closing edge.
