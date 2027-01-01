# A unit line forces passage on every phase of its group

This gives a direct bridge between [one-phase loss](SinglePhaseLoss.md)
and [the wide endpoint estimate](WideDelay.md). It works with the
[finite-portion definition of a realized line](../../lean/Classification/General/LinePortion.lean).
There is no hypothesis of strict support or of an infinite trajectory.

Fix a marked group at coefficient $d=C-1\le1$ and put $D=b-1$.
We use its verified linear peak bound below $d$. At order $h$ call
phase $q$ **losing** if every portion at this coefficient and phase,
entering the clock interval $[0,b^h]$ at height at most $Dh$,
misses $b^h$ and ends at height at most $b^h/2$ if present at the
deadline. It suffices to test a portion up to its first hit or the deadline.

**Claim.** If a unit line is realized, there are arbitrarily large
orders at which no phase in the group is losing. In particular a single
losing phase at each sufficiently large order, chosen afresh at that
order, excludes the unit line.

## Proof

Write $R=b^n$ and $P=b^{n+1}$. A unit-slope witness of order $n+3$
at precision four gives an exact path with
$$
  |x(t)-t|\le 3b^{n-1}<R
  \quad\text{on}\quad [b^{n-1},b^{n+3}-b^{n-1}].
$$
Such orders $n$ can be taken arbitrarily large. Given any desired phase
in the group, choose $1\le m<b$ so that the phase after time $Y=mP$
equals the desired one modulo $D$. This uses only the [phase selection
lemma](../../lean/Classification/General/UnitTurn.lean). Indeed if $G$ is
the number of groups and $\ell$ the period, two checked multipliers
give $j b^8\equiv G$ and $u bG\equiv G\bmod\ell$. Induction gives
multipliers at every higher order. The two phase indices differ by a
multiple of $G$ modulo $\ell$. Use the representative in $[1,\ell]$
of a solution for $m$. The entire interval $[Y-R,Y+P]$ lies in the witness.

At time $Y-R$ the path is below $Y$. Up to time $Y$, each final
nonnegative excess over $Y$ starts with height $O_b(n)$ by the jump
bound. Removing $Y-R$ from the clock and $Y$ from the state changes
the coefficient to
$$
  d+s_b(Y)-s_b(Y-R)=d+1-D\le d-1.
$$
The time shift preserves the group and the witness keeps earlier
inputs below $Y+P$. The linear peak bound therefore gives
$x(t)\le Y+O_b(n)$ throughout this last interval.

Set $r=\lfloor n/2\rfloor$. For large $n$ the last error is below $b^r$.
During the last $b^r$ inputs, whenever $x(t)\ge Y$, its digit sum is
at most $m+Dr$. The clock digit sum is at least $m-1+D(n+1-r)$
by complementation. Thus the state decreases by at least one.
A jump from below $Y$ gives at most $Y+D(n+1)$ by the same clock bound.
Consequently the [height at the cut](../../lean/Classification/General/UnitTail.lean)
satisfies $x(Y)\le Y+D(n+1)$.

On $[Y,Y+P]$ the path stays within distance $R$ of the diagonal.
If it enters the region above $Y$ again, the input just below $Y$
has digit sum at most $m-1+D(n+1)$, while the clock digit sum is
at least $m$. Hence the same entry allowance applies. On each
nonnegative stretch subtract $Y$ from both coordinates up to a first
crossing of $Y+P$. The [loss condition](../../lean/Classification/General/UnitCell.lean)
on the chosen phase would forbid the crossing and force
$x(Y+P)\le Y+P/2$. This contradicts $x(Y+P)>Y+P-R$.

[The Lean proof](../../lean/Classification/General/UnitWitness.lean)
uses the estimates at one scale at a time. [Its application](../../lean/Classification/General/UnitCriterion.lean)
only needs the single losing phase in each of the 29 marked groups.
It does not certify that those losses actually occur.

## Propagation at large orders

There is also a converse to the quantifier change in the claim.
[The propagation theorem](../../lean/Classification/General/UnitPropagate.lean)
proves that above an existential threshold, a loss at a single order
forces a loss at every later order. Thus losses at arbitrarily large
orders suffice. In more detail, suppose phase $q$ loses at order $n$.
Choose a phase $p$ in the group with $2^{b^n}p\equiv q\bmod D$.
Write $P=b^n$ and $R=P/b$.

1. [Up to clock $P$](../../lean/Classification/General/UnitFirst.lean),
   the existing early bound forbids a hit of $P$ by $2R$. On a later
   nonnegative excess remove $2R$ from time and $P$ from space. The
   coefficient drops to $d-1$. The peak and final digit argument
   above gives $x(P)\le P+nD$ when present, and the path stays below
   $2P$ up to that clock.
2. [On the middle cell](../../lean/Classification/General/UnitAdvance.lean)
   remove $P$ from both coordinates. The local phase is $q$. Each
   fresh entry supplies excess at most $nD$. By hypothesis the path
   stays below $2P$ and $2x(2P)\le3P$ when present.
3. At the second cut the deficit is at least $P/2$. This dominates the
   cubic delay allowance. Apply [the large-gap estimate](../../lean/Classification/General/CutGap.lean)
   at $d$ with pivot $2P$ to get a peak of at most $2P+O_b(n)$ thereafter.
   A later original entry uses the same argument at its own starting time.

The threshold supplied by this proof is not numerically specified.
[The separate seed theorem](../../lean/Classification/General/LossCriterion.lean)
permits a varying entry allowance $F_n\ge nD$. To start at order seven
one must supply all the intervening transfer estimates as well as the
initial test. The large-order result alone does not do so.

## An explicit deadline from order seven

For $P=b^n$ and $R=P/b$, the [deadline theorem](../../lean/Classification/General/UnitDeadline.lean)
excludes a first hit of $P$ by clock $R+R/b$ for $n\ge7$ from height
at most $(b-1)\max(16,n+1)$. This applies to all the marked groups.
For 27 requests we use the existing [ordered certificates](../comparison/OrderedCharge.md).
For the other two, the full slope-$b$ request had required a space
block. The present weaker estimate only needs [two short tables](../../lean/Classification/General/UnitPrice.lean)
at $(b,x)=(43,14),(46,15)$. Both tables are checked by kernel reduction.

Write $z=(b-1)/b$, $L=\sum_{i=0}^{b-1}z^i$ and let $p$ be the
certified price parameter. In units of the mass of $R$ rows the start
mass is at most $L^{-2}$. The [extra clock cell](../../lean/Classification/General/UnitTravel.lean)
after $R$ has normalized mass at most $L^{-1}$ by removing $R$
from the clock and discarding one unit of discount. With $j=p-d$,
$A$ the adjusted shift bound, and $E=(Ab+4(A+1))/b^2$, the
[margin calculation](../../lean/Classification/General/UnitMargin.lean) uses
$$
 (1+2/b)z^j+E+4/b^2\le1.
$$
Since $L>b/2$ and the retained mass is strictly greater than $1-E$,
the initial mass and the entire time budget are insufficient. This
only controls the time of the first possible crossing.

## A numerical threshold for propagation

The earlier existential argument can be sharpened. For $n\ge17$ put
$w=\lfloor(n-17)/4\rfloor$, $e=7+w$ and $j=2e+1$. Use clock blocks of
length $B=b^j$. [Two size estimates](../../lean/Classification/General/UnitDepth.lean)
give $2b(n+1)B<P$ and a peak below $b^e$ for every coefficient below $d$
and initial excess at most $nD$. For the latter, use the six-digit
bounded-start bound for $w<18$ and the linear constant $2b^{21}$
otherwise. The [last $b^e$ inputs](../../lean/Classification/General/UnitWindow.lean)
of a complete local block restore the entering allowance by digit
complementation.

Above $P$, after the first deadline the clock prefixes in units
of $B$ have digit sum at least two. Above $2P$ the deficit at time
$2P$ precludes a crossing for $B$ inputs, after which those prefixes
have digit sum at least three. In either case the cost of removing
the spatial pivot and the clock prefix is at most $d-1$.
[The block induction](../../lean/Classification/General/UnitAcross.lean)
permits arbitrarily many fresh crossings. This proves both outside
interval estimates from order 17 on.

For $7\le n\le16$ take $B=b^4$, a restart allowance of $16D$ and a
boundary allowance of $17D$. The [short window](../../lean/Classification/General/UnitSeven.lean)
must give a peak below $b^7$ and return to the boundary allowance.
At cost at most $d-2D$ it must return to the restart allowance.
The last clock prefix before $P$ costs $(n-4)D$, enough for this stronger
conclusion. This leaves a common four-digit test and the order-seven seed.

[The window checker](../../lean/Classification/General/UnitCover.lean)
now verifies the former test on all 29 groups. It uses two-digit
cells, checking the reference comparison at every residue. The
remaining cells use the actual phase. The three arithmetic batches
use `native_decide`. [The combined theorem](../../lean/Classification/Native/UnitData.lean)
therefore depends on `Lean.ofReduceBool`. Its loss transfer holds
at every order from seven. The order-seven seed is a separate test.

## Verification of the order-seven seeds

For each marked group take the phase in [the input roster](../../lean/Classification/General/SeedInputs.lean).
The [alignment theorem](../../lean/Classification/General/SeedCover.lean)
checks its group and coefficient and the exact match with the previously
verified four-digit word. The argument uses $H=16D$, $V=17D$,
$Q=b^3$, $M=b^4$, and the reference coefficient $a_0$ of that word.

In base 108, phases 2 and 3 give direct upper comparisons at $d$
starting at clock zero. For the other 27 requests use two suffix
comparisons at $d$, beginning at $(d-a_0)b^2$ and at $Q$. Each admits
height $V$ at its starting boundary and restarts up to $H$. All later
$M$-blocks have a nonzero time prefix, so the coefficient upon removal
is at most $d-1$. [The resulting bound](../../lean/Classification/General/SeedLate.lean)
is strictly below $b^5$, independently of the final time.

Until the earlier suffix begins, retain the images of the largest
three admissible restart heights at each clock. Indeed, every restart
is below $b^2$ and the jump is at most $2D+1$. A fourth candidate
is at least $3D$ below the top and cannot leave the restart region.
[The exact scan](../../lean/Classification/General/SeedFront.lean)
also advances all previous heights above $H$, merging equal heights.
Once the suffix applies, new restarts and returns to $H$ are already
covered. At $Q$ every remaining value is either at most $V$ or the
single proposed survivor. In 26 cases the direct trace from that
survivor returns to the restart region within the five-digit bound.

In base 127 choose phase 3. The proposed survivor is $2\,030\,022$.
For clocks $qQ+i$ write the state as $(q-1)Q+z$. On $0\le z<3Q$
the high-digit changes are determined by
$$
  s(q-1)-s(q),\qquad s(q+1)-s(q).
$$
The middle spatial cell has zero change. Thus the input $z$ and these
two differences determine a complete local computation. The
[32 local maps](../../lean/Classification/General/SeedLong.lean)
are checked on all their inputs and [the chain](../../lean/Classification/General/LongCell.lean)
is checked for $1\le q\le Q$. At clock $Q^2+Q$ the state is at most
$Q^2+H$. On the last nonnegative excess subtract $Q^2$ from both
coordinates. A fresh crossing costs at most $6D+1$. The shifted
suffix comparison at $Q$ now gives the required bound.

[The combined result](../../lean/Classification/Native/SeedData.lean)
establishes the marked unit-line exclusions for all 29 groups. Large
finite checks use `native_decide`. For bases 11 through 127 the
remaining input to that intermediate result is `Starts`, the early exits.
[The combined proof](LeanThrough127.md) supplies it for all the rows.
