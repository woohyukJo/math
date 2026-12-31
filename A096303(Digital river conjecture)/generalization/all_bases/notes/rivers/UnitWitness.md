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
