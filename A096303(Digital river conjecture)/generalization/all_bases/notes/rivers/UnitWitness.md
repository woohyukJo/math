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
