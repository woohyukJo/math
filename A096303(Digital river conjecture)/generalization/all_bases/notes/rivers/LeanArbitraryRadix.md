# Arbitrary radices in Lean

The classification [through base 256](LeanThrough256.md) is a
separate result. This note records the steps that have no upper
bound on the radix.

## Current interface

[Classification.meetOfRemaining](../../lean/Classification/Native/FromLarge.lean)
combines the completed range with a named **hypothesis**,
[Radix.Remaining](../../lean/Classification/General/RadixRemaining.lean).
The hypothesis still has to be proved. It asks for local data on
each nonzero stable cycle for $b\ge257$ with nontrivial odd part.

The final input has no variable for a river start or for a drift.
[Changing the drift](../../lean/Classification/General/RadixDrifts.lean)
reuses the selected heights by constructing an auxiliary boundary
at drift zero with the same height and padding residue. This applies
to the comparison test, which is independent of the spatial boundary.

For each passing group [the two observations](../../lean/Classification/General/RadixLocate.lean)
place the hold strictly inside a leading clock cell. The remaining
[recovery estimate](../../lean/Classification/General/RadixRecover.lean)
therefore concerns the outgoing signed portion alone. It must hold
at a common set of admissible heights.

The permitted difference between the first speed price and the
peak floor is at most $3b/5$, or $17b/25$ from base 10000.
For the wider case the weight $1-1/(128b)$ gives every digit at
least $127/128$ of the maximum digit mass. The
[calibration](../../lean/Classification/General/RadixWideWeight.lean)
and [first-cell exclusion](../../lean/Classification/General/RadixWideCut.lean)
are uniform in $b$. The price and peak hypotheses themselves
are part of the open input.

## Stable phase cycles

Write $b-1=2^\alpha m$ with $m$ odd. After $\alpha$ simultaneous
steps, equal shifted residues give either the aligned zero case or
the negative of a nonzero stable residue. In the latter case the
[cycle construction](../../lean/Classification/General/RadixLift.lean)
rotates to the least representative and finds the least positive
return $\ell\le m$. No enumeration of cycles is needed. Distinct
phases within one period give distinct representatives.

Let $G=\gcd(\ell,b^\ell)$. The
[stabilization proof](../../lean/Classification/General/RadixGCD.lean)
gives $\gcd(\ell,b^h)=G$ as soon as $2^h>\ell$. Each strict increase
at least doubles the previous divisor. The resulting
[rotation groups](../../lean/Classification/General/RadixGroups.lean)
are exactly the index classes modulo $G$. From any one phase,
fewer than $\ell/G$ additions of $b^h$ suffice to reach any phase
of its group. The quotient $\ell/G$ is coprime to $b$.

## Physical placement

[The reduction](../../lean/Classification/General/RadixPlacement.lean)
has two alternatives. A common height on one prescribed progression
uses the unconditional finite bridge. A height selected by avoiding
finitely many translated exceptional sets uses the local exit law.
Both accept arbitrary nonnegative drifts and allow different arrival
times. The required path estimates at those placements remain
hypotheses above the finite range.

## Excluding a full circle

Fix $b\ge257$, put $D=b-1$, and let $L$ be the largest representative
below $D/2$. Index a charge $g_i$ by the representative tested for
a zero lead. Assume $6\le g_i\le L+2$, $g_i\le g_{i+1}+1$ and that
one of $a=g_i,g_i+1$ satisfies the [backward equations](../../lean/Classification/General/RadixBack.lean)
for $\lfloor b/2\rfloor-2$ steps at each index. The choice may
depend on the index. [Prices.impossible](../../lean/Classification/General/RadixRingClosed.lean)
rules this out, even without periodicity of the charges.

The [inverse walk](../../lean/Classification/General/RadixWalk.lean)
recovers a monotone integer with step size at most one. If no
representative is at most three, a shortest spacing between low
representatives and a minimal change of deficit at this spacing
[force a single low](../../lean/Classification/General/RadixRingMinimum.lean).
The walk would then have to rise past its upper bound. In the other
case the [small-start analysis](../../lean/Classification/General/RadixRingSplit.lean)
reduces to four pairs. The mixed pairs violate the charge inequality.
In the equal pairs the walk would have to decrease twice.
This proves the arithmetic obstruction in [CircularReturns](CircularReturns.md)
in the remaining base range. Obtaining the hypotheses from missed
physical entrances is a separate step.

## Shorter strings

[Run.Chain.blocked](../../lean/Classification/General/RadixRunStop.lean)
accepts three ways of excluding $N$ consecutive failed groups.
Each tested group needs the price bounds and an inverse on every
representative in that group. A unit drop bound is needed only
between adjacent groups that both pass the necessary tests.

* $N\ge G$ uses the full circle.
* For $D\le2^R$ and $D>60R^2$, put $K=\lfloor R/2\rfloor-1$.
  It suffices that $N\ge KR-K(K+1)/2+11R$. In a segment with no
  repeated representative the spacings cannot decrease. The
  [cost of a spacing](../../lean/Classification/General/RadixRunWeight.lean)
  falls by at least its length when the spacing is repeated.
  A small start leaves a [tail](../../lean/Classification/General/RadixRunTail.lean)
  of at most seven further runs of length $R$ in the bound.
* Given a lower bound on the price in every tested group, one may
  [intersect the intervals](../../lean/Classification/General/RadixRunRanges.lean)
  from the representatives and [scan](../../lean/Classification/General/RadixRunGreedy.lean)
  the least allowed price at each step. This proves soundness of
  the basic [WordEntrance](WordEntrance.md) test for any length.
  It does not assert that the scan succeeds on any specified range
  of bases.

## From signed holds to a meeting

A [site](../../lean/Classification/General/RadixClock.lean) records the
first entry time $t$, the trace up to a last signed hold and the
number $v$ of earlier holds in this block. With starting exponent
$k$, the pre-hold group has index $k+t+v+1$. The inverse test uses
$i=k+t+v$. If the next block has a unique hold and its entry
offset exceeds the small-arrival cutoff or equals it, then the
next index is exactly $i+1+b^h$. The last term disappears modulo
$G$ when $\ell<2^h$. Thus [Route.segment](../../lean/Classification/General/RadixRoute.lean)
reads a failed entrance as a consecutive string. Block 2 propagates
the missed entrance but is allowed every group. Only blocks 3
through $N+2$ contribute tests, in agreement with
[EntranceChain, Section 5](EntranceChain.md). The induction only
asks for a uniqueness estimate on strings which survive the tests.

[Radix.from_passages](../../lean/Classification/General/RadixPassage.lean)
combines this induction, both placement principles and the reduction
to stable cycles. It is conditional on the local passage estimates
at those placements and the arithmetic exclusion for the chosen
number of blocks.

Two inputs of the local test no longer require membership in a table.
[Top.fast](../../lean/Classification/General/RadixUpper.lean) proves the
fast passage bound in every group at every coefficient at least
$L+3$ for $b\ge128$. [Often.inverse](../../lean/Classification/General/RadixLaunch.lean)
extracts an arbitrarily long finite inverse from signed launches
with zero lead at unbounded orders. The phase of the last input
suffices, even when $D$ is even. The earlier rows use the same
[barrier](../../lean/Classification/General/PreHigh.lean) and
[suffix proof](../../lean/Classification/General/PreZeroLaunch.lean).

## What remains after the local reduction

[ComparisonInputs.classify](../../lean/Classification/General/RadixPaired.lean)
has no upper bound on $b$. For $b\ge257$ it asks for one set of
comparison data for each nonzero cycle of length at most $m$.
The input is independent of the actual starting values of the rivers.
The later sections give further reductions of these requirements.

| Input | Scope of the obligation |
|---|---|
| [Gate](../../lean/Classification/General/RadixGate.lean) | Subcritical peak bounds, the common early exit, simple width and price inequalities, and two timing exclusions for the terminal list and block 1. |
| [Price.Facts](../../lean/Classification/General/RadixFilter.lean) | A lower bound on the coefficient of every speed-$b$ line, zero-lead launches on one of the two lists at failed groups, and the one-step comparison with the preceding group. |
| [Run.Blocked](../../lean/Classification/General/RadixRunStop.lean) | Exclusion of $N$ successive misses, for instance by the three tests above. |
| [Delays](../../lean/Classification/General/RadixReady.lean) | The pre-hold delay for $2\le j\le N+1$ when a string of length $j-2$ survives. The empty string at $j=2$ imposes no restriction on the group. |
| [SelectedTests](../../lean/Classification/General/RadixPaired.lean) | A local comparison on two portions for $3\le j\le N+2$, at common admissible heights. |

The [price](../../lean/Classification/General/RadixPrice.lean) of an
inverse-test group is the first line coefficient of its successor,
truncated at the high barrier. Passing groups are assigned zero in
the arithmetic argument. This prevents a slope assumption between
groups that merely satisfy an inverse test.

The [ordinary portion](../../lean/Classification/General/RadixBefore.lean)
first hits the target at clock $T+1$. Its overshoot is exactly
the starting depth of the [signed portion](../../lean/Classification/General/RadixDepart.lean)
at clock $T$ in the next group. Thus the two portions in the local
test share both the clock and the reset value. The signed portion
need only be estimated through the end of this block.

The [late-hold estimate](../../lean/Classification/General/RadixLate.lean),
[uniqueness](../../lean/Classification/General/RadixFresh.lean),
[lower cutoff](../../lean/Classification/General/RadixForce.lean),
[final hold](../../lean/Classification/General/RadixFinalHold.lean)
and [capture window](../../lean/Classification/General/RadixCapture.lean)
are deductions from the listed inputs. They require no additional
row certificate. This reduction leaves the uniform construction of
the comparison inputs open.

## The two terminal tables

[PreTag.Tower](../../lean/Classification/General/PreTower.lean)
isolates the period, cancellation and the height at which the group
count is stable. The old rows use height 8. An
[arbitrary cycle](../../lean/Classification/General/RadixTower.lean)
can use its period as a sufficient height. The terminal projection
at order $k$ only needs rotation from order $k-1$ on, and the two
observations can start at any later order.

At the first fast line, assume a linear peak bound below $d$, the
price gap $5(f-d)\le3b$, $1\le f\le b$, $d\le f$ and the one-scale
delay. [The first alternative](../../lean/Classification/General/RadixMarks.lean)
gives either the required zero leads or a stabilized list with
one mark per tag, including at least one nonzero-lead mark or miss.
If sufficiently large launches stay nonnegative, failure of fast
passage forces a hit in this list. [Protection](../../lean/Classification/General/RadixProtect.lean)
follows, for example, from the early condition at this coefficient.
It is a separate requirement from the common early exit at $C$.

At the next coefficient, the coarse upper and signed lower
estimates give either the second set of zero leads or a
[single-valued table](../../lean/Classification/General/PreNext.lean).
The alternatives alone do not yet exclude a simultaneous pair
of single-valued tables.

## From two tables to a fast passage

[The transfer](../../lean/Classification/General/RadixTransfer.lean)
works with an arbitrary threshold for nonnegative continuation
from clocks 0, 1 and 2. A hit on the first list and the affine
family of [FixedFastTransfer](FixedFastTransfer.md) imply fast
passage. The second table gives an eventual merger of ordinary
small inputs under its signed lower estimate. Thus the
[two-list argument](../../lean/Classification/General/RadixTwoLists.lean)
reduces the zero-lead obligation to local estimates.

[Tracking at variable order](LeanVariableMesh.md) gives the signed
lower estimate from the two cell bounds and the first list's hit.
It also replaces the old base-by-base row scan.

## Common inner estimates for every $b\ge257$

The [local reduction](../../lean/Classification/General/RadixLocal.lean)
derives both inner estimates from the group bounds. A realized
line on the stable nonzero phases can be
[restricted to one rotation group](../../lean/Classification/General/RadixInnerRates.lean)
by fixing a recurrent residue while increasing the precision.
For slope exponent at most zero the required lower coefficient
is $2-(\lceil b/2\rceil+5)$, and for exponent one it is 2.

The [uniform numerical test](../../lean/Classification/General/RadixInnerUniform.lean)
uses
$$
 j=\lfloor3b/40\rfloor,\quad d=b-2j,\quad k=\lfloor4b/25\rfloor,
 \qquad z=1-\frac1{12b},\quad y=1-\frac1k .
$$
The [light-weight bound](../../lean/Classification/General/RadixInnerLight.lean)
uses $14j\ge b$. For the [second inequality](../../lean/Classification/General/RadixInnerTail.lean)
split the last $2j$ digits into two runs of length $j$.
Writing $A=\lfloor3(b-1)/4\rfloor+5$, the two factors satisfy
$y^j\le2/3$ and $y^{d-(A-1)}<3/5$. Their product in the
form $y^{d-(A-1)}(1+y^j)$ is strictly below one.
[Calibration](../../lean/Classification/General/RadixInnerStrong.lean)
uses a geometric sum of at least 35 in units of the first digit.
No cutoff search is needed.

These estimates supply the upper comparison at the second price
and the local exit law for selected heights. The lower comparison
and the adjacent-price inequality use the [same short words](LeanVariableMesh.md).
The unresolved requirements include the initial peak and speed
bounds, the common early condition, the cell estimate and the
first-line delay and safety, the affine family, and the delays and
selected-height estimates used in the physical blocks.

## A common scalar timing test

For the scalar alternative in [WordEntrance](WordEntrance.md), use
a common floor $D\le C$, a common speed lower bound $g$ and a run
length $N\ge1$. In this paragraph $D$ denotes a coefficient.
Set $\Delta=C-D$ and $U=\Delta+N+1$. Write $L_z=\sum_{j=0}^{b-1}z^j$.
[Timing.Window](../../lean/Classification/General/RadixTimingWindow.lean)
uses a rational $0<z<1$ and an integer $p\le b$ with
$$
 C+p\le g,\quad L_z z^\Delta\ge1,\quad L_z z^p\le1,\quad
 z^{-U}+z^{b-\Delta}<1+z^2 .
$$
The last test in Lean compares the masses of $U$ initial time cells
and of the spatial tail after $\Delta+2$ cells. Multiplying out
the geometric sums gives the displayed strict inequality.
There are also the order, margin and space conditions in the file.

At group $i$ let $s_i$ be the difference between the capped first
unit price and $D$. The right-hand width is $s_i+2$. The available
tail at offset $s_i$ [controls all smaller offsets](../../lean/Classification/General/RadixTimingOffset.lean)
after rescaling. [The line bound](../../lean/Classification/General/RadixTimingCharge.lean)
and one strict mass inequality give the timing tests for the list
and every block. [Refining the grid](../../lean/Classification/General/RadixTimingRoom.lean)
absorbs the two cubic allowances before applying the theorem on
realized lines. No table membership is assumed.

[Timing.Inputs.classify](../../lean/Classification/General/RadixTimingReduction.lean)
is a sufficient criterion. Supplying the common weight and remaining
dynamical estimates is a further obligation. The argument does not
require the scalar criterion on bases using other timing estimates.

[Discrete crossing estimates](LeanCrossing.md) give a second
timing principle, in which each group can use its own width.
[Crossing.Inputs.classify](../../lean/Classification/General/RadixCrossInputs.lean)
handles both schedules.
