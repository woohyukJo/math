# A single lower bound for failed passages on a cycle

The [Lean reduction](../../lean/Classification/General/PreRoute.lean) for
$128\le b\le256$ uses the pre-hold part of
[EntranceChain](EntranceChain.md). It gives a common location for a
last hold on a passing group. It also proves the narrow arrival
estimate at **every** step where that estimate is needed. These two
facts permit a simpler finite test. The [classification](LeanThrough256.md) follows by supplying the
last local comparison in Section 4 below.

## 1. Prices and the simpler table

Fix a nonzero cycle and its groups in doubling order. Write $d_i$ for
the certified floor on group $i$, $d=\min_i d_i$ and $C$ for the common
early coefficient. Define $a_i$ as the least of $C$ and all realized
unit-line prices on $i$. The peak bound below $d_i$ ensures $a_i\ge d_i$.
[The maximum admissible choice](../../lean/Classification/General/PreTransfer.lean)
enlarges the right entrance and preserves every previous placement.
If $a_i<C$, the line at $a_i$ is realized. No existence result is needed
when the cap is attained.

Let $L$ be the largest representative of the whole cycle below
$(b-1)/2$. Define $g_i$ by the corresponding minimum for speed $b$ with
cap $L+3$. The [barrier](../../lean/Classification/General/PreHigh.lean)
proves the fast passage test at every price at least $L+3$ for the
checked rows. In particular, a failing group has a genuine first
speed-$b$ line at a price at most $L+2$.

For each $i$ let $S_i$ be the list from the inverse test of
[BackwardPhases](BackwardPhases.md), using the group **preceding** $i$
for the phase at the last input. The new table retains the empty lists.
Every nonempty list becomes the singleton
$$
                  \{\lambda\},\qquad
       \lambda=\min\bigcup_i S_i.
$$
If the union is empty the choice of $\lambda$ is immaterial. The order
of the groups is unchanged. A candidate price $g_i$ only has to certify
that the singleton is present and $\lambda\le g_i$. The
[Lean checker](../../lean/Classification/General/PreInvCover.lean)
verifies this implication directly. It uses the last input and the
preceding $80b$ equations at a single price $g_i$ or $g_i+1$ throughout
the group. A list exceeding the storage limit remains possible.

The speed estimate on an actual failure remains valid at the lower
price. Two adjacent failures now satisfy $\lambda\le\lambda+1$.
The edge to block two is automatic because its label is $b$.
This removes the need to compare the actual first speeds of neighboring
groups. The [backward recursion](../../lean/Classification/General/Obstruction.lean)
can take longer to empty. The only changes in its first empty block are

| Base | Cycle representative | Previous $J$ | New $J$ |
|---:|---:|---:|---:|
| 154 | 57 | 6 | 8 |
| 222 | 3 | 9 | 10 |
| 222 | 55 | 6 | 9 |

## 2. Where the last hold occurs

Put $P=b^h$, $Q=P/b$, $R=Q/b$. Suppose the last hold in block $j\ge3$
is in the obstruction window and the incoming group $i$ passes.
Write its input clock as $t_*=qQ+\tau$ with $0\le\tau<Q$ and set
$A=C+j-q$. For sufficiently large $h$,
$$
              j\le q<b,\qquad d\le A\le C,\qquad
              (A-d+1)R<\tau<Q-R .
$$
The first two claims follow from the obstruction window. For the last,
the [two observations](../../lean/Classification/General/PreCuts.lean)
are at $qQ$ and $(q+1)Q-R$. At the first subtract $(q-1)Q$ in time and
$(g_i-A-1)Q$ in space. At the second subtract $qQ$ and $(g_i-A)Q$,
respectively. Both translations leave price $g_i$. The last positive
portion can start after the observation, in which case the fresh
entry bound suffices.

Write $J'$ for the spatial multiplier at the observation. A large
initial excess present at the translated origin would already have
hit $(b-J')Q$ by the fast passage test. A small or later excess
satisfies the [terminal alternative](../../lean/Classification/General/PreTerminal.lean)
at clock $Q$ or $Q-R$. Its high outcome would also be a hit since
$J'\ge5$. The remaining upper bound on the original height is
$(J'+2+3b/10)Q$. The [mass exclusion](../../lean/Classification/General/PreObserve.lean)
prevents reaching $P$ from there on either forbidden interval, including
the output of the last possible input. Only the final positive portion
is used. No uniqueness of the hold is assumed.

For the fast delay bound the [kernel calculation](../../lean/Classification/General/PreDelayChecked.lean)
uses 11,752 strict inequalities for $128\le b\le256$ and
$5(g_i-d)\le3b$. The weights are $(b-5)/b$ and $(12b-1)/(12b)$.
The [passage to arbitrary orders](../../lean/Classification/General/PreDelay.lean)
and the [stabilization of records](../../lean/Classification/General/PreTerminalStabilize.lean)
use only the price lower bounds. They do not require realization
at the cap.

## 3. Why the narrow arrival always suffices

Write $k=i+1$ cyclically. When $A\le a_k$, the
[initial part](../../lean/Classification/General/PreCell.lean) of the
post-hold positive portion has linear height at the next cut. Indeed,
remove $(A-d_k+1)R$ in time if that quantity is positive. The first
observation leaves enough room to do so, and the resulting price
is at most $d_k-1$. After the cut the price is $A-1\le a_k-1$.
The remaining time is at most $(b-1)Q$. If $a_k=d_k$ the linear peak
bound applies directly. Otherwise the
[narrow mass estimate](../../lean/Classification/General/PreNarrow.lean)
bounds the final height by $(a_k-d_k)Q$. A final positive portion
beginning after the cut starts at linear height and satisfies the
same estimate.

Consequently the right width $a_k-d_k$, with a linear error, is
sufficient. At $A>a_k$ the separate release condition gives a left
arrival. The [physical implication](../../lean/Classification/General/PreArrival.lean)
uses these two alternatives whenever the incoming group passes,
independently of whether $j$ is the highest block. In the notation of
[FiniteEntrance](FiniteEntrance.md) one can set $w=0$ at every timing
site with index at least three. The earlier widths stay unchanged.
This permits the common unit cap $C$ used in Section 1.

| Timing data for bases 11 through 256 | Original finite test | Lean reduction |
|---|---:|---:|
| Sites before identifying equal requests | 13,017 | 13,059 |
| Distinct single-weight tests | 4,389 | 4,210 |
| Subdivided tests | 9 | 9 |
| Cuts across the subdivided tests | 470 | 470 |
| Support tests outside the ordinary timing list | 244 | 0 |

All 702 distinct support requests now use the same weights already
checked for timing. The original [hand driver](verify_finite_entrance.py)
is preserved. The [Lean input generator](emit_obstructions.py)
changes the labels, caps and width choices before regenerating the
time tests. Equal requests are identified only after those changes.

## 4. Reduction to local comparisons

[The inner fast cell](../../lean/Classification/General/PreInnerFinite.lean)
now has an exit law for every odd part in this range. It uses the same
certified height and speed data. The chosen coefficient is
$\lfloor 3(b-1)/4\rfloor+5$. Its two weights are
$(13b-1)/(13b)$ and $(2b-11)/(2b)$. These inequalities are kernel
computations at the 129 radices, including both endpoints.

[Height selection](../../lean/Classification/General/SelectedEntrance.lean)
requires arbitrarily large comparison orders. This quantifier allows
the restricted sequence in [LastReset](../comparison/LastReset.md).
[The integer choice](../../lean/Classification/General/PreScale.lean)
supplies these orders before placement. Write $H$ for a comparison
order and $h$ for a candidate physical height. At the last negative
input before the next cut, put $w=(b-4)b^H+X$ for the signed depth
$X$. With $A=C+j-q$, the
[exact new height](../../lean/Classification/General/PreAffine.lean) is
$$
 (b-1)h+w+s_b(w)+A-\big((b-1)H+(b-4)+(b-4)b^H\big).
$$
Thus a bounded list of $w$ values gives a bounded list of translated
exceptional sets. The [common-height argument](../../lean/Classification/General/PreSelect.lean)
allows that list to depend on the comparison order.

The [combined statement](../../lean/Classification/Native/PreHold.lean)
`from_intervals` isolates the fast comparison for each row.
[The signed extraction](../../lean/Classification/General/PreExtractLaw.lean)
proves its hypothesis.

* **Next price.** On a failed fast passage, the first list either gives
  zero-lead hits on every preceding phase, or has one mark per tag,
  a hit and a mark other than a zero-lead hit. The latter two marks
  need not coincide. The [all-miss case](../../lean/Classification/General/PreMiss.lean)
  already forces passage. If the first list does not supply all the
  required zero leads, price $g_i+1$ supplies them on a failure.
  The [two-table reduction](LeanFastMesh.md) constructs the second
  list unless price $g_i+1$ gives those zero leads. It leaves the
  passage implication for two single-valued tables. The [ordinary merger](../../lean/Classification/General/PreFastMeet.lean) and the [propagation of successful launches](../../lean/Classification/General/PreFast.lean) reduce that implication to the affine family in `PreFast.Programs`.
  [Four complete words](LeanFastMesh.md) reduce this family to the
  common terminal value required by `PreFast.Four`. The
  [selection](../../lean/Classification/General/PreFamilyWindows.lean) must
  provide a late reset and agreement on a shorter signed comparison.
  [Record counting and interval packing](LeanRecordCounts.md) reduce
  this to signed agreement on the selected inner intervals.
  [Conversion to inverse equations](../../lean/Classification/General/PreZeroLaunch.lean)
  is proved.
* **Unit launches.** [The record and image argument](LeanImageNet.md)
  proves the sparse-start assertion at every realized first unit price
  $a_i$ and boost $m$ with $a_i+m<C$. The
  [lift](../../lean/Classification/General/PreUnitLift.lean) transfers
  success at arbitrarily large orders to the required endpoint estimates
  and joins the finitely many families.

The [final-image theorem](../../lean/Classification/General/PreOuter.lean)
is now proved. On the inner scale the [four short words](../../lean/Classification/General/PreFourthShort.lean)
use prices $g+3,g+2,g+1,g$. The last price lets us apply fast passage
on the incoming group. A bounded list at the second cut gives the
[inner image](../../lean/Classification/General/PreResetInnerLaw.lean).
On the longer scale the [last hit](../../lean/Classification/General/PreLongLaw.lean)
forces a return to the next power with a full cell to spare. The
[terminal trace](../../lean/Classification/General/PreOuterTrace.lean)
falls under the inner result. After this word the remaining updates
are ordinary. Their starting value determines all subsequent values.
The bound is uniform over the allowed physical heights in the strip.

## 5. Verification

From `generalization/all_bases/lean` run

```powershell
./check-general.ps1 -Threads 2
./check-prehold.ps1 -Refresh -Jobs 2
```

The first command checks the kernel proofs. The second combines
the finite inputs, including the inverse test. It audits the expected
dependence on `Lean.ofReduceBool`. The programs
[emit_requests.py](emit_requests.py) and
[emit_predelay.py](../comparison/emit_predelay.py) reproduce the
respective input tables. Only Lean inequalities are used as hypotheses
in the formalized arguments.
