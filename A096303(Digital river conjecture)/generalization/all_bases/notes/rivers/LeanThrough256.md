# The Lean classification through base 256

Let $2\le b\le256$ and $e\ge0$ be integers. Let $s_b$ denote the
digit sum in base $b$ and put $T_e(x)=x+s_b(x)+e$. For all nonnegative
integers $x,y$ with $x+e>0$ and $y+e>0$, and $b-1=2^\alpha m$ with
$m$ odd, the Lean theorem
[Classification.meetThrough256](../../lean/Classification/Native/Through256.lean)
proves
$$
 \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 \exists k\ge0:\ 2^k(x+e)\equiv y+e\pmod m.
$$
The times $i$ and $j$ can differ. In the same file
`Classification.through256` gives the two-exponent criterion for
any factorization $b-1=2^\alpha m$. There is no remaining assumption
about an auxiliary trajectory, an asymptotic estimate or a certificate.

## Proof dependencies

The [previous classification](LeanThrough127.md) handles the first
range. On the other 742 nonzero cycles the
[common early exit](../../lean/Classification/Native/CommonExit.lean)
and [two timing observations](LeanPreHold.md) reduce the problem to
comparisons at the first unit and first fast coefficients.

* At the unit coefficient, the [local digit law](LeanLocalLaw.md)
  proves that nearby starts in one residue class usually meet.
  The [image bound](LeanImageNet.md) and the stable records supply
  successful launches for the permitted prefixes.
* At the fast coefficient, a [fixed mesh](LeanFastMesh.md) produces
  the next comparison table. The [record counts](LeanRecordCounts.md)
  give the two orders of a common comparison. The tests in
  [the price book](../../lean/Classification/General/PrePricesChecked.lean)
  and their coverage of the actual rows use kernel reduction.
* The [last inner comparison](../../lean/Classification/General/PreExtractLaw.lean)
  completes the choice of orders. The resulting height and timing
  bounds feed the common [entrance argument](EntranceChain.md).

## The inner comparison

On each admissible interval of inner orders, read six consecutive
words in the last $h^2$ signed inputs of the outer comparison.
A [five-digit prefix](../../lean/Classification/General/PreExtractPrefix.lean)
varies by $b(b-1)$ while its digit sum and its units digit remain
fixed. Its last digit is five, so subtracting $0,\ldots,5$ does not
borrow. Each choice gives the six prices $g+5,\ldots,g$ in order.
The [exact digit identities](../../lean/Classification/General/PreExtractMove.lean)
include the update on the reset boundary itself.

The two trajectories have the same prescribed terminal residue.
Cancellation on the stable orbit gives a common normalized parameter
for their six words. A meeting within any of the words fixes their
endpoint by [deterministic continuation](../../lean/Classification/General/PreExtractPair.lean).
If they never meet, every prefix has a failed word on at least one
trajectory, contradicting [the loss bound](../../lean/Classification/General/PreInsideJoint.lean).

## Verification and trust

From `generalization/all_bases/lean` run

```powershell
./check-general.ps1 -Threads 2
./check-prehold.ps1 -Refresh -Jobs 2
```

The first audit checks the general mathematical results for dependencies
on axioms outside `propext`, `Classical.choice` and `Quot.sound`.
The second script builds the finite inputs and audits both final
theorems. With the input aggregates already prepared, omit `-Refresh`.
The two final declarations also use `Lean.ofReduceBool` through
existing native arithmetic checks. The new price book and the proof
of the signed comparison do not add a native dependency. The theorem
for [bases up to ten](../../lean/Classification/ThroughTen.lean) is
separately available without native arithmetic.

This result leaves the nonzero cycles above base 256 outside the
proved finite range. The [zero-cycle result](../../../zero_cycle/notes/AlignedZero.md)
holds in every base.
