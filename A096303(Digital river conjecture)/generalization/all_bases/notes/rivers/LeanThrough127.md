# A Lean proof of the classification through base 127

For an integer base $2\le b\le127$, let $e\ge0$ be an integer, and put
$F(x)=x+s_b(x)+e$. For $x,y\ge0$ with $x+e,y+e>0$, the two
forward orbits meet if and only if $x+e$ and $y+e$ belong to the same
doubling cycle modulo the odd part of $b-1$. The times of the two
visits need not agree.

[Classification.through127](../../lean/Classification/Native/Through127.lean)
uses the two-exponent formulation in [Cycles](../../lean/Classification/Cycles.lean).
It allows any factorization $b-1=2^\alpha m$, since removing fewer powers
of two gives the same equivalence relation. For odd $m$,
`Classification.meetThrough127` gives the single-exponent formulation.
The [base-ten cutoff](../../lean/Classification/ThroughTen.lean)
and the [zero-cycle argument](../../../zero_cycle/notes/AlignedZero.md)
are independent of the large finite arithmetic checks.

## Where the early comparison enters

The [post-hold argument](../../lean/Classification/Native/SeedData.lean)
reduces bases 11 through 127 to early exits at specified prices.
Every one of the 400 nonzero cycles uses the same set of implications.
There are 1,278 group requests at the common price and 405 at a lower
price. The [request partition](../../lean/Classification/General/ExitPartition.lean)
checks the coverage in the kernel. A word may support several prices.

| Method | Common | Lower | Total |
|---|---:|---:|---:|
| Signed comparison | 1,263 | 400 | 1,663 |
| Centered comparison | 15 | 5 | 20 |

## Signed heights and unsigned deficits

Let $D=b-1$, $Q=b^3$, $M=b^4$, and $B=b^5$. In an aligned word
starting at $U$, write the lower height as $U+M-1-v$. Negative local
heights correspond to $v\ge M$. Throughout the word $v<B$, so the
same five-digit progression maximum is available even at negative
local heights.

For local clock $i$ put $u=M-1-i$. Let $F^+(v)$ be the largest
$w+s_b(w)$ with $0\le w\le v$ and $w\equiv v\bmod D$.
At reference coefficient $a$ the next deficit before clipping is
$F^+(v)-a-s_b(u)$. Clipping increases the deficit along its progression.
The [local inequalities](../../lean/Classification/General/WordStep.lean)
and [chain construction](../../lean/Classification/General/WordPath.lean)
show that the bound holds for all smaller admissible deficits.

The actual coefficient is $a+\eta$. While $x+\eta<U+M$ and the bound
is attached, put $w=U+M-1-x-\eta$. Then $w\le v$ and the residues
agree. The useful inequality is
$$
  s_b(U+i)+s_b(u)=s_b(U+M-1)
     \le s_b(x)+\eta+s_b(w).
$$
It follows from digit subadditivity and applies even if $x$ is below
the start of the block. [This comparison](../../lean/Classification/General/WordCompare.lean)
supplies one step of the actual lower bound.

There are three types of $Q$-cells. One interior test suffices at all
interior positions. Subtracting a multiple of $Q$ from both deficits
changes their digit sums equally. The
[translation proof](../../lean/Classification/General/WordTranslate.lean)
uses the verified sign of the middle cell to rule out a borrow.
The resulting 15,651 cells cover 13,228,536,000 input clocks.
[WordRepeat](../../lean/Classification/General/WordRepeat.lean)
constructs the path through the cut $b^h-Q$ without clipping the
endpoint there. The [final cell](ExitTerminal.md) then forces a hit.

## Recovery and the centered cases

If the translated position crosses a higher boundary before its
clock, the [leading differing digit](../../lean/Classification/General/WordPivot.lean)
selects a pivot. Any genuine loss has size at least $D$ by congruence.
This determines a [lower bound on the carry order](../../lean/Classification/General/WordLoss.lean)
and leaves enough time for recovery before the last cell.
[WordStay](../../lean/Classification/General/WordStay.lean) permits any
number of interruptions, with a strictly later attached clock after
each one.

The [reverse graphs](../../lean/Classification/Native/RevBlockData.lean)
give a uniform estimate for all large orders. The
[remaining intervals](../../lean/Classification/Native/RecoverData.lean)
use the same residue correction at all orders in a certified interval.
For the 20 [centered requests](../../lean/Classification/Native/CenterData.lean)
the inverse comparison retains gaps in the possible heights.
Both branches use the same recovery guarantee. The common clock
cutoff is $I=B+b+1$. Bounds on the entry height and on the order
can depend on the group.

## Reproduction and trust

Use the integrated Lean 4.19.0 project in `generalization/all_bases/lean`.
The [kernel audit](../../lean/check-general.ps1) checks the selected
general lemmas independently of the arithmetic batches.
The [classification audit](../../lean/check-through127.ps1) verifies
the two final declarations and their dependencies.

```powershell
./check-general.ps1 -Threads 2
./check-through127.ps1 -Refresh -Jobs 2
```

On a checkout with the numerical inputs already built, omit
`-Refresh` for the final assembly. The refresh path uses cached results
only when their input and output fingerprints agree. The search code
provides candidates. The large finite tests are performed by Lean with
`native_decide`, so the final declarations depend on
`Lean.ofReduceBool` in addition to the standard logical axioms.
The result concerns the specified finite range of bases, with no
upper bound on the starting points, drift or number of iterations.
