# Coalescence in the small bases

**Status.** [The Lean proof](LeanThrough127.md) establishes the classification in bases 2 through 127. The large arithmetic checks use `native_decide`. The signed and centered arguments below describe the mathematical inputs.

The [combined proof for bases 11 through 256](FiniteEntrance.md) uses these same input estimates through 127. Its common recursion carries the possible speed coefficients on the next groups.

Let $2\le b\le127$, let $s_b$ denote the sum of the base-$b$ digits, and write $b-1=2^\alpha m$ with $m$ odd. Fix any integer $e\ge0$ and set $T_e(n)=n+s_b(n)+e$.

**Theorem.** For $x,y\ge0$ with $x+e,y+e>0$,
$$
  (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
  (\exists k\ge0)\ x+e\equiv 2^k(y+e)\pmod m .
$$

## 1. A common argument

Reduction modulo $m$ proves necessity. For sufficiency use [ThroughTen](../../lean/Classification/ThroughTen.lean) up to base ten. At every other base use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle, which suffices for all inputs if $m=1$.

On any remaining cycle use its negative lift to the multiples of $2^\alpha$ modulo $D=b-1$. In a physical block with drift $P-Dh-a$, $P=b^h$, the depth $w$ corresponding to local position $(t+1)P-1-w$ follows
$$
                    w'=w+s_b(w)+a-s_b(t)
$$
on nonnegative inputs, until the output reaches $P$. This takes an extra step at the same clock and changes the normalized phase by doubling. On the intervals between these repetitions, matched clock and position prefixes leave the same comparison at a translated coefficient.

The proof brings both physical paths to a finite list of early passages in the same block, at arbitrarily large powers. The numbers of iterations are then adjusted by [FiniteBridge](FiniteBridge.md), which joins every member of the list. Three estimates suffice for this construction.

* A bound on peaks at low coefficients controls the possible time of the last repetition.
* A lower comparison gives passage at a common coefficient. At a consecutive set of rotations it may also specify where passage first becomes possible.
* A bound on the coefficient of the line of slope $b$ gives an upper bound on early progress via [BernoulliLines](../comparison/BernoulliLines.md). This limits which repetitions can obstruct entry to the last block.

The [entrance theorem](EntranceChain.md) gives the implication from these estimates to actual meetings. At a repeated clock the normalized phase advances to the next group. Reading successive blocks backwards forces a run of consecutive groups avoiding every certified entrance. The [generated comparison data](GeneratedCycles.md) rule out such a run on each label.

## 2. Exhaustion and verification

Multiplication by $2^\alpha$ identifies the doubling cycles modulo $m$ with those on the stable subgroup modulo $D$. It commutes with doubling and takes the least representative of a cycle to its least stable representative. Negation permutes these cycles. Enumerating the cycles in the two representations thus gives the same 400 nonzero cycles and 5,186 nonzero residues. The [driver](verify_generated_cycles.py) checks both enumerations and generates a proof for each group. This proves sufficiency over the entire interval. $\square$

Run the current proof from this directory with Python 3.10 or later, assertions enabled and a C11 compiler.

```text
python -B verify_generated_cycles.py --jobs 12
```

The driver derives the inputs to the two time exclusions of EntranceChain. A translation of the interior cell of a signed word handles all intermediate clock digits. In the [single-phase argument](SinglePhaseLoss.md) one finite loss moves around a group as the power grows. Both reductions apply to assertions about arbitrarily large starting points and every fixed nonnegative drift.

## 3. Earlier certificates

The following disjoint lists give an independent way of obtaining comparison bounds for the same entrance theorem. They are retained to reproduce the earlier calculations.

| Source | Nonzero cycles | Specific argument |
|---|---:|---|
| [FiveSteps](FiveSteps.md) | 25 | Equal certified thresholds with a speed gap of at least five |
| [OrbitWindows](OrbitWindows.md) | 356 | A certified group in every short rotation interval, allowing uncertain thresholds elsewhere |
| [NeighborFloors](NeighborFloors.md) | 3 | Separate bounds on the groups immediately before and after a repeated clock |
| [CenteredCells](CenteredCells.md) | 15 | Inverse images across a carry and the terminal step for alternating thresholds |
| [MissedCell](MissedCell.md) | 1 | A finite loss of one cell propagates to all larger orders, which excludes unit speed at the lower coefficient |

Run the [earlier inventory](verify_small_bases.py) with `python -B verify_small_bases.py`. Adding `--all --jobs 12` also replays its finite certificates.
