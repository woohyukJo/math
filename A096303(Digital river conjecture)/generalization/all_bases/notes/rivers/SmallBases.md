# Coalescence in the small bases

**Status.** Hand proof candidate with finite integer and rational certificates for bases 11 through 127. The combined theorem through base 10 is formalized in Lean. The argument below for higher bases has not been formalized.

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

The proof brings both physical paths to a finite list of early passages in the same block, at arbitrarily large powers. The numbers of iterations are then adjusted by [PhaseBridge](PhaseBridge.md), which joins every member of the list. Three estimates suffice for this construction.

* A bound on peaks at low coefficients controls the possible time of the last repetition.
* A lower comparison gives passage at a common coefficient. At a consecutive set of rotations it may also specify where passage first becomes possible.
* A bound on the coefficient of the line of slope $b$ gives an upper bound on early progress via [BernoulliLines](../comparison/BernoulliLines.md). This limits which repetitions can obstruct entry to the last block.

The [entrance theorem](EntranceChain.md) gives the same implication from the comparison data for all 400 labels. A repetition moves the path to the next group, so the coefficient available after it determines how large an incoming interval the preceding block can accept. The [chain test](verify_entrance_chain.py) checks this cyclic condition and the required bounds on the clock. The following five lists supply the input data. Heights of physical starts and the size of the fixed drift are unrestricted in every list.

| Source | Nonzero cycles | Specific argument |
|---|---:|---|
| [FiveSteps](FiveSteps.md) | 25 | Equal certified thresholds with a speed gap of at least five |
| [OrbitWindows](OrbitWindows.md) | 356 | A certified group in every short rotation interval, allowing uncertain thresholds elsewhere |
| [NeighborFloors](NeighborFloors.md) | 3 | Separate bounds on the groups immediately before and after a repeated clock |
| [CenteredCells](CenteredCells.md) | 15 | Inverse images across a carry and the terminal step for alternating thresholds |
| [MissedCell](MissedCell.md) | 1 | A finite loss of one cell propagates to all larger orders, which excludes unit speed at the lower coefficient |

## 2. Exhaustion and verification

Multiplication by $2^\alpha$ identifies the doubling cycles modulo $m$ with those on the stable subgroup modulo $D$. It commutes with doubling and takes the least representative of a cycle to its least stable representative. Negation permutes these cycles. Thus it suffices to enumerate the cycles on $1,\ldots,m-1$ in each base and use the representatives multiplied by $2^\alpha$ as the keys of the five lists.

[The inventory](verify_small_bases.py) enumerates 400 cycles containing 5,186 nonzero residues in total. Every key occurs once. The five results therefore exhaust the stated range. $\square$

Run the inventory from this directory with Python 3.10 or later and assertions enabled. The second command also runs the certificate checks with a C11 compiler. The worker count can be reduced.

```text
python -B verify_small_bases.py
python -B verify_small_bases.py --all --jobs 12
```

These numerical tests concern finite comparison words, image sets, and inequalities. The proofs in the cited notes pass from those tests to trajectories of arbitrary length.
