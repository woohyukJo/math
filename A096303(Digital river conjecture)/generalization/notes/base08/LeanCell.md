# The octal gate delay by a finite cell calculation

The [Lean theorem](../../classification/lean/Classification/OctalGateDelay.lean) establishes GateDelay for each of the two cycles. It gives a direct finite-height version of [EightGate](EightGate.md), Section 3, with a different entry allowance, a new treatment of skipped cells and no limiting argument.

Write $P=8^h$, $h\ge16$, $Q=P/8$, $c=a+1$ with $a=1,2$. Let $s=s_8$. A comparison has nonnegative values, obeys
$$
 x_{i+1}+s(i)\le x_i+s(x_i)+c,
$$
and has physical phase $q=i+1-x_i-c\bmod7$ doubling exactly. Its physical label is $(3,6,5)$ for $a=1$ or $(1,2,4)$ for $a=2$.

**Theorem.** Starting at any clock with height at most $8^{\lfloor h/2\rfloor}$, every such comparison stays below $P$ through time $Q+8^{h-8}$.

## 1. Charging the endpoints of a step

Use $r=5/6$, $L=\sum_{j=0}^7r^j$ and $w(x)=r^{s(x)}$. The proof in Lean multiplies all weights by $6^{7h}$. Spatial cells have width $B=4096$. A cell indexed by $A$ is good if
$$
 z+s(z)\le BA+s(A)+56\quad\text{for every }z<BA.
$$
The fee for passing it is $10^6 w(A)$. A step at clock $i$ contributes $5000w(i)$ to the cell of its input and $5000w(i)$ to the cell of its output. If it skips a good cell entirely, pay that cell's full fee as an additional charge.

Suppose $x<BA$ and the output is $y\ge B(A+1+k)$ for $k\ge0$. Goodness and the comparison give
$$
 s(A)\ge s(i)+64+4k.
$$
The inequalities $10^6 r^{64}\le10$ and $2r^4\le1$ then give $2^k10^6w(A)\le10w(i)$. Summing backwards from the last fully crossed cell, all additional charges together cost at most $20w(i)$. Hence a step costs at most $10020w(i)$. See [rate comparisons](../../classification/lean/Classification/OctalCellRate.lean) and [summation](../../classification/lean/Classification/OctalCellSum.lean).

## 2. Certifying the local fee

Consider a path inside a good cell with local height $x$, and let $i=64J+t$, $0\le t<64$. Put $b=c+s(A)-s(J)$, $v=b-s(t)$. The next local height is at most $x+s(x)+v$. The price of a half-step in cell units is at least
$$
 p(v)=\left\lfloor5000r^{c-v}\right\rfloor.
$$
An entry from below has offset at most $56+v$. If $v\ge33$ the entering half-step already pays the whole fee. Otherwise the entry is at most 88. For this first partial clock word we allow an arbitrary starting clock and a free height up to 88. We also drop the phase restriction on its upper comparison.

At subsequent clock boundaries use spatial bins of width 65 for $a=1$ and 33 for $a=2$. The [integer data](../../classification/lean/Classification/OctalCellData.lean) give a nondecreasing schedule of required credits for the bins. To verify a whole word start at the top of the bin rounded down to the prescribed residue. When adjacent credits agree one need only check the last such bin. The two schedules have 35 and 67 distinct credits below the full fee. The position update uses
$$
 G(x)=\max_{0\le z\le x,\ z\equiv x\bmod7}(z+s(z)).
$$
The partial first word instead takes the maximum over all $z\le x$. The kernel checks domination, monotonicity along the permitted progression and the correct output residue for the full word.

Only $-27\le b\le46$ need the trajectory test. Below that range the position cannot increase since there are four low digits. Above it every half-step pays the fee. For each tested word, add $2p(v)$ at an internal step. A crossing needs only $p(v)$ on that step. An upper comparison that exits before the actual path is safe, since at that point the credit already covers the full fee. If the comparison stays inside until the clock boundary, the credit must cover the new bin. Lean uses the complement identity $s(63-t)=14-s(t)$ to read the clock backwards from the number of unprocessed steps.

The [table proofs](../../classification/lean/Classification/OctalCellTables.lean), [word account](../../classification/lean/Classification/OctalCellAccount.lean), [word transitions](../../classification/lean/Classification/OctalCellLive.lean) and [step proof](../../classification/lean/Classification/OctalCellStep.lean) establish this implication. The checks include [partial words for label 3](../../classification/lean/Classification/OctalCellStart1.lean), [partial words for label 1](../../classification/lean/Classification/OctalCellStart2.lean), [full words for label 3](../../classification/lean/Classification/OctalCellFull1.lean) and [full words for label 1](../../classification/lean/Classification/OctalCellFull2.lean). The [independent generator](verify_octal_gate_cell.py) uses the forward clock and rational prices to reproduce all six packed witnesses.

## 3. At least 99 percent of the weight is good

Write $G_k$ for the sum of $w(A)$ over good indices $0\le A<8^k$. Every index below $8^4$ is good, by the eight-digit bound. To add a digit write $A=j8^k+x$. For inputs in the same copy, removing the prefix gives the previous goodness condition. For inputs before the copy, the digit sum is at most $7(k+5)$. Thus it suffices that $x\ge\max(0,k-3)$, because the distance into the copy is $4096x$. This proves
$$
 G_{k+1}\ge L\bigl(G_k-\max(0,k-3)\bigr).
$$
For $k\ge4$ it follows by induction that
$$
 100G_k\ge99L^k+100(2k-5).
$$
Indeed $L^4\ge300$ and $L(k-2)\ge2k-3$. See [preservation across copies](../../classification/lean/Classification/OctalCellGood.lean) and [the mass bound](../../classification/lean/Classification/OctalCellMass.lean).

## 4. The contradiction

Prepay all cells with $A<8^{h-8}$. Their combined cost is at most $10^6 L^{h-8}$, and every permitted initial height is below the end of this region. For each good cell maintain one of three alternatives. The current point lies below its start, the fee has been paid, or the path is inside the cell and satisfies the word account. This [invariant](../../classification/lean/Classification/OctalCellState.lean) handles re-entry and downward steps. At a hit of $P$ all good cells with $A<8^{h-4}$ must have been paid, including any skipped cells.

The [passage theorem](../../classification/lean/Classification/OctalCellPassage.lean) and [clock formula](../../classification/lean/Classification/OctalCellClock.lean) would therefore give
$$
 990000L^{h-4}
 \le 10^6 L^{h-8}+10020\left(L^{h-1}+r L^{h-8}\right).
$$
After division by $L^{h-4}$ the right side is less than 980474. Lean verifies the strict comparison by integer arithmetic.

Consequently the penultimate block needs only the input ranges specified by FirstTwo. The [remaining reduction](../../classification/lean/Classification/OctalGateDelay.lean) requires those ranges for the two physical labels separately. [LeanQuiet](LeanQuiet.md) reduces them to a repeat exclusion.
