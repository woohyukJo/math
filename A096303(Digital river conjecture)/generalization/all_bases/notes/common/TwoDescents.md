# Two descents and one choice of drift in bases six and ten

For $T_e(x)=x+s_b(x)+e$, $x,e\ge0$, $x+e>0$, write $R_b(e)$ for the number of meeting classes. We give a second proof of
$$
 2\le R_6(e)\le3,\qquad 3\le R_{10}(e)\le5
$$
for every fixed shift, including the full decimal class on shifted residues 3 and 6 modulo 9.

The new proof avoids the starting cases for the long signed recurrences. It does **not** eliminate the short arithmetic comparisons used to control the increasing clocks. Its replacement for the signed starting cases is an existence theorem for the choice of a single drift. The earlier proofs remain useful for specifying particular drifts without a density argument.

## 1. Which estimates are needed?

Use the alternating case of [MovableClock](MovableClock.md) and the notation there. In each line $A$ is the set of physical phases retained after the sorting intervals, $B=2A$ and $m=b-1$. The entries in the last two columns are the actual chart phases used for the respective exit estimates.

| Base | $q$ | $c$ | $A$ | $B$ | $-A$ at $c$ | $-B$ at $c+1$ |
|---:|---:|---:|---|---|---|---|
|6|1|1|$1,4$|$2,3$|$1,4$|$2,3$|
|10|1|0|$3$|$6$|$6$|$3$|
|10|2|2|$2,5,8$|$1,4,7$|$1,4,7$|$2,5,8$|

All three phase partitions are preserved by the required rotations: the number of steps in each reset is even at large exponents. The third line uses only the clock advancing by two; the ordinary-clock reduction for the decimal units can be omitted.

### Base six

Use [SixExit](../../../base06/notes/SixExit.md) for both exit statements. At coefficient one in phases $1,4$, inputs at index 1 have residue 3 or 4 modulo 5, hence are checkpoints. At coefficient two all nonnegative inputs at 0 and 1 already satisfy the required inequality $v\ge i-1$. At index 2 a sufficiently large entry works in either case. The lag and peak estimates are those of [SixForward](../../../base06/notes/SixForward.md). For the translated lag check the entry size is at most $5n-1$, within its floor $5n$.

### Decimal residues 3 and 6

Use [DecimalExit](../../../base10/notes/DecimalExit.md) at coefficient zero and the extended starting clocks of [DecimalDiagonal](../../../base10/notes/DecimalDiagonal.md). As checkpoints take $v\ge i+1$ on inputs with $i\bmod10\in\{0,1,2\}$. At $i=0,1$ the least possible values in phase 6 are 7 and 5. At $i=2$ a large entry suffices. The coefficient-one exit in phase 3 follows from DecimalDiagonal, since a phase-3 value at index 1 is at least 7. [DecimalForward](../../../base10/notes/DecimalForward.md) supplies all the required bounds including late entry.

To check lag at coefficient zero put $j=i+1$. Since $s(i+1)\le s(i)+1$, the comparison has upper coefficient one and phase 3 on this shifted clock. In the absence of checkpoints it has $v<j$ at inputs $j\equiv2\bmod10$. Entries of at most $9n-2$ qualify for [DecimalLag](../../../base10/notes/DecimalLag.md), giving a bound $10^n/5$ at $i=10^n-1$. The last step cannot raise this bound since $s(10^n-1)=9n$. A new entry on the last step also satisfies the bound for large $n$.

### Decimal units

Use [StrideExit](../../../base10/notes/StrideExit.md) at coefficient two and [StrideThree](../../../base10/notes/StrideThree.md) at coefficient three. The latter note checks the early-entry clauses of both, including the subdiagonal value 1 at the second clock input of the coefficient-two comparison. The lag check uses the last digits $0,2,4$ of the even clock. The entry ceiling $9n$ and the growth estimates are covered by [StrideForward](../../../base10/notes/StrideForward.md).

## 2. How the starting calculations disappear

In each case use the exponents $h=b^k$, $k=b^l$ with $l$ tending to infinity. The last interval in MovableClock has signed constant $2D-2q-c$, respectively $7,16,12$ in the order of the table. By [TerminalOffsets](TerminalOffsets.md), two successive descents put all the offsets in
$$
 D(h+k)+[0,Dl+o(l)].
$$
The shifted residues lie in $A$. The common high part is a multiple of $b^l$ and the width is much less than $b^l$. The new drift is allowed to vary in an interval $[J,2J)$ with $J$ comparable to $b^h$, in one prescribed residue modulo $D$. For all large $l$ the translated-interval conclusion of [RandomDrift](../rivers/RandomDrift.md) applies because $\log\log J$ is comparable to $k=b^l$. This one choice merges all congruent offsets. There is no appeal to a limiting path with infinitely many successive choices of drift.

In base six this leaves the two phases $1,4$. On the decimal label of length two it leaves a single phase. On the decimal unit label it leaves three. The [zero label](../../../zero_cycle/notes/AlignedZero.md) is one class in each base. Different labels cannot intersect because shifted residues double at every update. These facts give the displayed bounds.

Section 7 of MovableClock also gives the three decimal meetings with one extra step, for a suitable new choice of $X$ with $9\mid X+e$. They join $X+1$ to $X+2$, $X+4$ to $X+8$, and $X+7$ to $X+5$. In particular this recovers the same pattern as [DecimalPairs](../../../legacy/base10/DecimalPairs.md), on a different sequence of intervals.

## 3. Proof dependencies

The common part of this route uses the reverse estimate in [FiniteExit](FiniteExit.md), the two localizations, and the digit and carry arguments in [TriangularDigits](../rivers/TriangularDigits.md), [LowDigits](../rivers/LowDigits.md), [CarryProcess](../rivers/CarryProcess.md) and [LocalMeeting](../rivers/LocalMeeting.md). Only the congruent-pair coupling of the last note is used in the drift argument. The zero-label result and the increasing-clock estimates listed in Section 1 are separate inputs.

Consequently one can omit the signed starting calculations from [SixSigned](../../../base06/notes/SixSigned.md), [DecimalSeed](../../../base10/notes/DecimalSeed.md), [UnitSeed](../../../legacy/base10/UnitSeed.md) and [StrideSeed](../../../legacy/base10/StrideSeed.md), including their intermediate fixed-gap arguments. This change removes those calculations from the proofs of the class bounds. It gives neither an explicit small drift for each scale nor a meeting of the last two base-six or last three decimal representatives.
