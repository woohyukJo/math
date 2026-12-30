# Coalescence of digital rivers in every integer base from 128

**Status.** A hand proof candidate with finite integer and rational certificates. The result below has not been formalized in Lean. The three ranges supply comparison estimates for a single entrance theorem.

Let $b\ge128$, let $s_b(x)$ be the sum of the digits of $x$ in base $b$, and write
$$
         b-1=2^\alpha m,\qquad m\ \text{odd}.
$$
For any fixed nonnegative integer $e$, use the map $T_e(x)=x+s_b(x)+e$ on the nonnegative integers with $x+e>0$.

**Theorem.** Two permitted starts $x,y$ meet if and only if their shifted residues lie on the same doubling cycle modulo $m$. Explicitly,
$$
 \boxed{\qquad
       (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       (\exists t\ge0)\ x+e\equiv 2^t(y+e)\pmod m .
       \qquad}
$$
The two iteration counts can differ. There is no upper bound on either initial height or on the fixed drift in this statement.

## 1. Proof

Because $s_b(x)\equiv x\bmod (b-1)$, each step doubles the shifted residue. Removing the power of two from $b-1$ makes doubling invertible. Cancelling the smaller iteration count modulo $m$ therefore proves necessity, with an inverse power replaced by a nonnegative power on the finite cycle.

For sufficiency the zero cycle is covered at every base by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). This includes all starts when $m=1$. On a nonzero cycle take the unique lift to multiples of $2^\alpha$ modulo $b-1$ and negate it for the auxiliary comparisons. Use [EntranceChain, Section 5](EntranceChain.md). If the paths fail to meet, one must miss a common finite list at the selected placement. Reading backwards from its last blocks forces a string of consecutive failures at the first coefficient of speed $b$. The key fact is that the last repetition of the clock in each relevant block is its only repetition. After it, the group advances by exactly one. This is the induction in Section 3 of the entrance theorem.

## 2. Supplying the estimates

The input consists of a common early exit, bounds for peak growth and speed, and exclusions of hits by specified clocks. Arithmetic on the phases then excludes the necessary failure string.

| Range | Comparison estimates |
|---|---|
| $128\le b\le256$ | [SuffixEntrance](SuffixEntrance.md) tests 742 nonzero cycles. Only groups that can begin the remaining string need the corresponding time exclusion. The comparison uses one weight per test. |
| $257\le b<2^{18}$ | [MovingRows](MovingRows.md) treats all 19,550,118 nonzero cycles with the same tests for every period. The comparison can use a continuous profile or two discrete words. The [width formula](AutomaticWeight.md) computes the admissible weight from two affine bounds. |
| $b\ge2^{18}$ | [BandEntrance](BandEntrance.md) covers $2^{18}\le b<2^{23}$ by one comparison calculation. For $2^{23}\le b<2^{27}$ use [MiddleDepth](MiddleDepth.md) with [LongPeriods](../comparison/LongPeriods.md) at the same clock $b^4$. From $2^{27}$, [CommonDepth](CommonDepth.md) gives a single analytic choice of depth for all larger bases. |

The ranges are consecutive. They give coalescence on the prescribed cycle for arbitrary allowed starts and the given fixed drift. $\square$

## 3. Verification and scope

Run the following in this directory with assertions enabled, Python 3.10 or later and a C11 compiler.

```text
python -B verify_suffix_entrance.py
python -B verify_matched_rows.py --all-periods --grid --jobs 12
python -B ../comparison/verify_interval_band.py --grid --jobs 11
python -B verify_middle_depth.py
python -B ../comparison/verify_long_periods.py --grid --jobs 10
```

The first command computes the comparison data and checks all relevant strings. The second generates the cycles, checks their number independently and verifies the comparisons over the middle interval. The third scans the reduced denominators in [BandScan](../comparison/BandScan.md). Its upper interval $2^{22}\le b<2^{23}$ can be run separately with `--upper` and needs no ordered phase lists. The fourth checks the common clock for periods up to $b/40$ in the next range. The fifth uses the same clock for longer periods. The proof of arbitrarily high carries and physical placements is in the hand argument. From $2^{27}$ follow the [two checks in CommonDepth](CommonDepth.md).

The earlier division at $2^{16}$ can be reproduced separately with [MatchedRows](MatchedRows.md) and [LightLaunch](LightLaunch.md). The earlier treatment of the first interval is [FullBand](FullBand.md). For smaller bases see [SmallBases](SmallBases.md).
