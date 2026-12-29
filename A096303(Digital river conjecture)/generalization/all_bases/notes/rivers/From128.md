# Coalescence of digital rivers in every integer base from 128

**Status.** A hand proof candidate with finite integer and rational certificates. The result below has not been formalized in Lean. The three linked proofs supply the disjoint ranges of the sufficiency argument.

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

For sufficiency the zero cycle is covered at every base by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). This includes all starts when $m=1$. On a nonzero cycle take the unique lift to multiples of $2^\alpha$ modulo $b-1$ and negate it for the auxiliary comparisons. The three cases below all use this sign convention.

| Base | Sufficiency on every nonzero cycle |
|---|---|
| $128\le b\le256$ | [FullBand](FullBand.md) completes [RadixBand](RadixBand.md) with the twelve exceptional cycles, giving all 742 cycles. |
| $257\le b<65536$ | [MatchedRows](MatchedRows.md) verifies every one of the 2,810,092 cycles in this interval. |
| $65536\le b$ | [LightLaunch](LightLaunch.md) deals with the next two dyadic intervals and invokes [ThreeLevels](ThreeLevels.md) from $2^{18}$, with its unbounded tail. |

These cases exhaust the asserted bases. Each gives coalescence on the given label for the fixed $e$ and arbitrary permitted starts. $\square$

## 2. What the middle interval checks

The two word comparisons in [RowBarriers](RowBarriers.md) serve different purposes. The upper comparison bounds excursions from arbitrary entry heights by a linear function of the entry bound. The other comparison limits a deficit immediately before a carry and supplies the launch after it. At the end of the reverse comparison it suffices to recover a nonnegative relative position. The forward comparison needs an entire spatial cell of progress at an earlier interval. This distinction permits separate terminal tests.

A third estimate bounds the first coefficient permitting speed $b$. [WordEntrance](WordEntrance.md) uses its separation from the slower coefficients to limit the time available for an early crossing. Arithmetic on the ordered phases excludes a consecutive run of failures of the required length. The resulting meeting theorem applies at arbitrarily high orders. None of the finite tests infer coalescence by following physical rivers to a numerical cutoff.

Of the middle interval's nonzero cycles, 159,192 use [ShortPeriodBand](ShortPeriodBand.md). The first search gives word certificates for 2,650,333. The [same comparison with a flexible spatial allowance](MatchedRows.md) covers all 567 remaining cycles. The checker independently counts cycles using Euler's totient and the order of two. It generates the comparison parameters without a list of prices.

## 3. Verification and scope

In this directory use Python with assertions enabled and a C11 compiler. The following command regenerates the split of the middle interval and checks the additional certificates. The number of workers can be reduced.

```text
python -B verify_matched_rows.py --grid --jobs 12
```

Without options only scalar bounds are checked. For the other two ranges follow [FullBand, Section 7](FullBand.md) and the [reproduction paragraph of LightLaunch](LightLaunch.md), including the checks in their cited earlier results.

The starting base 128 is the lower endpoint of this combination of proofs. It has no conjectured significance for the dynamics. For smaller bases see the [research overview](../../../README.md).
