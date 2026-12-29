# The meeting criterion from base 257 through base 65535

**Status.** Hand proof candidate with integer certificates. The first pass is [WordEntrance](WordEntrance.md). All further parameters are generated from the same cycles. The two word comparisons apply to every cycle outside the short-period theorem. The finite tests concern comparison trajectories. The proof for arbitrarily large inputs uses the comparison theorems cited there. No Lean verification of this interval is claimed.

**Theorem.** Let $257\le b<65536$, let $m_0$ be the odd part of $b-1$, and put $T_e(x)=x+s_b(x)+e$ for any fixed integer $e\ge0$. For $x,y\ge0$ with $x+e,y+e>0$,
$$
 \boxed{\quad(\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
      \quad\Longleftrightarrow\quad
            (\exists h\ge0)\ x+e\equiv2^h(y+e)\pmod {m_0}.\quad}
$$
Necessity follows since $T_e(x)+e\equiv2(x+e)\pmod {m_0}$ and doubling is invertible. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label. In all other cases we prove the hypotheses of WordEntrance, or use [ShortPeriodBand](ShortPeriodBand.md) when $b\ge2048$ and the period is at most ten. The argument covers each orientation of the cycle.

## 1. Trading a time delay for a spatial allowance

Put $D=b-1$, $M=b^2$ and $B=b^3$. Use the phases $d_i$ on the negative stable lift and the two comparisons of [RowBarriers](RowBarriers.md). The upper comparison acts at cost $d_+-k$. In the lower comparison the same test at cost $d_-+J+k$ must bound a deficit on the decreasing clock and give a gain on the increasing clock. Here $Jb$ is the fixed delay and $KM$ is the deficit allowance. For the first pass $K=J-1$. For the additional cycles we can also take $K=J+1$.

The latter choice enlarges the ceiling of the lower comparison by two cells without changing its cost. Indeed the reverse coefficient in a real wait is $d_--1$. The spatial translation costs $K$, so after allowing the phase shift we need only
$$
                 d_--1+K+k\le d_-+J+k .
$$
To retain this saving for arbitrary large carries, [the peak lemma](RowBarriers.md) uses the nonzero clock prefix in each block except the last. On that last block we know the entire digit cost, with sum $DM$. It suffices to sum the remaining step bounds, since at these orders any residual deficit decreases rapidly after the carry.

The price of the larger ceiling is the signed prefix of RowBarriers. For each phase take the least admissible initial height above or equal to $-KM$. While below $-3D/2$ require the inputs at least $-B$ and use
$$
                    x'=A(x)+1-d_-+D-s_b(i).
$$
Require the height to reach $-3D/2$ or higher by $Jb$. This only tests the beginning of the same forward passage. For example the pairs $(b,d_0)=(258,1),(456,199)$ take $(J,K)=(3,4),(5,6)$, respectively. Both use the usual lower word with its two terminal intervals.

## 2. Generating the parameters

The [program](row_replay.c) receives the radix, least representative and exact period from [the first pass](verify_row_scan.py). The default speed estimate of WordEntrance is supplemented by the same estimate at each bin count $2^j<b/2$ with $4\le j\le10$. Use $g$ for the resulting lower bound and $N$ for the run length. Section 3 gives optional improvements to both.

For a trial shift budget $k$ the cost $d_+$ is proposed by bisection in $[k+1,\lfloor b/6\rfloor]$ using the upper word. Another bisection proposes $d_-$ subject to (2)–(3) of WordEntrance. For the delay try integers within six of the initial proposal from the width calculation of [RotationIteration](../comparison/RotationIteration.md). At each delay try the two allowances of Section 1, subject to the size checks. The longer allowance is tried only for $b\le1024$. Failure can lead to smaller shift budgets or shorter segments. The implementation specifies the trial order and the rounding at each step.

A proposal is used only after recomputing the cost inequalities, both full word tests and the required signed prefix. In particular, bisection does not require a monotonicity theorem for the numerical comparisons. The cover uses $k_+=k_-=k$. Each accepted pair supplies the common early exit at $C=1-d_-$ and
$$
                 2-d_+\le c_i\le C
$$
on every rotation orbit. The criterion of WordEntrance then proves coalescence on the whole label.

## 3. Additional bounds on the fast coefficient and on failures

For the remaining cycles we run the [ordered potential](../comparison/OrderedCharge.md) with the [automatic search](../comparison/verify_ordered_charge.c). Its output is used only after checking the height of every entry and **every** required edge of (2) there, using integer lower roundings to millionths for the right side. The conversion (3) there uses upper roundings in the power of $r=1-1/b$. This yields a second lower bound for each $g_i$. We use the larger of the two bounds.

When $N$ is smaller than the string length obtained in WordEntrance using this $g$, we additionally require the [inverse test](verify_radix_band.c) of [RadixBand, Section 4](RadixBand.md). It imposes (2) of [BackwardPhases](BackwardPhases.md) on each preceding representative at a common choice of $\gamma$ or $\gamma+1$ within the orbit. Retaining a candidate on overflow of a list of 64 entries can only weaken the test. The horizon is at most $80b$. The same greedy calculation as in WordEntrance is valid for these smaller sets of choices, selecting the least surviving value above the required lower bound. The driver requires the resulting sufficient length to be at most $N$.

These extra checks are used only for $257\le b\le1024$. On the inverse inputs $j\le80b<b^2$, $s_b(j)\le2D$, and each addition before inversion is below $4b$. The heights fit below $4b(80b+1)<\min(b^4,2^{31})$. The potential powers are stored in signed 64-bit integers, with at most eight radix lengths of negative exponents and scale $10^6$. Even the power before division on a rounding step is bounded by $10^6 b(1-1/b)^{-8b}$ times two. The signed prefix uses 64-bit heights in $[-B,B]$ and individual steps of magnitude below $6b$ before stopping.

## 4. Inventory and reproduction

| Radices | Nonzero cycles | By short period | By the first pass | Additional search |
|---|---:|---:|---:|---:|
| 257–2047 | 20,512 | 0 | 20,044 | 468 |
| 2048–4095 | 35,926 | 5,122 | 30,774 | 30 |
| 4096–8191 | 94,224 | 10,276 | 83,937 | 11 |
| 8192–16383 | 251,458 | 20,527 | 230,922 | 9 |
| 16384–32767 | 662,830 | 41,096 | 621,716 | 18 |
| 32768–65535 | 1,745,142 | 82,171 | 1,662,940 | 31 |
| **Total** | **2,810,092** | **159,192** | **2,650,333** | **567** |

The [driver](verify_matched_rows.py) takes all triples $(b,d_0,\ell)$ left by the first pass and checks that the additional search succeeds on exactly this set. Of these 567 cycles, 483 pass before Section 3. The 84 remaining cycles use ordered potentials. Of the 73 inverse calculations, 38 shorten the sufficient string length. In all, 228 of the 567 use $K=J+1$. The final tests use 59,171 sampled words per side. These counts describe the output. No file of individual prices is required.

Together with the independent enumeration in WordEntrance and the short-period argument, this proves the theorem. $\square$

Run the full calculation from this directory with Python 3.10 or later, assertions enabled and a C11 compiler.

```text
python -B verify_matched_rows.py --grid --jobs 12
```

For a subset of bands append `--band` followed by their indices from WordEntrance. Band 8 includes the entire first row. The default invocation without options tests scalar bounds only. With `--saved DIRECTORY` in place of `--grid`, the program checks the inventory of partitions saved with `verify_row_scan.py --grid --out DIRECTORY` and runs just the additional search. This shorter mode relies on the previous primary calculations. The [old price list](row_prices.txt) is retained for comparison.
