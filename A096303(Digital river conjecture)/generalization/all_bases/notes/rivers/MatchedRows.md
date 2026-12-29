# The meeting criterion from base 257 through base 65535

**Status.** Hand proof candidate with integer certificates. The first pass is [WordEntrance](WordEntrance.md). Here we prove the result for the cases left by that pass. The finite tests concern comparison trajectories. The proof for arbitrarily large inputs uses the comparison theorems cited there. No Lean verification of this interval is claimed.

**Theorem.** Let $257\le b<65536$, let $m_0$ be the odd part of $b-1$, and put $T_e(x)=x+s_b(x)+e$ for any fixed integer $e\ge0$. For $x,y\ge0$ with $x+e,y+e>0$,
$$
 \boxed{\quad(\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
      \quad\Longleftrightarrow\quad
            (\exists h\ge0)\ x+e\equiv2^h(y+e)\pmod {m_0}.\quad}
$$
Necessity follows since $T_e(x)+e\equiv2(x+e)\pmod {m_0}$ and doubling is invertible. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label. In all other cases we prove the hypotheses of WordEntrance, or use [ShortPeriodBand](ShortPeriodBand.md) when $b\ge2048$ and the period is at most ten. The argument covers each orientation of the cycle.

## 1. Individual parameters

Use $D=b-1$, $M=b^2$ and $B=b^3$. Take the phases $d_i$ in doubling order on the negative stable lift. [The data](row_prices.txt) have one line for each remaining radix and cycle, in the following order.
$$
   b,\ d_0,\ \ell,\ g,\ N,\ d_+,\ d_-,\ k_+,\ k_-,\ K,\ v,\ T,\ R,\ p,\ m .
$$
Here $d_0$ is the least positive phase, and $\ell$ the exact period. The speed bound $g$, run length $N$ and costs $d_\pm$ enter (2)–(3) of WordEntrance. The shift budgets $k_\pm$ and lag $K$ are as in [RowBarriers](RowBarriers.md). The implementation checks individual words with segments of at most $2^v$ steps. A final pair $p,m$ supplies an optional stronger speed estimate. Zeros in the column $K$ specify the alternate lower test of Section 2 below.

[The replay](row_replay.c) requires the upper word for every record. When $K>0$ it checks the lower word too, using $T=R=0$. The default moving estimate for $g$ is supplemented by the same bound at each bin count $2^j<b/2$ with $4\le j\le10$. The initial search used the fact that a difficult rotation can require a larger cost than the first phase. Whenever a trial failed we could adjust the price at that rotation. Only the final common parameters are used in the proof. In particular no monotonicity of the implementation as a function of the cost is required.

## 2. Separate reverse and forward tests

For two short phase lists we use the following variant of RowBarriers. It removes the need to choose a common whole number of spatial cells for the deficit and the forward clipping level. All the quantities in the table are integers.
$$
\begin{array}{rrrrrrrrrr}
 b&d_0&\ell&g&N&d_+&d_-&T&R&C\\ \hline
 258&1&16&71&3&6&-4&171967&151385&5\\
 456&199&12&103&10&9&0&1097515&1063847&1
\end{array}
$$
Use $C=1-d_-$ and test every rotation separately without shifting the clock. Let $s=s_b$. The reverse update at cost $c$ is
$$
           w'=w+s(w)+c-s(u),\qquad w-u+c+1\equiv-d_i\pmod D,
                         \quad u=M-1,\ldots,0 .
$$
Start at the largest admissible $w\le T$. At every input allow a restart up to $M$ on that progression. Require all inputs and outputs below $B-D$ and use the two terminal conditions
$$
             w_{\rm end}\le T-D\quad(c=d_-),\qquad
             w_{\rm end}\le R-1\quad(c=d_--1).                 \tag{1}
$$
Here $M\le T<B-D$ and $M<R<B$.

The first test works also at any lower coefficient $d_--\eta$. For $\kappa=\eta\bmod D$, an actual height is bounded by the test height plus $\kappa$. This holds at every fresh entry up to $M$ and every incoming height at most $T$ by the residue, and is preserved since $s(w+\kappa)\le s(w)+\kappa$ and $\eta\ge\kappa$. Monotonicity on the progression is used only below $B$, where adding $D$ makes at most two carries. Thus each decreasing block, after removal of the clock prefix, stays below $B$ and returns to at most $T$. This is all that is needed in the induction of RowBarriers, Section 4, for reverse entries below $b^v$, $v\ge3$. For the actual wait before a carry, the last decreasing block has coefficient exactly $d_--1$. The second test therefore bounds the remaining deficit by $R$ when $H_0\le M$ in that section. It includes a fresh entry within this last block. A fresh deficit at the matched clock itself is at most $M+1\le R$. For $H_0>M$ use the recovery within $3b$ clocks already proved there.

For the two forward tests use $S$ and $A$ of RowBarriers, with progression $x-i-d_-\equiv d_i\bmod D$ and clock $0\le i<M$. A start at a lower bound is rounded **up** on this progression. Stop successfully on reaching $B$.

1. Start at $-R$. Through clock $3b$ clip above at zero on the progression, so that delayed nonnegative entries are included. At input $x$ use
$$
          x'=A_0(x)+1-d_--s(i),\qquad
          A_0(x)=
          \begin{cases}
             A(x), & x\ge0,\\
             \min(A(x)+D,2(x\bmod D)), & x<0.
          \end{cases}
$$
Require inputs strictly above $-B$ and last output at least $M$.
2. Start at zero with $A$ in place of $A_0$ and no clipping. Require inputs strictly above $-M$ and both the final input and output at least $M$.

The first test is a lower comparison with the signed rule. At a larger negative input on the progression, monotonicity gives at least $A(x)+D$ before the common clock term. At a nonnegative input the least possible value on the progression gives $A(x\bmod D)=2(x\bmod D)$. This proves the formula even when the two heights have different signs. Clipping covers the large-order recovery and the initial clock-one start. An initial ordinary portion may still stop at a negative output by clock $M$.

For later blocks numbered $j=1,\ldots,b-1$, subtract $jM$ so that the spatial digit cancels the high clock cost. The second test applies. The original height stays positive since the relative height is greater than $-M$. It gains a full spatial cell at each block boundary and reaches $B$ before clock $B$ in the final block. This gives exactly the same passage to higher orders and common early exit at $C$ as RowBarriers, Section 4.

## 3. Additional bounds on the fast coefficient and on failures

The last two columns are either both zero or a pair $p,m$ for the [ordered potential](../comparison/OrderedCharge.md). With the latter, set the cap in the relaxation to $m$. Its output is used only after checking the height of every entry and **every** edge of (2) there, using integer lower roundings to millionths for the right side. The certified potential height may be smaller than $m$. The conversion (3) there uses upper roundings in the power of $r=1-1/b$. This yields a second independent lower bound for each $g_i$. The driver requires $g$ to be at most the larger of that result and the bound from Section 1.

When $N$ is smaller than the string length obtained in WordEntrance using this $g$, we additionally require the [inverse test](verify_radix_band.c) of [RadixBand, Section 4](RadixBand.md). It imposes (2) of [BackwardPhases](BackwardPhases.md) on each preceding representative at a common choice of $\gamma$ or $\gamma+1$ within the orbit. Retaining a candidate on overflow of a list of 64 entries can only weaken the test. The horizon is at most $80b$. The same greedy calculation as in WordEntrance is valid for these smaller sets of choices, selecting the least surviving value above the required lower bound. The driver requires the resulting sufficient length to be at most $N$.

The two additional checks here are used only for $257\le b\le1024$. [The potential code](../comparison/verify_ordered_charge.c) accepts selected cases with a command-line argument. Its usual full output through 256 is unchanged. The inverse code has a larger array allowance. On the inverse inputs $j\le80b<b^2$, $s(j)\le2D$, and each addition before inversion is below $4b$. The heights fit below $4b(80b+1)<\min(b^4,2^{31})$. The potential powers are stored in signed 64-bit integers, with at most eight radix lengths of negative exponents and scale $10^6$. Even the power before division on a rounding step is bounded by $10^6 b(1-1/b)^{-8b}$ times two. In the separate test of Section 2 the heights and signed intermediate values have magnitude below $b^3+6b$ for $b\le1024$.

## 4. Inventory and reproduction

| Radices | Nonzero cycles | By short period | By the first pass | Separate prices |
|---|---:|---:|---:|---:|
| 257–2047 | 20,512 | 0 | 20,044 | 468 |
| 2048–4095 | 35,926 | 5,122 | 30,774 | 30 |
| 4096–8191 | 94,224 | 10,276 | 83,937 | 11 |
| 8192–16383 | 251,458 | 20,527 | 230,922 | 9 |
| 16384–32767 | 662,830 | 41,096 | 621,716 | 18 |
| 32768–65535 | 1,745,142 | 82,171 | 1,662,940 | 31 |
| **Total** | **2,810,092** | **159,192** | **2,650,333** | **567** |

The first pass and period counts are verified by [verify_row_scan.py](verify_row_scan.py). For the last column the driver checks equality of the list of triples $(b,d_0,\ell)$ with the cases left by the split. Of the 567 additional labels, 264 use an ordered potential, 89 require the additional inverse test, and two use the separate lower test. These counts can overlap. On each remaining label WordEntrance applies with the certified parameters. Together with the first pass this proves the theorem. $\square$

Run the [driver](verify_matched_rows.py) from this directory with Python 3.10 or later and a C11 compiler. The full check is the longer command.

```text
python -B verify_matched_rows.py --jobs 10
python -B verify_matched_rows.py --grid --jobs 10
```

Without the grid option the check verifies only the supplied prices, including the extra tests in Sections 2–3. To repeat one or more complete bands append `--band` followed by the desired indices from WordEntrance. Band 8 includes the whole first row. The larger bands can be computed independently. The listed prices and all verification steps use integers.
