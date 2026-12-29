# Directed bounds and the remaining integer words

**Scope.** This calculation supplies the inputs of [LightLaunch](../rivers/LightLaunch.md) for $2^{16}\le b<2^{18}$. The [driver](verify_shorter_scan.py) uses [shorter_scan.c](shorter_scan.c) and [directed_paths.h](directed_paths.h). The same driver computes the residual phase moments and runs [the two comparison words](../rivers/phase_moment.c).

Write $B=65536$, $B'=262144$. For every odd reduced denominator $3\le m<B'-1$ take
$$
          b_0=1+m\left\lceil (B-1)/m\right\rceil,\qquad
          \ell=\operatorname{ord}_m(2).
$$
In particular $b_0\le b$ for any eligible radix. The [orbit product construction](orbit_products.h) of [OrderedGrid](OrderedGrid.md) gives representatives of the units modulo $m$ up to doubling and reflection. Every list of phases is a rotation of one of the resulting $\{2^i a/m\}$ or its reflection. Discard denominators with $\ell\le10$ by [ShortPeriodBand](../rivers/ShortPeriodBand.md). There are at most $\varphi(m)/\ell < 24000$ representatives before reflection for any of the others.

## 1. A bound at a specific radix

Use the two inequalities of [PathBounds, (1)](PathBounds.md), assigning separate parameters $s_\pm,r_\pm,U_\pm$ to the upper and lower comparisons. The signed charges are $\omega_\pm=s_\pm+2r_\pm+U_\pm$. A bound for one sign requires no information about the maximizing path for the other. The application in LightLaunch requires
$$
 r_\pm,U_\pm\le.004,\quad \omega_\pm\le.025,\quad
                 (\omega_++\omega_-)/2\le z .                        \tag{1}
$$
Each sign can be estimated on a different complete list or partition, with the **same** comparison field. Reflection interchanges the signs, by the grid formulas of OrderedGrid. The constants established at one eligible radix apply also to every larger eligible radix of the same denominator. The motion per input decreases, which preserves the transitions on the original blocks, and the endpoint charge in time units decreases as well.

### Uniform comparison

Take $H=3.60$ and $f=f_{\rm u}$. With $K$ bins and a list of $l$ phases consisting of one or more periods, use $t=\lceil l/\lfloor b/(HK)\rfloor\rceil$ blocks of nearly equal lengths, the longer ones first. Write $L$ for the largest length. For a block of length $n$ let $O$ count phases above $1/2$ and let $c_k$ count those below $k/K$. The signed scores before adding the cell allowance, in units $1/K$, are
$$
             \pm\big(K(O+c_k)-n(k+K/2)\big).
$$
Indeed $\sum\alpha_i=O+\alpha_{\rm end}-\alpha_{\rm start}$. This endpoint term telescopes. As in [CyclicBlocks, (6)](CyclicBlocks.md) the cell allowance is $n/K$, relabeling the positive cells by one. The transition radius is one.

For each sign compute the successive maxima over walks ending in each cell, starting at zero, adding each score to the largest of the three neighboring values. Let $T$ be the largest final value in scaled units. The centering rate for that sign is $T/(Kl)$. Calculate the span over all prefixes and cells by subtracting this rate times the prefix length. Round the span upwards and add two units for the endpoint terms. For a bound $d_*$ on a single block, take the largest nonnegative scaled score with $L$ added, divide by $K$, round up and add one. With $E$ the resulting span bound use
$$
    M=HL/(2b),\qquad U=(E+d_*+\lceil L/2\rceil+LM)/b,\qquad
                 s=T/(Kl)+1/K+M,\qquad r=0.
$$
These are the one-sided estimates of CyclicBlocks. Take $z=.0194$ in (1).

### Empirical comparison

Take $H=3.80$, $f=f_0$ and the same prescription for the number of blocks. With integer offset $p$ the scores in units $1/l$ are
$$
 \begin{split}
    l(O+c_k)-n C(k+p),\qquad -l(O+c_k)+n C(k-p),\\
    C(k)=\sum_{\rm blocks}(O+c_k),\qquad C(k+K)=C(k)+l .
 \end{split}
$$
These are (2) of PathBounds with the telescoping correction removed. Use $s=(p+2)/K$. Again take the three neighbors at each step. For each sign use the actual terminal maximum $T$, which can now be negative, for the centering rate $T/l^2$. Form the span $E$ as above. Take $r=\max(0,T)/l^2$, and take $d_*$ equal to one plus the ceiling of the largest nonnegative score divided by $l$.

For a partial block of length $x$ in input units the one-sided error is at most $x$. Extend the argument constantly on the missing pieces. On the missing part the error is at least $-1-s$ per input by the two affine envelopes, so a second bound is $d_*+(L-x)(1+s)$. The smaller is at most the average, hence the two ends together cost at most $d_*+L(1+s)$. Use
$$
                     U=(E+d_*+L(1+s))/b .
$$
This argument works also with discrete samples. The full discrepancy $d=\sup_y |f_0(y)-(1/2-y)|$ is bounded by (2) of OrderedGrid. Use (1) with the following pairs of upper bounds, in millionths.
$$
\begin{array}{r|r@{\qquad}r|r}
 d&z&d&z\\\hline
 10000&18600&60000&15700\\
 20000&17800&70000&15200\\
 30000&17300&80000&14800\\
 40000&16800&90000&14200\\
 50000&16200&100000&13700
\end{array}                                                        \tag{2}
$$
The full discrepancy may use any of the valid grids on the list. The two signed bounds must both use the empirical comparison for this test.

## 2. Exhausting the denominators

The driver reads 128 independent parts, each a modulus interval of length 2048 starting at a multiple of 2048. The first and last omit 1 and $B'-1$ respectively. The full-period test uses the following sufficient pairs, where $b/\ell$ must be **at least** the entry $p$ and $1000d$ at most the indicated ceiling.
$$
\begin{array}{rr|rr|rr}
 p&1000d&p&1000d&p&1000d\\\hline
 135&30&230&125&750&280\\
 145&40&270&150&960&300\\
 155&60&325&190&1400&320\\
 165&80&410&225&2500&340\\
 180&100&560&260&4300&350
\end{array}                                                        \tag{3}
$$
At $b_0/\ell\ge135$ use 256 bins and, if necessary, 2048 for this test. Send any still uncovered case with $b_0/\ell\ge230$ to the exact integral calculation below. For all other remaining cases use the uniform test with 512 bins. The first pass has the following counts.

| Quantity | Count |
|---|---:|
| Denominators with period at most ten | 20 |
| Other denominators | 131,050 |
| Doubling orbits on the other denominators | 6,292,953 |
| Representatives after reflection | 3,435,637 |
| Sum of the periods of those representatives | 8,772,267,744 |
| Accepted by (1) or (3) at the first pass | 3,169,088 |
| Sent directly to the exact integrals | 84 |
| Sent to finer partitions | 266,465 |

At each further step let $K=2^h$ and rotate the original phase list by $\lfloor j\ell/8\rfloor$ inputs. Take $\min(c,\lfloor b/\ell\rfloor)$ copies in the partition. Offset zero indicates the uniform comparison. Retain the least valid charge for each field and sign. The interval proof of CyclicBlocks includes arbitrary observation times, so each choice gives its own valid inequality, regardless of earlier attempts.

$$
\begin{array}{rrrr|r@{\qquad}rrrr|r}
 h&p&c&j&\text{left}&h&p&c&j&\text{left}\\\hline
 9&6&1&0&51688&11&28&4&0&959\\
 10&13&2&4&7616&11&31&2&4&850\\
 10&14&4&0&4565&11&32&1&6&792\\
 10&0&2&2&2470&11&30&2&0&776\\
 10&12&4&0&1895&11&31&4&3&740\\
 11&29&2&4&1423&11&29&4&5&729\\
 11&26&1&0&1391&10&14&6&2&729\\
 11&30&4&2&1069&10&14&6&6&728\\
 10&15&3&6&1034&11&29&6&4&727\\
 10&11&2&1&998&&&&&
\end{array}
$$
Read down the left column first. After that column the driver sends the 12 representatives with remaining discrepancy ceiling above $.10$ to the exact integral calculation. The right column starts with 986. The driver sends all 96 distinct triples $(m,a,\ell)$ directly to the [integral calculation](../rivers/verify_light_launch.py) for both orientations. A [stored copy](../rivers/short_fields_16.txt) permits a separate replay.

## 3. Checking the last price intervals

The 727 remaining representatives require a word calculation at $b_0$. At $b_0+m$ when in range, start afresh with the uniform 512-bin test followed by the left column of the table. Of these, 16 need word calculations there as well. The next repetition of that procedure at $b_0+2m$ covers every case still in range. We therefore require **743** combinations of radix and representative. A success of the path bounds extends to higher eligible bases, whereas an integer word applies at the actual radix only.

The driver expands both orientations at each of the 743 combinations unless $\ell$ is even and $2^{\ell/2}\equiv-1\bmod m$. This gives 1,044 distinct oriented inputs. We derive their parameters from one moment and the existing fee. To estimate the fast coefficient at the actual radix use the two uniform directional bounds with 512 bins on the original representative. Both time rates $r$ vanish, both $U$ are at most $.0041$ and the larger $\omega$ is at most $.11$. Only the discrete estimate of [PathBounds, Section 2](PathBounds.md) is needed here. With $X=bU$ and $E_0\le U+36/b$ we have
$
       U/(b-1)+E_0/(1-E_0)<.005,\qquad
                       g_*/b>.495-\omega .
$

### One moment for both orientations

For $\alpha_i=\{2^ia/m\}$ put $s_i=m\alpha_i$ and $\mu=\ell^{-1}\sum_i\alpha_i(1-\alpha_i)$. The elementary doubling identity
$
  \alpha_{i+1}(1-\alpha_{i+1})=
        4\alpha_i(1-\alpha_i)-2\min(\alpha_i,1-\alpha_i)
$
gives
$
           3\mu=\frac2{m\ell}\sum_i\min(s_i,m-s_i).
$
In particular the quadratic moment is unchanged by reflection, and its exact computation uses just one sum of distances. This is also $4H/3$ in the notation of [BinaryWidth](BinaryWidth.md).

Set $F=10^6$ and let $f$ be the larger fee in units of $1/F$ returned by the 512-bin test. In the same units set
$
 \begin{aligned}
 h&=\lfloor 3\lfloor F\mu\rfloor/5\rfloor-68000,
 & w&=49000-\lfloor9f/100\rfloor,\\
 t&=\lfloor(w-20000)/2\rfloor,
 & K&=\lfloor b/50\rfloor,\\
 d_+&=\lfloor(h+t)b/F\rfloor,
 & d_-&=d_+-\lfloor wb/F\rfloor,\\
 k_+&=k_-=\lfloor(t-7000)b/F\rfloor .
 \end{aligned}
$
This rule centers the two comparison costs near $3\mu/5-.068$ after normalization by the base. It reserves $K$ rows for the lower comparison. The rule proposes witnesses. We use no assertion about the accuracy of a moment approximation to a limiting speed.

For every resulting tuple the [word test](../rivers/phase_moment.c) verifies (2)–(3) and both words of [RowBarriers](../rivers/RowBarriers.md). Its intermediate row bounds permit skipping runs of rows at a fixed spatial strip. The integer comparisons apply separately in the two orientations. They give $c_-=2-d_+$ and common exit at $C=1-d_-$. The checks give 8,470 samples on each side and 16,539,984,703 map lookups. For comparison the earlier [strip list](../rivers/strip_targets_16.txt) used 115,931,647,860 lookups. These counts measure evaluations of the segment maps only. There is no input list of word prices in the present proof.

The actual bases here are at most 115,294, within the bound 131,072 of the segment code. Only the word operations are used from the common header. The chart indices, products of at most three powers of $b$, and the movement bounds obey [RowBarriers, Section 6](../rivers/RowBarriers.md), with $6\cdot131072+24(6\cdot4096+1)<10^8$ and $4\cdot131072^3<2^{63}$. The moment, price selection and final inequalities are calculated with unbounded integers and rationals.

### Time margin

Use $U_*=d_+-d_-+\min(49,\ell)+2$ and each $(q,\sigma)$ of [CompactEntrance](../rivers/CompactEntrance.md) with $\lambda_0=\min(1/q,\sigma/U_*)$. Keep $b\lambda_0\ge15$ and check $\lambda_0((.495-\omega)b-C)>\log(1+1/\lambda_0)$, rounding the logarithm argument up to an integer. Every entry has such a choice. The smallest margin after taking the best of the tested rows exceeds $.24$. The size bounds use $d_+\le b/6$, $|d_-|\le b/6$ and $g_i\le\lceil b/2\rceil+8$.

**Arithmetic.** The programs use the exact 40-bit prefix and product-orbit constructions of OrderedGrid. The repeated length $l$ is at most $b$. The largest bin count is 2048, and the number of blocks is at most 12000. The signed recurrences store unrounded integer maxima. For the span subtract the terminal maximum times the prefix length from each extreme multiplied by $l$ before division. The magnitude before division is below $12(B')^3<2^{63}$. Products for rounding the rates are below $4\cdot10^6(B')^2<2^{63}$. The common scale for final charges is $10^6$, with upper rounding at each division. A phase with a smaller denominator is never identified with one of a different denominator. $\square$
