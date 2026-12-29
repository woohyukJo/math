# Contiguous updates for the ordered phase potential

**Status.** An acceleration of the finite search of [OrderedCharge](../comparison/OrderedCharge.md), with [integer replay](packed_charge.c) and an [end-to-end driver](verify_packed_charge.py). No change to the underlying comparison theorem is needed. The driver uses [PhaseCover](PhaseCover.md) for the digit tests.

## 1. Two consecutive ranges per jump

Let $D=b-1$ and $J=1+d+Dk$ for the current phase $d$. In the test of OrderedCharge write $J=bq+s$ with $0\le s<b$. As the units digit $w$ runs from $0$ to $b-1$ the pair consisting of row increment and next digit is
$$
   (l,v)=
   \begin{cases}
      (q,w+s)& 0\le w<b-s,\\
      (q+1,w+s-b)&b-s\le w<b .
   \end{cases}
$$
The empty second range at $s=0$ is omitted. Within each range the trial quantity $l+H(\sigma d,v)-r^{p+w-J}$ reads successive entries of the same destination row and successive entries of the same power table. In particular the divisibility calculations for the jump are performed once per range, with no test per digit inside it. The compiler may apply vector instructions to the pointwise maxima.

Use integer units $10^{-6}$ as in the original search. Keep the original 64-bit power table. In the proposal calculation only, cap the lower power estimates at $16$ so that the inner loop uses 32-bit arithmetic. The largest row under consideration is bounded by $9$, and $l\le5$. Thus if capping occurs the new trial quantity is still negative. The pointwise proposal always includes zero. In the two ranges one can also omit the entire update if $l$ plus the largest entry of the destination row is no larger than the power bound at the right endpoint. This works because the power table is nonincreasing in the exponent.

For completeness, take successive phases in reverse cyclic order. The destination row in a proposal is distinct from the current row since any nonzero cycle has length at least two. Start with all rows zero. At each visit one may recompute the current row from scratch as the maximum with zero of all proposals. Indeed each update function is nondecreasing in the destination row and the rows can only increase from the zero initialization. The first destination bound is zero. Thereafter its maximum is the preceding updated maximum, including at a passage between sweeps. The proposal is abandoned as soon as a row exceeds its allowed maximum.

## 2. Validation and scope

The program retains the original scalar check on every required edge using the full power table, the original quotient and remainder and the upper rounding for the conversion to the first fast coefficient. In particular a failed search never certifies an inequality. The separate experiment using a common row for every phase is omitted. The three output columns for that experiment contain the trivial lower bound one and two zeros. The ordered lower bound is still the fifth column. The optional comparison checks the ordered bound, the proposed parameter and the height bound on each label against the combined result of the original procedure.

The tests assume $128\le b\le1024$. At scale $10^6$ a proposal with permitted row maximum has magnitude below $26\cdot10^6$, even before taking its maximum with zero. A returned row maximum is below $14\cdot10^6+1$. The change flag adds $10^8$. The 64-bit checks have the same range estimates as in PhaseCover. The script can be run here as follows.

~~~text
python -B verify_packed_charge.py --jobs 12 --compare
python -B verify_packed_charge.py --jobs 12 --samples --compare
~~~

On one 12-worker run the ordered bounds and both reported parameters agreed for all 742 labels in the original interval and all 297 labels in the separate timing sample. Timing in seconds on that run was as follows.

| Inventory | Packed ordered search | Original two searches | Entire accelerated pass |
|---|---:|---:|---:|
| 128 through 256 | 0.302 | 7.586 | 12.193 |
| 34 timing samples | 0.565 | 18.653 | 8.377 |

The third timing column includes the packed search, the phase tests, the direct digit proposals, the rational weight checks and sparse replay. The first row also includes the fallback search on the 33 unresolved labels and the original joint check. Compilation and the extra comparison to the reference program are excluded. The timings fluctuate with other work on the machine. In particular the omitted phase-independent experiment accounts for part of the measured difference. Agreement on these inputs does not assert equality of the two searches on new labels.

For a workload estimate let $o_b$ denote the odd part of $b-1$. The nonzero labels at a fixed base have $\sum\ell=o_b-1$. The ordered table has $b(o_b-1)$ entries over all labels, with search and sweep factors still to be paid. The uncompressed digit tests have a basic work count $b^2(o_b-1)$ per word over the labels. Consequently over all bases through $B$, starting at any fixed base, those counts are asymptotic to $2B^3/9$ and $B^4/6$, respectively. Indeed in the sum of $b^j o_b$ the terms with $2^a\Vert b-1$ have density $2^{-a-1}$ and leading factor $2^{-a}$. The geometric sum is $2/3$, and the terms with $a$ above any fixed cutoff have arbitrarily small relative total by $o_b\le b/2^a$. These counts give a way to separate the costs. The amount saved by phase sampling, the number of search trials and the unresolved cases cannot be deduced from them alone.
