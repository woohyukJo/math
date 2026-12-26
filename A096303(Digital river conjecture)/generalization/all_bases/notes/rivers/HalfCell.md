# More than half a cell in the loss count

Use $D=b-1=2^\alpha m$ with $m$ odd and the notation of [RecordRuns](RecordRuns.md) on a nonzero label $\mathcal R$ of length $\ell=gu$. In the stable lift of its negative, $\mathcal P_r$ are the $g$ rotation orbits of size $u$ under a sufficiently high power-of-$b$ clock, in cyclic order under doubling. Put $a_0,C,\Delta=C-a_0$ as in [RaisedCoefficient](RaisedCoefficient.md) and
$$
                v_r=C-c_r\ge0
$$
with $c_r$ the first exact unit-speed coefficient on $\mathcal P_r$. Call an orbit inactive if it has no early record at $c_r$.

Write $L=\log b$, fix $a\ge1$, and choose an integer $0\le S\le\lceil L^a\rceil$. With $J_*$ from [ExponentialGrid](ExponentialGrid.md), set
$$
           N=J_*-\Delta-3-S,\qquad
           \mathcal I=\{r:\ v_r\le1 \text{ or }\mathcal P_r
                                    \text{ is inactive}\}.
$$
Thus $N\gg b/L^3$. The extra hypothesis of this note is
$$
  \boxed{\quad\text{Every string of }N\text{ consecutive cyclic indices meets }
                                        \mathcal I.\quad} \tag{1}
$$
For $g\le N$ this asks only for **one** such orbit. In particular, at $S=0$ the condition $v_*\le1$ in [LayerCounts](../comparison/LayerCounts.md) suffices.

**Theorem (hand argument).** For all sufficiently large $b$ under (1), the heights simultaneously good for the terminal tables with coefficients $C,C+1,\ldots,C+S$ have lower natural density at least $1/200$. Goodness is the coverage in [RankIntervals, Section 2](RankIntervals.md) for the corresponding coefficient. There is no extra condition on the order of $b$ modulo $u$. Consequently at every drift $e\ge0$ the number of meeting classes on $\mathcal R$ satisfies
$$
                       N_e(\mathcal R)\le
                  \min_{0\le i\le S}\alpha(E_{C+i}), \tag{2}
$$
using the graphs in [LeadGraph](LeadGraph.md).

The two facts that remove the period restriction in [HeightDensity](HeightDensity.md) are that **$u<b/2$** and that, on long labels, each failed height on one selected orbit consumes **more than $b/2$** records in a count whose upper mean is at most $u$. The hypothesis (1) remains open in general.

## 1. Why there is room above one half

If $b$ is odd then $u\le m\le(b-1)/2$. If $b$ is even then $u$ is odd. The length of the label divides $\varphi(m)$, and $m>1$ is odd, so $u\le\varphi(m)/2<b/2$ also in this case.

For $\ell\ge b^{3/4}$ we will use
$$
                  U=\tfrac12+o(1),\qquad C/b\le-0.007 \tag{3}
$$
for all sufficiently large $b$. Here $U$ is the translated fractional-part average on the negative cycle, maximized over translates. The interval discrepancy bound of [GroupSpeed](../comparison/GroupSpeed.md) gives the first assertion and uniform convergence of the cycle measures to length measure $\lambda$. By continuity in [RotationIteration](../comparison/RotationIteration.md) and $C/b=-\Lambda+o(1)$ it suffices to know $\Lambda(\lambda)>0.007$. The stronger estimate in [UniformRotation](../comparison/UniformRotation.md) uses a numerical certificate. Here is a short direct bound.

In the notation of RotationIteration the initial function is $f_0(s)=1/2-s$. Hence
$$
 p_1=\frac1{\exp(1)-1}-\frac12,\qquad
 q_1=\tfrac12+\log(3/2+p_1)>0.958 .
$$
These follow by integrating $1/(s+1/2)$ in Section 2 there. Write $v=f_1$ and $G=v/(1-v)$. On $[0.024,1.024]$ we have $v<1$ since two iterations of the time-one lift from zero at $0.024$ end below $0.38$, using the formula below. At the following four costs the positive lift started at zero advances by at least one within $n$ periods:
$$
 \begin{array}{c|rrrr}
 t&0.029&0.062&0.074&0.079\\ \hline
 n&3&4&5&6 .
 \end{array}
$$
Indeed with $E=\exp(1)$, $z=1-(E-1)(t+1/2)>0$, the endpoint at $x$ is $Ex+z$ until a top crossing, by the elementary flow of UniformRotation, Section 1. A crossing leaves the endpoint at least one. In each column $z(1+E+\cdots+E^{n-1})>1$, already using $2.719$ in $z$ and $2.718$ in the sum. Ordering and translation of the lift give $v(t)\ge1/n$, hence $G(t)\ge1/(n-1)$.

At $1.024$ use the reflected lift with $w=0.524$. The input zero has endpoint $c=\exp(w)-1-w<0.165$. Subsequent endpoints before a top crossing are
$$
                         x\longmapsto\max(c,Ex+(E-1)w-1).
$$
The next two are below $0.351$ and $0.86$, with no top crossing by the same flow formula. Thus $v(1.024)\ge-1/3$ and $G(1.024)\ge-1/4$. The decimal inequalities here follow, for instance, by summing the exponential series through degree nine and bounding the tail by twice its first term for arguments in $[0,1]$.

By monotonicity the positive area of $G$ from $0.024$ is at least
$$
 \frac{0.005}{2}+\frac{0.033}{3}+\frac{0.012}{4}+\frac{0.005}{5}
                         =0.0175 .
$$
In the unit interval starting there the negative area has magnitude at most $(1.024-0.958)/4=0.0165$. Thus the next lower endpoint $p_2$ exceeds $0.024$. By the formula for $q_2$ in RotationIteration,
$$
 \Lambda(\lambda)\ge q_2-1=p_2+\int_{q_1}^{1+p_2} G(t)\,dt
                  \ge0.024-0.0165=0.0075 .
$$
The last inequality uses the increasing function $x+\int_{q_1}^{1+x}G(t)\,dt$, since $1+G>0$. This proves (3) without a survey of periods.

## 2. A flexible count at $c_r+1$

Fix $r$ with $v_r=1$ and put $c=c_r$, $B=b^n$, $P=bB$. Take two integers $K,J$ satisfying
$$
  K+10+3\Delta<J,\qquad J<0.6b,\qquad
  J=J_*\quad\text{or}\quad
       (J=\lfloor0.505 b\rfloor\ \text{ and }\ \ell\ge b^{3/4}).
$$
Use the high records $\mathcal H_n$ at coefficient $c+1$ of [IntermediateCounts](../comparison/IntermediateCounts.md), with the present $J$. Thus from a polynomial entry one keeps a first hit of $B$ by its clock, or a miss with position at least $JB/b$ at that clock. Use the deterministic partial map $G_n$ on these records between regular cuts. At $jB$ a high miss means the position is at least $(j-1)B+JB/b$. Write
$$
      N_n=|\mathcal H_n|,\qquad
      Z_n=N_n-|\operatorname{im}G_n^K| .
$$
For $K\le0.51b$ we claim
$$
                      N_{n+1}\le N_n-Z_n+u,\qquad
                      \langle Z\rangle\le u . \tag{4}
$$
Here the brackets denote upper mean in $n$ at the fixed base.

We check the larger allowance explicitly. The estimate (2) and the $c$-coefficient dichotomy in [LinearClasses, Section 1](LinearClasses.md) hold with initial height at most $JB/b$. In the proof of (2) the only new requirement is that from this height at $c$ the first hit of $B$ be excluded for at least four time units $B/b$. At $J=J_*$ use ExponentialGrid. In the other case the parameter in [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md) satisfies
$$
                1-U-c/b-J/b\ge0.001
$$
by (3), so the exclusion holds for all large bases. After the first hit remove $B$ from height and $2B/b$ from time, obtaining coefficient $c-1$. Its small bound leaves at most $(2+3\Delta)B/b+O_b(n)$ excess. In subsequent cells the original small allowance suffices. The conclusion at clock $dB$, $3\le d\le b$, for this $c$-comparison is therefore either height at most $(3+3\Delta)B+O_b(n)$ or the single continuing record for the terminal tag. The latter determines height $dB+O_b(n)$ at the deadline.

In a witness for $\mathcal H_{n+1}$ at $c+1$ test cuts $2,\ldots,K+2$. If all are high, the record at the last tested cut lies in $\operatorname{im}G_n^K$ and determines the rest. The projection at index two uses the **original polynomial** entry at scale $n+1$. Changing the high-miss threshold does not change the projection or the deterministic signed transfer, since these misses stay farther from the lower edge of its chart.

At a low cut $j$ in this range, remove time $jB$ and position $(j-1)B$. The final nonnegative portion starts within the allowance $JB/b$, including a later entry from below, and uses coefficient $c$. The translated horizon is $(b-j)B$. A hit of $bB$ is impossible since even the cell peak in translated coordinates is at most $(b-j)B+O_b(n)$ for this many cells. If the translated endpoint is absent the original outcome is below $JB$. Otherwise the small alternative gives original height at most
$$
                     (j+2+3\Delta)B+O_b(n)<JB .
$$
Only the continuing record remains. The original endpoint is at $(b-1)B+O_b(n)$ and is fixed once its tag is fixed. The position prefix at that target is $b-1$ in units of $B$, independently of the low cut. Even the steps after an early hit have the same signed rule, since the input clock approaches $bB$ from the last cell. This gives at most $u$ possibilities in total. This proves the recurrence, and summing proves (4).

We also need the following version for a failed physical path. Consider a comparison at $c+1$ from a polynomial entry through a fixed cut $dB$, with $d\ge b-J_*$, no earlier hit of $dB$ and terminal position $w$ satisfying
$$
           w\ge JB,\qquad w\le (d-3)B .
$$
The first low cut from index two exists since the last one is low. It must be after $K+2$ by the same translation. The small outcome would be below $JB$ and the continuing one at $(d-1)B+O_b(n)$. Hence the first $K+1$ high records belong to a chain that ends at a missing successor. A longest such chain in that component has at least $K+1$ distinct records. Its first $K$ have backward lengths less than $K$, so the component contributes at least $K$ to $Z_n$. This is the terminating-chain argument of [QuantitativeImages](../comparison/QuantitativeImages.md) using the full set of records in (4).

## 3. Selecting the orbit in a failed path

Suppose that some table at $C+i$, $0\le i\le S$, fails to cover its natural inputs at height $h$. Use the same indices relative to $C$ as in [TableIntervals, Section 1](TableIntervals.md). The entrance argument there and RecordRuns gives consecutive exceptional blocks at least for
$$
                          S+3\le j\le J_*-\Delta-1 .
$$
This part of the argument uses only the activation bound, the upper cell bound and the terminal early tables. It precedes any restriction to one-unit gaps. The orbit after the unique repetition advances by one modulo $g$ towards lower $j$. Each such orbit is active and has $v_r>0$ by RecordRuns and [RecordLaunches](../comparison/RecordLaunches.md). Thus whenever an index in $\mathcal I$ occurs, it has $v_r=1$ and the repetition lies in $(jB,(j+1)B)$.

In such a block subtract $jB$ in time and take the last nonnegative portion following the reset. Its coefficient is $c_r+1$, its entry has height $O_b(h)$, and its deadline is $dB=(b-j)B$. Its terminal depth $w_j$ satisfies
$$
                     J_*B\le w_j\le(d-3)B ,
$$
by the two failed entrance tests of RecordRuns, (5), whose left allowance is more than $3J_*B$. A hit of $dB$ would require a subsequent drop of a positive fraction of $P$ and is excluded by the complementary reverse bound of HeightDensity, Section 2.

First suppose $g\ge L^6$. Select an inclusion-minimal subset of $\mathcal I$ still meeting every length-$N$ string. Its size is at most $1+2g/N$. Indeed for two or more selected points the gaps between them are at most $N$, and the sum of any two adjacent gaps exceeds $N$ by minimality. The union of these selected orbits has size at most
$$
                (1+2g/N)u\le b/L^6+2b/N .
$$
If no selected orbit with a one-unit gap is available then the failure is already excluded. Otherwise at some selected orbit the failure costs $K=\lfloor J_*/3\rfloor$ by Section 2 with $J=J_*$. By (4) and $J_*,N\gg b/L^3$ the upper density of failures is $o_b(1)$ as $b$ grows. If $g<L^6$ but $\ell<b^{3/4}$, use one fixed selected orbit, which occurs in every run since $g<N$. Its cost is the same and the mean is at most $u<b^{3/4}$, also giving $o_b(1)$.

## 4. Large orbits

It remains to take $g<L^6$ and $\ell\ge b^{3/4}$. Fix a single $r\in\mathcal I$. If a failure occurs, this orbit occurs in some block with
$$
                           S+4\le j\le S+g+3 .
$$
It has $v_r=1$ and the next block $j-1$ is still exceptional. Its orbit $r+1$ is active. By [LowerTerminal, (6)](../comparison/LowerTerminal.md),
$$
                         c_r\le c_{r+1}+3,\qquad v_{r+1}\le4 .
$$
The next block must therefore repeat before clock $(j+3)B$. But its initial depth is $w_j$, and if $w_j\le0.506P$, the exclusion (9) of SpeedEnvelope applies at coefficient $C+j-1$ with
$$
                  1-U-(C+j-1)/b-0.506\ge0.0005
$$
by (3) and $j=O(L^a+L^6)$. Its time bound exceeds $(j+3)B$ since $\lambda_0\ge L/2$. A new portion after a sign change also has an entry below that allowance. We conclude $w_j>0.506P$.

Apply Section 2 on this one orbit with $J=\lfloor0.505b\rfloor$, $K=\lfloor0.503b\rfloor$. The required inequality $K+10+3\Delta<J$ holds since $\Delta=o(b)$. Every height failed by **any** of the tables costs at least $K$ at this orbit, whereas the upper mean by (4) is at most $u<b/2$. Thus the upper density of failures is at most
$$
                        \frac{u}{\lfloor0.503b\rfloor}
                          \le\frac{0.5}{0.503}+o(1)<\frac{199}{200}
$$
for all sufficiently large $b$. The union was charged using a single failed witness at each height. The conclusion holds simultaneously over the tables. Applying LeadGraph with unbounded choices of $a_*$ for each table proves (2). $\square$

The [checks](verify_half_cell.py) use exact fractions for Section 1 and finite cyclic sets and partial functions for the cost bounds. The assertion is conditional on (1). It does not postulate that arbitrary successful arrivals at a coefficient one unit higher are automatic.
