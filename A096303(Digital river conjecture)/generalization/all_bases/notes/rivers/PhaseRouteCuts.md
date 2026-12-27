# Testing a common terminal list at several physical carries

Let $b$ be a sufficiently large integer, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. Fix a nonzero doubling cycle $\mathcal R$ modulo $m$ of length $\ell$. The phase of $x$ at drift $d$ is $x+d\bmod m$. Write $N_d(\mathcal R)$ for the number of classes allowing independent step counts.

The test starts with the $\ell$ points of a single early table. It runs them through successive blocks with decreasing coefficients. After **any one** of these blocks a carry can place the outputs in a row test at a chosen power, including a power much smaller than the one defining the table. A collision after this change can use equal leads in the original table.

Use $r_*$ for the constrained minimum rank of [TileRanks](TileRanks.md), $C$ for the raised coefficient of [RaisedCoefficient](RaisedCoefficient.md), and $N$ as in [SimultaneousCoverage](SimultaneousCoverage.md). Put
$$
             P=b^h,\qquad H=Dh,\qquad \delta_B=P-H-B.
$$
On a block of length $P^2$ we say that the coefficient is $B$ if the local drift is $\delta_B$. A height in this note is called **regular** when every path arriving in the block with coefficient $C+N$ in the usual range, followed by the consecutive blocks $C+N-1,\ldots,C$, gives a listed point in the last block. The usual range means an offset in $[0,P+H+2b]$ with stable shifted phase of the given label, using the local drift. The listed points in the last block, in coordinates relative to its right end, are
$$
                          -\tau_i P-1-w_i,\qquad
               i\in E_C,\quad \tau_i\ge1,\quad w_i\ge0 ,
$$
with the table of [RankIntervals, Section 1](RankIntervals.md).

Regularity has the same lower density estimate as coverage in SimultaneousCoverage. Indeed any failure from these entrances provides the single required witness through blocks $N,\ldots,3$ in its Section 1. The bounds on intervening entries follow from the preceding block's digit bound, and the argument uses only the stable label, the entrance bounds and the local laws. The charges in Sections 2–3 therefore apply without specifying the earlier origin of the path. In particular, for fixed bounded $\ell$, the lower density tends to one as the base increases.

## 1. Calculations before a carry

For each member $i$ of $E_C$ start at $P^2-\tau_iP-1-w_i$ in the $C$ block. Take its first exit offset $x_{i,0}$ at $P^2$ under $T_{\delta_C}$. Then successively compute
$$
               x_{i,j}=\text{first exit offset at }P^2
                 \text{ from }x_{i,j-1}\text{ under }T_{\delta_{C-j}}
                            \qquad(1\le j\le D-N-1).
$$
These are deterministic calculations in separate local coordinates. In particular a jump leaving a block uses the drift of its input. The offsets are at most $P+H+O_b(1)$ by the digit bound. For $B=C-j$, the phase of the current offset at the next block is
$$
                            x_{i,j}+2-B\pmod m .                    \tag{1}
$$
Indeed $\delta_B+1\equiv2-B\bmod D$. The list does not depend on how the prefix is chosen **after** the $j$th exit. For $j=0$ the phases are all different, by the deadline tags of the early table. They can be indexed in doubling order.

## 2. The bound

Take any such $j$ including zero. Put
$$
   B=C-j,\qquad A=B+D-1,\qquad L=b^{h-t},\qquad
                   d=L-D(h-t)-A ,
$$
where $t\ge0$ is an integer. We will use fixed $t$, although it is enough that $L/h\to\infty$. Require a row test at $d$. In particular one may take the test of [FrontRows](FrontRows.md), with $\Xi$ on the negative stable lift and a fixed $0<\epsilon<1/20$, when
$$
                 \Xi+2\epsilon\le A/b\le1+\Xi-2\epsilon .
$$
For any point $x=x_{i,j}$ admitting a row $u$ in
$$
       0\le u\le\epsilon_b L,\qquad
       -(1+\Xi-A/b-\epsilon)L\le x-uL\le\epsilon_b L               \tag{2}
$$
use that row. Here $\epsilon_b$ can be reduced to ensure uniqueness. Its corrected phase is
$$
                            2^{-u}(x+2-B)\pmod m .                  \tag{3}
$$
Count one for each distinct corrected phase, and at most one additional unit per point not tested. Denote this upper count by $M_{j,t}$. The tests of [LinearRows](LinearRows.md) or [GapRows](GapRows.md) can also be used, with their own hypotheses, windows and time bounds.

**Theorem.** At every sufficiently large regular height, for these placements with $d>h$ and sufficiently large row order $h-t$,
$$
                 \boxed{\qquad
                    \sup_{e\ge0}N_e(\mathcal R)\le r_*
                              \le M_{j,t} .\qquad}                  \tag{4}
$$
Here one may require $L\ge 2h$ and $d>h$ when allowing varying $t$. In fact the test gives the upper bound directly on the natural rank $R(h,3P)$ of [NaturalRanks](NaturalRanks.md), simultaneously for all individual choices of $j,t$ satisfying the hypotheses. Consequently if $r_*=\ell$, no pair of distinct table members can agree in (3) in any one of these placements, including when they have equal original leads.

If $\ell$ is prime and there is a positive lower density of regular heights, one such collision at unbounded regular heights proves the meeting criterion for this entire label at every drift. For this conclusion use $r_*\mid\ell$ by TileRanks. Its coverage hypothesis follows from regularity because the preceding blocks before a natural test with $J=P+H-C$ and input drift at most $P/2$ have the required coefficients and entrance bounds.

## 3. Proof of the bound

Choose the external drift for the natural test to be $h$. Since $d\equiv2-B\bmod D$, the integer
$$
        \theta=\frac{\delta_B+1-d}{D}
               =\frac{P-L}{D}+1-t
$$
is positive for large $h$, with $\theta=1$ when $t=0$. Take $V$ to be the base-$b$ repunit of length $d-h$, and put
$$
                             Y=V b^\theta P^2 .
$$
The prefix immediately before $Y$, in units $P^2$, is $Vb^\theta-1$. Its digit sum plus $h$ is $d-1+D\theta=\delta_B$. The preceding $j+N$ blocks have the coefficients $B+1,\ldots,C+N$ when read backwards. This follows by subtracting from the final maximal digit without a borrow. Even the block just before this list has coefficient $C+N+1$ by $j+N+1\le D$.

All the natural inputs are below $h+3DP=O_b(P)$. The whole arrangement, including an interval of length $L^2$ beyond $Y$, is below $b^{3P}$. Indeed $d\le P+O_b(h)$, $\theta\le P/D+1$, and $V$ has $d-h$ digits. Also $Y/P^2\ge b^\theta$ and $d>h$ makes the first prescribed block far enough from zero. For $t=0$ this last assertion follows from $d-h\to\infty$ and for $t>0$ from $\theta\to\infty$. Steps before $b^{3P}$ have size at most $h+3DP<P^2$ for large $h$. Each natural input therefore reaches the preceding block, and its last step there places it in the block $C+N$ at an offset at most $\delta_{C+N+1}+2H-1\le P+H+2b$. The label is correct, since a block prefix at a power is congruent to its digit sum modulo $D$. The phase has stabilized by the large number of steps already taken.

Regularity brings every start to one of the listed points. Thus all first offsets at $Y$ are in the calculated list. On $[Y,Y+L^2)$ the effective local drift is $d$ because $h+s(V)=d$ and $L^2\le P^2$. Two tested points with equal (3) meet by the chosen row theorem. In the FrontRows case the required number of steps is at most $\lceil b^{19/20}\rceil(L/b+1)$ and each step is $L+O_b(h-t)$ in this block. The initial row index is at most $\epsilon_b L$ and $\epsilon_b$ may be taken below $1/8$. The visits therefore remain below $Y+L^2$ for sufficiently large bases and row orders. The other two stated row tests have the same containment by their time bounds. Hence the rank at $(h,3P)$ is at most $M_{j,t}$. Different placements bound this same rank, without any assertion about how a particular earlier start is assigned a table member across placements.

The integer liminf defining $r_*$ gives $R(h,3P)\ge r_*$ for every sufficiently large $h$, since for any fixed parameter $c_0$ of eventual constancy in TileRanks we have $3b^h\le b^{b^{h/c_0}}$ eventually. The lower inequality in (4) is also from that note. This proves the theorem. $\square$

## 4. Reading a change in row count

At a step of the list with coefficient $B$, let $x$ be the incoming offset, and $\chi=x+\delta_B\bmod m$. Suppose $0\le x\le b^{-5}P$ and $|B|\le b/5$. After the first step the signed depth at clock zero is
$$
                     v_0=H+B-1-(x+s(x)).
$$
Use physical position $(i+1)P-1-v$ at clock $i$ as in [RaisedCoefficient, (3)](RaisedCoefficient.md). The expected phase index at departure is that of $2^{P+1}\chi$, the phase after $P+1$ actual steps. In particular this is the index when a bounded early record or a bounded miss is produced. A bounded early record has first offset $H+O_b(\log h)$ and a bounded miss gives a bounded offset.

Suppose instead that there is no hit of depth $P$ through the deadline. The following rules hold for sufficiently large $h$.

* If the deadline depth has absolute value at most $\eta P$ for fixed $0<\eta<1/4$, the first offset at the physical boundary is within $\eta P+1$ of $P$ after $P+1$ steps, unless an earlier negative depth at clock $P-1$ already put the path across. In that case the offset is $O_b(h)$ after $P$ steps. With rows one and zero respectively at $t=0$, whenever admitted, both give corrected phase $2^P\chi$.
* If the deadline depth is $P-1-L+O_b(h)$ with $L=P/b^t$, $t\ge1$ fixed, the first offset is $L+O_b(h)$ after $P+1$ steps. At this scale the row is one, so the same correction $2^P\chi$ applies.
* If the offset is much smaller than the right allowance in row zero at the chosen scale and the step count is $P+1$, its corrected phase is $2^{P+1}\chi$.

For these rules the path cannot cross earlier than clock $P-1$, since negative depths have magnitude less than $P$. To verify this and the bound at clock $P-1$, use $U=P/b^4$ on an initial negative run and translate the depth by $U$. The new nonnegative height $y=v+U$ satisfies
$$
                    y'\ge F(y)+B+4D-1-s(i)
$$
until first reaching $U$, by complementation and $s(i+1)\le s(i)+1$. The initial magnitude fits since $x\le b^{-5}P$. Here use $|B|\le b/5$, as in the application below. [SpeedB, part 1](../comparison/SpeedB.md) gives recovery by $U/b+1$ without a prior lower exit. Every fresh negative run from a nonnegative input has entry size at most $H+O_b(1)$ and remains at most $H+o_b(h)$ by the complementary reverse bound of RaisedCoefficient. If a hypothetical last input at clock $P-1$ would already be beyond the physical boundary, use its actual first offset there and the time $P$. If desired, for the depth comparison only extend the negative rule at that final input using the signed clock in RaisedCoefficient. Its output is $O_b(h)$, so it does not imitate either a near hit or a positive fraction of the target.

## 5. Choosing the next drift from two offsets

The next drift need not have the form of a row test. Take any two offsets $x,y$ at a common cut of coefficient $B$. They may belong to the same or to different phases. Let $c_0$ be a constant of eventual constancy in [TileRanks](TileRanks.md) and put
$$
                   a_h=\lceil 2c_0 \log_b(2h)\rceil .
$$
For **any** integer $d$ with
$$
        a_h<d\le \delta_B+1-D,\qquad d\equiv2-B\pmod D,              \tag{5}
$$
put $\theta=(\delta_B+1-d)/D$. A common visit of $x,y$ at drift $d$, below $b^\theta P^2$, identifies the two corresponding table members for the natural rank test at $(a_h,3P)$.

Indeed repeat the proof of Section 3 with external drift $a_h$, using a repunit of length $d-a_h$. There is room for the preceding blocks since $\theta+d-a_h\ge(\delta_B+1-a_h)/D\to\infty$. The prefix digit sums are unchanged after including the new external drift, so the lists through this cut are unchanged too. The continuations with drift $d$ agree with the translated physical paths throughout $[Y,Y+b^\theta P^2)$, still below $b^{3P}$. We have
$$
                           r_*\le R(a_h,3P)
$$
for large $h$ since $3P\le b^{b^{a_h/c_0}}$. In particular, an identification of two distinct table members implies $r_*<\ell$. The proof also allows the row tests of Section 2 with $d>a_h$ on this same natural domain.

A useful special case is an **adjacent pair in doubling order** with
$$
                       y+2-B\equiv 2(x+2-B)\pmod D .                \tag{6}
$$
Use the stable representatives in (6), which are available after the preceding blocks. At these large heights even the listed early points themselves have stable phase by the comparison congruence of RankIntervals. The choice
$$
                                  d=y-F(x),\qquad F(x)=x+s(x)
$$
then has exactly the residue required in (5). If it is in range, $T_d(x)=y$ is an immediate physical identification. In particular a much larger second offset is often easier to use than a nearby one.

The [application](PhaseRouteGap.md) combines this one-step test with the two possible row corrections at $t=0$. The [finite checks](verify_phase_route.py) cover the prefix choice, direct step, and correction before and after the change.
