# A bound in terms of the base and the length of the label

Let $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Count meeting classes of $T_e(x)=F(x)+e$ on $x\ge0$, $x+e>0$, allowing distinct step counts. Write $N_e(\mathcal R)$ for the number on one nonzero doubling label $\mathcal R$ of $x+e\bmod m$, of length $\ell$. Use the uniform distribution of the **negative** stable cycle modulo $D$, divided by $D$, and put
$$
 U=\sup_z\int\{z+t\}\,d\mu(t),\qquad
 \omega=1-U-a_0/b,\qquad L=\log b,
$$
where $a_0$ is the full ordered upper threshold as in [RaisedCoefficient](RaisedCoefficient.md).

**Theorem (hand argument).** For all sufficiently large $b$ and all integers $e\ge0$,
$$
 \boxed{\quad
      N_e(\mathcal R)\ll\frac{\ell}{\omega^2}
                       \left(\frac{L}{\log L}\right)^{2/3},
       \qquad
      \#\{\text{all meeting classes of }T_e\}
                    \ll m\left(\frac{L}{\log L}\right)^{2/3} .
        \quad} \tag{1}
$$
The implied constants are absolute. For $\ell\ge b^{3/4}$ one has $\omega\gg1$. For any cycle $\omega\gg L^{-2}$. The sum in (1) uses a stronger estimate on the distribution of small $\omega$.

The key additional choice is the number of full blocks after the comparison at $C$ and before a carry of one digit. A particular offset from the first comparison can fail the entrance test at **at most one** of these lengths. We choose the length only after forming a set of possible offsets independent of that choice. The external drift never changes.

## 1. The list before choosing a length

Use $C,\Delta$ as in RaisedCoefficient and put
$$
       \sigma=\tfrac1{1000}(\log L/L)^{1/3},\qquad
       J=\lfloor b\sigma\omega\rfloor,\qquad
       P=b^h,\quad H=Dh,\quad Q=P/b.
$$
Consider four successive blocks of width $P^2$, with local drifts $P-H-C-j$, in the order $j=3,2,1,0$. Allow every entrance of the chosen label into the first block with stable shifted residue and offset at most $P+H+O_b(1)$, with the constant chosen large enough for Section 3. Let $\mathcal S_h$ be the set of all first offsets at or above the end of block zero, measured from that end. An update leaving the block still uses its own drift. Thus the list depends only on the base, label and height, and not on the following prefix.

For arbitrarily large $h$ we have
$$
                      |\mathcal S_h|\ll b(b/J)^2\ell . \tag{2}
$$
In fact [RankIntervals, Section 1](RankIntervals.md) counts all the early points reached through the acceptable entrances of RaisedCoefficient by at most $\ell$ records. Each determines the subsequent first offset. For the remaining positions use [LogStarBound](LogStarBound.md) at $n=h-1$ and [QuantitativeImages](../comparison/QuantitativeImages.md). We use the increased allowance $J$ for the right entrance in block two. This use in the four blocks is justified by [SpeedEnvelope, Section 7](../comparison/SpeedEnvelope.md), since the coefficients through block three are at most $C+3$. Also $J\gg\Delta+1$ and the left allowance exceeds $3J$ for sufficiently large $b$.

On each minimal rotation orbit of size $u$ one of the two estimates (1) of QuantitativeImages applies, or there is no exception. The endpoint at block three determines the continuation. All the relevant horizons are fixed at this base and no sum over the possible indices within the block is required. Hence the upper mean in $h$ is bounded by the right side of (2), by summing over the orbits of total size $\ell$. This proves (2).

## 2. A common entrance test for the later comparison

Take the consecutive integers $q$ with
$$
                 0.78 b\le A_q=C-q+D-1\le0.80 b .
$$
Their number is at least $b/100$ for sufficiently large $b$, and
$$
                   \Delta+2\le q\le 0.4b,\qquad q+5<b .
$$
These follow from $-1/8\le\Lambda\le1/6$ and the vanishing normalized margin in RaisedCoefficient.

At a block whose coefficient is $A_q$, meaning local drift $P-H-A_q$, the following entrance offsets give at most $\ell$ common positions:
$$
             0\le x\le\epsilon_b P
             \quad\text{or}\quad
             P-(q/b+\omega/3)P\le x\le P+\epsilon_b P . \tag{3}
$$
Here $\epsilon_b>0$ is fixed at the given base. Use rows zero and one, respectively, of [WideLinearRows](WideLinearRows.md). We check the minor change to the left width of its row one. The three coefficients $A_q,A_q-1,A_q-2$ satisfy [LinearRows, (3)](LinearRows.md) by the occurrence of a phase in $[D/2,3D/4)$ within $O(\log b)$ steps. The upper condition holds since $U\le1$.

Set $\theta=1-q/b-\omega/3$ in WideLinearRows. Then
$$
               \theta-(U+A_q/b-1)
                  =2\omega/3-(C-a_0)/b+2/b\ge\omega/2.
$$
In Section 2 of that note the normalized time at the first repetition is at least $\theta-O(b^{-1/12})-o_h(1)$. Before any subsequent growth of the reset depth to $P/L^4$ within this first cell the reduced parameter is at most $1-\omega/3$, by the displayed inequality, $L^{-4}=o(\omega)$ and the grid errors. Thus SpeedEnvelope, (2), bounds the growth rate there by $2(L^{150}/b)^{1/3}=o(L^{-4})$. This supplies exactly the first-cell conclusion needed in WideLinearRows. The rest of the proof is unchanged. Equal corrected phases merge by (2) there, and the corrections just rotate within the label. All the required visits occur inside this single block of width $P^2$: there are at most $3Q+3$ updates of length at most $P+O_b(h)$, and $3/b<1$. This proves (3) with one constant for the finite list of $q$.

## 3. Realizing the alternatives

At the fixed drift $e$ use the physical boundary
$$
                        Y=V b P^2,\qquad s(V)=P-H-A_q-e ,
$$
where $V$ ends in a nonzero digit, for example a repunit. This weight is positive for all sufficiently large $h$ at fixed $e$. On $[Y,Y+P^2)$ the effective coefficient is $A_q$. On $[Y-jP^2,Y-(j-1)P^2)$, $1\le j\le q+5$, the coefficient is $A_q+j-D$, since $s(Vb-j)=s(V)-1+b-j$. Thus the four blocks of Section 1 are followed by $q$ blocks with coefficients
$$
                               C-1,\ C-2,\ \ldots,\ C-q
$$
and then the block of Section 2.

Any prescribed finite collection of earlier starts enters the four blocks as required for large $h$. Indeed all earlier steps are $O_b(P)$ by digit length, so none can skip a block. The step size in the immediately preceding block is at most $P+H+O_b(1)$, since its lower $2h$ digits have weight at most $2H$. Stabilization modulo $D$ has already occurred. In each block, if the physical offset is $x$, then the shifted residue is $x$ plus the block's effective drift modulo $D$, since the physical prefix and its digit sum are congruent and $P\equiv1\bmod D$. In particular all the offsets below refer to the intended label.

For **each** $x_0\in\mathcal S_h$ calculate the successive first offsets $x_1,\ldots,x_{q_{\max}}$ through the indicated blocks at $C-1,\ldots,C-q_{\max}$. These calculations are independent of the eventual choice of $q$, because all the local updates through the step exiting the current block are the same. Every offset is at most $P+H+O_b(1)$.

## 4. At most one unsuccessful length for each offset

Suppose $x_q$ fails (3). At the start of the block with coefficient $C-(q+1)$, if we continue the list, the depth satisfies
$$
                P-1-x_q>(q/b+\omega/3)P-1
                               \ge(q+1)Q+2b .
$$
For the final inequality use $b\omega\to\infty$. Remove the spatial pivot $(q+1)Q$. Until reaching $P$ the nonnegative excess has coefficient **$C$** and starts at clock zero with height at least $2b$. Its phase remains on the full stable cycle because $(q+1)Q\equiv q+1\bmod D$. The early passage of [RaisedCoefficient, Section 2](RaisedCoefficient.md) gives a hit of $P$ by clock $(b-q-1)Q$ and no earlier negative excess. Thus there is a row repetition, with reset of size $O_b(h)$.

Since $C-(q+1)<a_0$, each nonnegative portion after the repetition has height $O_b(h)$ by [GrowthEquivalence](../comparison/GrowthEquivalence.md). The negative portions have magnitude $O_b(h)$ by the complementary rule of RaisedCoefficient, (3), and [AnyStride](../comparison/AnyStride.md). No further repetition occurs. Consequently
$$
                           x_{q+1}=O_b(h)
            \qquad\text{or}\qquad x_{q+1}=P+O_b(h). \tag{4}
$$
The two possibilities account for reaching the next block on the negative side of the final input or on the usual update to clock $P$.

This union of end intervals is preserved by all later blocks in the list. An entrance near $P$ has a small signed depth, so use the subcritical estimates immediately. An entrance near zero starts above the corresponding spatial pivot by at least $2b$, so use the same repetition and then the subcritical estimates. Only finitely many blocks at fixed $b$ are needed, and constants can be uniform over them. Both intervals in (4) pass (3) for each later length. This proves the assertion.

It follows by summing the numbers of failures over lengths that some $q$ leaves at most $100|\mathcal S_h|/b$ unsuccessful offsets. All others give at most $\ell$ points by Section 2. Each unsuccessful offset still specifies only one deterministic trajectory. Thus for the fixed external drift and any fixed finite collection on this label, (2) gives the bound
$$
                      \ell+O\big((b/J)^2\ell\big).
$$
It is independent of the collection, proving the first inequality in (1).

## 5. Summing over cycles

Write $H_\mu=\tfrac12\int\|t\|\,d\mu(t)$, with distance to the nearest integer. SpeedEnvelope, Section 2, gives $\omega\gg H_\mu^2$ with absolute constants. On the full grid of nonzero fractions $j/m$, the cycle averages are precisely those used here, up to a permutation by negation. We show
$$
                            \sum_{\mathcal R\ne0}\ell H_\mu^{-4}\ll m . \tag{5}
$$
This includes small $m$ by increasing the constant. Indeed $H_\mu\gg1/\log(2m)$ because an orbit visits $[1/2,3/4)$ at least once within $2\lceil\log_2 m\rceil+2$ consecutive phases, by the binary digit argument of SpeedB.

Take $N=\lfloor\log_2 m\rfloor$. For cycles with $H_\mu<1/128$, the expected number of changes among the first $N$ binary digits of a uniform starting fraction on the cycle is at most $8H_\mu(N-1)$. At a change the corresponding rotated fraction is in $[1/4,3/4)$, and rotation preserves the distribution. At least half of these fractions therefore have at most $(N-1)/8$ changes. There are at most $2\sum_{j\le(N-1)/8}\binom{N-1}{j}=O(2^{2N/3})$ such words. For example weight the sum by $(1/7)^j$ and use $7^{1/8}(1+1/7)<2^{2/3}$. Each word holds at most three grid fractions. Thus at most $O(m^{2/3})$ fractions are on these cycles, and their whole contribution to (5) is $O(m^{2/3}\log^4(2m))=O(m)$. The remaining fractions each cost a bounded amount. This proves (5).

Sum the first estimate in (1), use (5), and add the single zero class. The long-cycle assertion follows from [GroupSpeed](../comparison/GroupSpeed.md) and $|a_0|\le b/5$. $\square$

The bound is uniform over external drifts, and the arguments permit different placements for different labels. The number $m$ in (1) counts phases and may exceed the number of labels by a large factor. The full meeting criterion is still open. The [integer checks](../comparison/verify_radix_counts.py) verify the block parameters, phases, resets and the counting inequalities.
