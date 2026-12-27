# One rank and one partition on a rectangle of drifts and exponents

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, and $T_d(x)=x+s_b(x)+d$ with $d>0$. Use labels of $x+d\bmod m$ under doubling. The results below are simultaneous for **all labels in this base**. The exponents in the conclusion are finite; none of the assertions identifies an eventual partition at a given drift.

Write $\lambda$ for uniform measure on the unit circle and $\Lambda_*=\Lambda(\lambda)$ as in [RotationIteration](../comparison/RotationIteration.md). For each $p$ take the interval of consecutive integer drifts
$$
 \begin{split}
   \mathcal D_p&=\{ b^p-Dp-(A+D-1): A\in\mathbb Z,\quad
          0.04 b/\log b\le A+b\Lambda_*\le0.12 b/\log b\}.
 \end{split}                                                       \tag{1}
$$
For an input and a label at drift $d$, write $f_{d,k}$ for the first offset at $b^k$. Write $R(d,k)$ for the rank on the natural domain $0\le x<d+Dk$ on the label, as in [NaturalRanks](NaturalRanks.md). All uses concern admissible exponents. Put
$$
     H_1=\lceil b^{7n/4}\rceil,\quad H_{j+1}=b^{H_j},\qquad
                            K_j=b^{2H_j+2}.
$$
The parameter $n$ tends to infinity at the fixed base.

**Theorem (hand argument).** For every sufficiently large $n$, one can choose an interval of consecutive exponents $p$ inside $[n,3n/2]$ of length $\gg_b n^{2/3}$, and integers $j_1,j_2$ with
$$
            \tfrac13 n^{1/3}\le j_1<j_2\le n^{1/3},
                      \qquad j_2-j_1\gg_b n^{1/3},
$$
such that the following hold. Take **every** integer $d$ in the convex hull of the $\mathcal D_p$ on this interval, and every integer $K_{j_1}\le k\le K_{j_2}$.

1. On each label $\mathcal R$ there is one integer $r_{\mathcal R}$, independent of $d,k$ in these ranges, such that the natural rank and the number of distinct $f_{d,k}$ on all starts below $b^{k-1}$ both equal $r_{\mathcal R}$. These integers satisfy
$$
       1\le r_{\mathcal R}\le1+O((|\mathcal R|\log b/b)^2),\qquad
       \sum_{\mathcal R}(r_{\mathcal R}-1)=O((\log b)^2).            \tag{2}
$$
   The zero label has rank one. For every fixed external drift $e\ge0$, the number of permanent classes on $\mathcal R$ is at most $r_{\mathcal R}$ once $n$ is sufficiently large in terms of $e$.
2. At fixed $d$, equality of offsets defines the same partition by restriction as $k$ varies, on the full domains below $b^{k-1}$. For $d$ in any of the selected $\mathcal D_p$, **all** parts contain representatives $v$ with $0\le v<m$.
3. Let $d$ and $d+s_b(z)$ belong to the drift interval. Suppose $z$ is an integer with $0\le z<b^k$ and $2k+2\le K_{j_2}$. Translation of $x<b^{k-1}$ by $zb^k$ identifies the partition at local drift $d+s_b(z)$ with the partition on the translated interval at $d$, up to a bijection of the $r_{\mathcal R}$ parts. Use the largest exponent for the latter partition. All parts occur on both domains.

In particular the ratio of the largest drift to the smallest can be taken at least $b^{c_b n^{2/3}}$ with $c_b>0$. These conclusions use no control of the first minimizing exponent for an unrestricted minimum rank.

## 1. Making the drifts common

For $\ell=|\mathcal R|\ge b^{3/4}$ let $\mu$ be the distribution of the negative stable lift on division by $D$. The fractional part averages of every translate differ from $1/2$ by $O(b^{-1/5})$ by [GroupSpeed](../comparison/GroupSpeed.md), or by interval discrepancy and integration. Consequently for $f_0$ in RotationIteration,
$$
        f_{0,\lambda}(x+\delta)\le f_{0,\mu}(x)
                \le f_{0,\lambda}(x-\delta),\qquad
       f_{0,\lambda}(x)=1/2-x,\qquad \delta=O(b^{-1/5}).
$$
The inequalities persist at every iterate with **the same** shift. Indeed the rotation operator commutes with translation of the argument, by its velocity formula. It preserves pointwise order: compare a lower path for the larger function with an upper path for the smaller one at a strictly larger cost, using the strip comparison of RotationIteration, Section 1. Pass to the right limits in cost. The sign endpoints and then their limits are therefore within $\delta$. This proves
$$
              |\Lambda(\mu)-\Lambda_*|=O(b^{-1/5}).
$$
In particular $C=-b\Lambda_*+o(b/\log b)$ on all these labels by [FasterMargin](../comparison/FasterMargin.md). Also $\beta>1/2$ and $\omega$ is bounded below here, by [HalfCell](HalfCell.md). Thus every drift in (1) has the form in [RepresentativeTowers, (1)](RepresentativeTowers.md) on every such label, using $i=A-C$ which may depend on the label.

Take $s=\lfloor n^{1/3}\rfloor$. Delete a whole exponent $p$ if **any** drift in its interval has been deleted by RepresentativeTowers on any long label through stage $s$. There are $O_b(s)$ deleted exponents by its bound (2), since the number of labels is fixed. There remains an interval of $\gg_b n^{2/3}$ consecutive $p$.

For every retained candidate drift and $4\le j\le s$, the rank on the bounded representatives at exponent $K_j$ equals $R(d,K_j)$. Indeed $d+DK_j<X_j$ and the covering meetings in RepresentativeTowers occur by $Y_j<b^{K_j-1}$, with $X_j,Y_j$ there. Every representative belongs to the natural domain. For $\ell<b^{3/4}$ the same equality follows from [ProgrammedExits, (1)](ProgrammedExits.md) alone, since its allowance is one by integrality and $d\ll b^{3n/2}=o(\log_b^{(4)} K_4)$. This includes the zero label. On the long labels the same first-exit bound gives (2) at these exponents; the sum uses $\sum\ell^2\le b^2$.

## 2. Opposite ordering of the two parameters

For increasing drifts and decreasing stage numbers, ranks are nondecreasing in the following comparison. If $d<d'$, $i>j$ and
$$
               d'-d\ge i-j,\qquad
            K_j+d'-d\le K_i ,
$$
then
$$
                         R(d,K_i)\le R(d',K_j).                     \tag{3}
$$
Indeed $\psi(k)=k+\lfloor(b^k+1)/D\rfloor$ of NaturalRanks satisfies $\psi(K_j)>K_{j+1}$ for all these large exponents. Hence $K_i\le\psi^{d'-d}(K_j)$ and the propagation inequality applies.

Choose $m+2$ evenly spaced exponents from the retained interval of $p$, and one drift in each corresponding $\mathcal D_p$. Pair them in increasing order with $m+2$ evenly spaced stages in $[\lceil s/2\rceil,s]$ in decreasing order. Rounding can use the nearest integer throughout. All horizontal spacings are $\gg_b n^{2/3}$ in $p$, all vertical spacings are $\gg_b n^{1/3}$ in the stage index, and (3) applies successively. The sum of the ranks is bounded by $m$ since each label has rank at most its length by RepresentativeTowers or ProgrammedExits. Thus two consecutive pairs have equal sum. Each individual label has the same rank at those two pairs.

Denote these endpoints by $(d_-,K_i)$ and $(d_+,K_j)$, with $d_-<d_+$ and $j<i$. Discard the two endpoint exponents $p$ and use the convex hull of the remaining drift intervals between them. Choose $j_1=j+1$, $j_2=i-1$. For each drift $d$ in this hull and $K_{j_1}-2\le k\le K_{j_2}+2$, propagation gives
$$
                   R(d_-,K_i)\le R(d,k)\le R(d_+,K_j).               \tag{4}
$$
Indeed the gaps in drift exceed $s+3$ even allowing one unit on each side of the chosen drift interval, and are below $2b^{3n/2}$. The smaller target exponent difference in either comparison is at least the difference between consecutive stages minus two, much larger than the drift gap. The upper exponent bound follows by iterating $\psi$ at most $s$ times. This proves (4) also at $d+1$.

At exponent $k$, all starts below $b^{k-1}$ pass through the second child at drift $d+1$ with a natural input. Thus their exit count is at most $R(d+1,k-1)$ and at least the natural rank $R(d,k)$, which are equal. The asserted bound for any fixed $e$ follows from the placement in [ExitCertificate](ExitCertificate.md): the tested drift tends to infinity, so any fixed finite set at $e$ fits in the earlier part of the placement. A pairwise disjoint list has to give distinct exits.

## 3. Consistency and translation of parts

On consecutive $k,k+1$ in the rectangle the natural domains have the same partition by restriction by NaturalRanks, Section 1, using the common second child at $(d+1,k-1)$. Indeed $k+1\le\psi(k-1)$ for these orders. Since the earlier natural inputs already give all parts of the larger full domain, the same assertion holds on all $x<b^{k-1}$. For each such $x$, use an earlier natural input with the same exit at $b^k$. Their continuations agree. This proves the claim throughout the interval by chaining. At a retained candidate drift all the bounded representatives together already give all the parts at $K_{j_1}$ by Section 1. Their distinctions persist.

For the last assertion use the partitions at the largest exponent in the rectangle to color physical starts. In $zb^k+[0,b^k)$ the local dynamics is $T_{d+s_b(z)}$ and the label agrees. Equality at the local first exit implies equality of physical colors, since the first exiting step has the local drift and the whole translated computation fits below the final cutoff. Thus the physical colors on the translated interval are obtained from the $r_{\mathcal R}$ local parts by a function.

For $z>0$ take one physical start of each color below $b^{k-1}$, available by the full rank at $k$ and consistency. All their trajectories reach this translated block at offsets below $b^{k-1}$. Indeed the steps before the block are at most $d+2Dk<b^{k-1}$. Thus all $r_{\mathcal R}$ colors occur there, so the function is bijective. For $z=0$ this is consistency. The same argument identifies **actual membership**, not just the size of the partition. $\square$

One immediate restriction is that any two bounded representatives on a selected drift that remain distinct at the first exponent stay disjoint through the last one. An argument forcing a later collision at one such drift within this interval would restrict the corresponding rank. We have not shown that the ranks in (2) are all one.

The [checks](verify_common_rectangle.py) test the two coordinate thresholds for the base parameters, the monotone choice of equal ranks, and translation of partitions in finite iterations.
