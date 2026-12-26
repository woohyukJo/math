# Rotations of a cluster of exits and tilings of a cycle

Write $b-1=D=2^\alpha m$ with $m$ odd, $s=s_b$, and $T_d(x)=x+s(x)+d$. Fix a sufficiently large base and a nonzero doubling cycle $\mathcal R$ modulo $m$, indexed as $\chi_i=2^i\chi_0$ with $i\in\mathbb Z/\ell\mathbb Z$. Let $A$ be a fixed integer and use
$$
               H=Dh,\qquad J_h=b^h+H-A .
$$
For $1\le a\le h$, $a\equiv1-A\bmod D$, put
$$
 V_h(a)=A_{\mathcal R}(a,(J_h-a)/D),\qquad r_h(a)=|V_h(a)|
$$
using [NaturalRanks](NaturalRanks.md). Thus $V_h(a)$ consists of first exit offsets from the whole natural entry interval below $J_h$. Its phases are $x+2-A\bmod m$.

For $T\subseteq\mathbb Z/\ell\mathbb Z$ let $\kappa(T)$ be the minimum number of colors on the cycle such that **each translate of $T$ has pairwise different colors**. Equivalently color the graph that joins indices whose difference is in $(T-T)\setminus\{0\}$. A nonempty $T$ tiles the cycle if disjoint translates of $T$ cover the cycle.

## 1. The restriction

Take $N\le h\le2N$, and real parameters
$$
          \log_b N\le W<M\le N^{1/3},\qquad M/W\longrightarrow\infty .
$$
Fix a constant $C_1>0$. For all but $o_b(N)$ of the heights in this interval, simultaneously for all eligible $a_-\le W$ and $M\le a_+\le N$, the following holds. Form the set of phase indices
$$
       T=\{i:\exists x\in V_h(a_-),\
             |x-H|\le C_1 W,\quad x+2-A\equiv\chi_i\bmod m\}.
$$
Then
$$
              \boxed{\qquad |T|\le\kappa(T)\le r_h(a_+) .\qquad} \tag{1}
$$
There is at most one member of this cluster per phase. In particular
$$
               |T|\left\lceil\frac{\ell}{r_h(a_+)}\right\rceil\le\ell .
                                                               \tag{2}
$$
If the cluster is the entire smaller image and the two ranks agree, then it has a phase set that tiles the cycle and
$$
                            r_h(a_-)\mid\ell . \tag{3}
$$
Constants can depend on the fixed base, cycle, $A$ and $C_1$. No assumption on the distribution of the actual exits is made. In particular neither full coverage by a terminal table nor constancy of the rank is an assumption of (1).

The proof uses two separated sets of digits of the variable $H$. The first chooses the prefix and a region where a partition of the phases is fixed. The second selects a prescribed rotation within this region. The two sets of digits need only have bounded lengths at each test. This permits the ratio $M/W$ to tend to infinity arbitrarily slowly.

## 2. Lower and upper ranks in the same test

Take a positive $d\equiv2-A\bmod D$ with $d\le N^{1/3}$, and put $k=(J_h-d+1)/D$. Outside $O_b(N^{1/3})$ heights, simultaneously for all such $d\ge2$ the following holds:

* For $a_-\le d-1$, the first exit at $b^k$ under $T_d$ acts injectively on $V_h(a_-)$.
* For $a_+\ge d+D-1$, the same exit on **any** set of this label below $b^{k-1}$ has at most $r_h(a_+)$ values.

Indeed, for fixed $d$ use the domain below $b^{3N}$ at drift $d-1$. It contains all the entry intervals here and is below $b^{k-1}$ from the first tested height onwards. The initial rank is $O_b(1)$ by [LinearExits](LinearExits.md), and the rank on the fixed domain is nonincreasing in the exponent. At a tested $k$ its image contains every indicated $V_h(a_-)$ by the last-subblock inclusion of [ExitDigits](ExitDigits.md). Equality of ranks at $k,k+1$ makes the second child injective on this entire image. Distinct $h$ give distinct $k$ for fixed $d$, so only $O_b(1)$ cost a strict drop. This proves the first assertion by a union bound.

For the second assertion use the child with index $D-1$, counting from zero, in the block of drift $d$ and exponent $k$. Its drift is $d+D-1$ and its natural entry bound is exactly $J_h$. Every prescribed start reaches it in the right range because the previous child has drift one less. For fixed $h$ the sets $V_h(a)$ are nested increasingly with $a$ in its progression. This follows by taking the last subblock of the smaller-drift test as above. Thus the second assertion follows, with no need to discard a height here.

## 3. One power and one prefix

Use $L=b^p$ with
$$
                       C_2 W\le L\le M/2 , \tag{4}
$$
where $C_2$ is sufficiently large in terms of the fixed data. Set $U=\lfloor H/L^2\rfloor$ and consider
$$
                d_0=L-Dp-b,\qquad d=d_0-s(U).
$$
At the prefix $U$, i.e. on $U L^2+[0,L^2)$ at drift $d$, the map acts locally at $d_0$. We require
$$
                       s(U)\equiv A-2\pmod D , \tag{5}
$$
so $d\equiv2-A\bmod D$. For prefixes of size $O_b(N)$ we have
$$
                  W+1<d,\qquad d+D-1<M .
$$
This uses $s(U)=O_b(\log N)$ and (4).

Let $\epsilon_b$ be the width in [LinearRows](LinearRows.md) for this label at coefficient $b$, reduced below $1/(8b)$ if necessary. Suppose that
$$
       H=U L^2+i L+v,\qquad
       1\le i\le\epsilon_b L,\qquad
                \epsilon_b L/4\le v\le\epsilon_b L/2 . \tag{6}
$$
Choose $C_2$ large enough that $C_1 W\le\epsilon_b L/8$. Every clustered point lies in the indicated block and within the window at row $i$. Its first exit at $b^k$ under $T_d$ equals that of the local representative
$$
       U L^2+z_{j-i},\qquad
       0\le z_t<m,\qquad z_t+d_0\equiv\chi_t\bmod m , \tag{7}
$$
if its phase index is $j$. This is the correction by $-i$ of LinearRows. Both the input and the representative are in the same physical prefix block up to their meeting. Indeed the row indices are below $\epsilon_b L$, the step lengths in the block are at most $L+O_b(p)$ and the required number of steps is at most $L/b+1$. The local congruence in (7) agrees with the physical one by $U L^2\equiv s(U)\bmod D$. All these positions are below $b^{k-1}$ for large $N$.

For a fixed prefix $U$ and exponent $p$, color the $\ell$ indices $t$ by equality of the first exits of (7) at $b^k$. As $h$ increases within the prefix, the partition only coarsens. The representatives, $d$ and the prefix are fixed, whereas $k$ increases. Thus there are at most $\ell-1$ changes. When (6) holds at a height outside the exceptions of Section 2, there cannot be two clustered points of the same phase, and **the translate $T-i$ must have distinct colors in this partition**, which uses at most $r_h(a_+)$ colors.

## 4. A digit exclusion with a moving partition

Fix a subset $T$ and an integer $r<\kappa(T)$. We bound the number of heights outside Section 2's exceptions at which this $T$ is contained in some eligible cluster and some eligible upper rank is at most $r$. The same argument treats two points of one phase, for which every rotation is forbidden and no upper rank is needed. Only finitely many $T$ and $r$ are needed.

We can prescribe a forbidden digit pattern at each $p$ in (4) in two stages.

**Upper digits.** Work with the digits of $H$, starting at position zero. Given all digits above position $2p$, prescribe the digit at $2p$ so that (5) holds. This is possible since the digit enters the sum of the prefix with coefficient one. Now fix a constant number $c$ of the leading digits of the remainder below $L^2$, in positions $2p-c,\ldots,2p-1$. There are more than $\ell$ disjoint grid intervals so specified wholly inside
$$
                     [\epsilon_b L^2/4,\ \epsilon_b L^2/2]
$$
when $c$ is large enough. On at least one such interval the partition in Section 3 is constant on the eligible $H=Dh$ in $[DN,2DN]$, because there are at most $\ell-1$ changes. Choose such an interval. An empty interval also suffices for an exclusion. Its row indices automatically obey the bounds in (6) for large $p$.

If the partition has more than $r$ parts, the proposed upper rank is impossible anywhere on the chosen interval by Section 2. Otherwise select one residue $i_0\bmod\ell$ such that $T-i_0$ is not given distinct colors. Such a residue exists by $r<\kappa(T)$. In a vacuous interval or where the upper bound is already impossible use any $i_0$. The choices depend on the prefix and the selected interval, not on the actual remaining digits.

**Lower digits.** With the upper choice made, expose all digits above a short block around $p$. Choose fixed positive $u,v_0$ with $b^u>\ell$ and with a full $b^{-v_0}$ grid interval inside $[\epsilon_b/4,\epsilon_b/2]$. Specify positions $p,\ldots,p+u-1$ to make $i\equiv i_0\bmod\ell$. Then specify the next $v_0$ digits below $p$ to put the remainder $v$ in (6). The resulting word excludes the proposed cluster and upper rank irrespective of the unexposed digits. For a repeated phase every choice of $i_0$ gives exclusion.

To count rigorously, enlarge to the full digit interval $0\le H<b^n$ with $n=\lceil\log_b(2DN+1)\rceil$. Choices on prefixes outside the original range can be arbitrary. The counting law is now uniform independent digits. No conditioning on $D\mid H$ is required. We use $p$ in just the upper half of the interval of eligible exponents, shortened by a fixed number of positions at its ends. More explicitly, if the endpoints are $p_0,p_1$, take
$$
             \lceil(p_0+p_1)/2\rceil+c+u+v_0\le p\le p_1 .
$$
The number of choices tends to infinity. Retain exponents at a fixed spacing greater than $c+u+v_0+2$. All the upper blocks are disjoint, all the lower blocks are disjoint, and the upper blocks are entirely above the lower ones.

Read the upper blocks from highest to lowest, exposing intervening digits. At each there is conditional probability $b^{-(c+1)}$ of the prescribed choice. For $t$ tested exponents the number $Z$ of these successes is therefore binomial with parameters $t,b^{-(c+1)}$, by repeated conditioning. Next read the lower blocks in decreasing order. At each enabled block the conditional probability of exclusion is at least $p'=b^{-u-v_0}$. The probability of no exclusion is at most
$$
        \mathbb E(1-p')^Z=(1-b^{-(c+1)}p')^t=o(1).
$$
This bounds the desired count by $o_b(N)$, since the full digit interval has size $O_b(N)$. In fact the bound is $O_b(N(W/M)^{\delta_b}+N^{1/3})$ for some positive exponent depending on the fixed data. The same proof works for fixed ratios, retaining a constant factor in this bound. Taking the finite union proves (1) and the single-point assertion.

## 5. From a coloring to a tiling

If a coloring uses at most $r$ colors, one color class $C$ has at least $\lceil\ell/r\rceil$ elements. Since every translate of $T$ sees different colors, for any distinct $c,c'\in C$ the translates $c-T,c'-T$ are disjoint. This proves (2). If $r=|T|$ every color occurs once on every translate. Thus the sets $c-T$ for $c\in C$ partition the cycle, giving (3) and the tiling by reflection. Conversely, if $T$ tiles then $\kappa(T)=|T|$. Indeed a tiling $C-T$ by disjoint translates identifies $C$ with a set containing exactly one point of each translate of $T$. Each of the $|T|$ disjoint translates of $C$ in that tiling has this property. They are the color classes.

## 6. A second cluster near the origin

Here is a separate exclusion for the same images. Assume the coefficient $A'=A+D-1$ satisfies the row conclusion in [LinearRows](LinearRows.md). This holds in particular at $C$ and at $C+O((\log b)^c)$ for fixed $c$ in [HalfCell](HalfCell.md). Indeed $A'/b\ge5/6-o(1)$, and
$$
               2-U-A'/b=\omega-(A-a_0-2)/b\gg(\log b)^{-2}
$$
in the notation there. For the precise $L^{-2}$ margin in LinearRows one can use its proof with a fixed positive multiple of $L^{-2}$ as in [SpeedBRecords](../comparison/SpeedBRecords.md), since the error is $O(b^{-1/12})$. The lower frequency condition follows from $A'>0.8b$.

On a density-one set of $h$, simultaneously for all eligible $a\le h^{1/2}$, $V_h(a)$ cannot contain both
$$
                0\le x\le h^{1/2}\quad\text{and}\quad
                       |y-Dh|\le h^{1/2}. \tag{8}
$$
This uses no upper rank comparison at a second drift. Take $N\le h\le2N$, $N^{2/3}\le L=b^p\le N^{3/4}$ and $d=L-Dp-A'$. These drifts are congruent to $2-A\bmod D$. The first assertion of Section 2 applies with $O_b(\log N)$ exceptional heights, since there are only this many drift tests and each still has bounded initial rank at its exponentially large exponent.

For each desired $i_0\bmod\ell$, almost every $h$ in the interval has a tested power with
$$
           i=\lfloor H/L\rfloor\equiv i_0\bmod\ell,\qquad
                      0\le H-iL\le\epsilon_b L/2 .
$$
Indeed use the lower digit blocks of Section 4 alone, specifying the row residue conditional on the higher digits. There are $\gg_b\log N$ disjoint choices and each succeeds with conditional probability bounded below at the fixed base. Also $i=O_b(N^{1/3})<\epsilon_b L$. Take the finite intersection over all $i_0$. For points (8) choose the residue taking $x+d$ to $y+d$ by doubling. Rows zero and $i$ of LinearRows now give a meeting, contradicting injectivity. This proves (8).

Consequently if a terminal table has both early hits and bounded misses as in [LowerTerminal](../comparison/LowerTerminal.md), then at these heights a given small-drift image can receive listed exits from only **one** of the two types. This does not give coverage by the table.

The [integer checks](verify_exit_tiles.py) test the rank and prefix shifts, both stages of the digit choice, and the coloring criterion. An application to a constrained minimum rank is in [TileRanks](TileRanks.md).
