# Two consecutive visits determine the block index up to two choices

Let $D=b-1$, $P=b^h$, $Q=P/b$, $R=Q/b$. Fix a nonzero physical doubling cycle of length $\ell$, and write $\mathcal P$ for the negative stable lift modulo $D$. Let $\sigma$ be the permutation of $\mathcal P$ given by doubling. Put $K=(\Xi+\Lambda)b/\log b$, using the distribution on $\mathcal P$. The full-cycle coefficients are $a_0,C$, with $\Delta=C-a_0=o(K)$. Use the list of physical blocks with coefficients $C+j$ for $j$ decreasing from $\lfloor0.93K\rfloor$ to zero, with the entrance convention in [UniformGrid](UniformGrid.md). A failure is a path which does not use the listed early table in block zero. Let $F_h$ be the number of distinct final first offsets of failures. This number can include an offset also reached by a path using the table.

Use the indices
$$
 I=\{\lceil0.80K\rceil,\ldots,\lfloor0.89K\rfloor\},\quad
 N=|I|-1,\qquad A=\lfloor1.35K\rfloor,\qquad
            t=\ell/\gcd(\ell,1+DQ).
$$
On the part before the hold in block $j\in I$, with depth $y_j$, consider
$$
            Z_{j,u}=y_j(uQ)+(j-u)Q.
$$
At the **first** visit with $\lfloor Z_{j,u}/Q\rfloor=A$ write $Z_j=Z_{j,u}$ and $p_j=j-u$. Let $\mathcal A_h$ denote the set of different integers $Z_j$ over all failures and all $j\in I$.

**Theorem.** For all sufficiently large bases, then all sufficiently large heights at each base, these visits exist, and
$$
              \boxed{\qquad
                 F_h\,N\min(N,t)\le 36\,|\mathcal A_h|^2 .
                     \qquad}                                       \tag{1}
$$
In particular even **one** failure requires $\gg\sqrt{K\min(K,t)}$ distinct values at a single specified index. The estimate uses every index in the interval of physical blocks. The values counted here are before the holds. The count takes no average over the height.

There is also the unconditioned bound
$$
                      |\mathcal A_h|=o(K\ell).                     \tag{2}
$$
When $t=\ell\le N$, the dependence on the error in (2) is squared in the bound on $F_h/(K\ell)$. The uniform little-oh alone does not exclude a single failure.

## 1. Locating the visit and recovering its clock

Write $w_j$ for the terminal depth of block $j$, so $y_j(0)=w_{j+1}$. By [HarmonicRuns, (2)](HarmonicRuns.md) and [UniformHarmonic](../comparison/UniformHarmonic.md), on every failure there is one hold in each of the indicated blocks. The input segment is positive up to the tentative hit. Uniformly for $p=j-u$ with $0.57K\le p\le j$,
$$
      \frac{y_j(uQ)}{KQ}=2(1-p/K)+o(1),\qquad
       \frac{\lfloor Z_{j,u}/Q\rfloor}K=2-p/K+o(1).
$$
Thus the indices start below $1.21K$ and reach above $1.42K$ before the hold. The step rule of [HarmonicSteps, (2)](HarmonicSteps.md) gives increments one except for at most one zero over this entire stretch. This proves existence and also the exact identity
$$
 A=j+\lfloor w_{j+1}/Q\rfloor+u-e_j,\qquad
                 2j=A+p_j+e_j-\lfloor w_{j+1}/Q\rfloor ,
                  \qquad e_j\in\{0,1\}.                            \tag{3}
$$
In particular $p_j/K=0.65+o(1)$. The terminal depths have $w_j/(KQ)=2(1-j/K)+o(1)$ by using the entrance to the next block.

We need two properties of a common visit, allowing different paths and indices.

* For each $Z$ the possible $p_j$ have diameter at most two.
* For each $(Z,p)$ the possible integers $\lfloor w_j/Q\rfloor$ have diameter at most two.

The first is the physical version of [SeparatingStates, Sections 2 and 5](SeparatingStates.md). For clarity, the phase at the cut is $Z+C-1\bmod D$. There is exactly one following hold, so the rotation orbit $r$ **after** the hold is fixed by this phase. Let $v=C-c_r$, $k_r=\min(2,v)$ for the first exact unit coefficient $c_r$ on that orbit. The held clock relative to the cut is strictly between $(p+v-k_r)Q$ and $(p+v)Q$. This uses the same proof as for index $\lfloor0.90K\rfloor$ in SeparatingStates, Section 5, since $w_j$ is bounded above and below by positive constant multiples of $KQ$ and the preceding depth stays positive. For two values $p,p+l$ with $l\ge3$, the larger one gives an initial depth lower by $lQ$ and a coefficient larger by $l$. The two depths keep that difference until the first tentative hit of $P$ on the first path. At clock $(p+v)Q$ the second retains at least $(b-l-1)Q+2b$ by complementation, since a loss of a fixed fraction of $Q$ is impossible at the fixed base. Above that pivot the new coefficient is $c_r+D$. By [SpeedB, part 1](../comparison/SpeedB.md) it hits $P$ within $(l+1)Q/b+1<Q$ further clocks, contradicting its lower time bound.

For the second property, subtract $uQ$ from time. The depth starts at $Z-pQ$ with coefficient $C+p$. The two continuations agree up to the earlier of their terminal times $(b-u)Q$. The time prefixes add exactly before that time, also on the negative formula involving the next clock. At the last step of the shorter path its input is positive since the final depth is $\gg KQ$ and fresh entries and single gains are $O_b(h)$. Thus the possible carry in the negative formula at that step does not matter. The hold is included at the same local input clock in both paths.

Between the two endpoints the depth can lose only $o_h(Q)$ at fixed base by [AnyStride](../comparison/AnyStride.md) on its complement below $P$. In particular the depth stays positive. There is no further hold. At the least multiple of $Q$ at or above the earlier depth, the excess in the remaining interval has upper coefficient at most $C+O(K)-b$ by removing the position pivot and the earlier ending clock. Its leading clock digit is $b-O(K)$ and the position digit is $O(K)$. This is at most $-\lceil D/2\rceil-3$. The ceiling in SpeedB gives peak $O_b(h)$ from any crossing or an initial zero. Consequently the two depths differ by at most $Q+o_h(Q)$, proving the second property.

Let a record mean $(Z_j,p_j)$. An ordered pair of records at $j,j+1$ now admits **at most two** integer values of $j$. Indeed in the right side of (3) only $e_j$ and the last floor are undetermined. Their combined range has diameter at most three and $2j$ is even. Given $j$ and the first record, the actual clock and depth at the visit are known, so the remainder of the entire list is determined. Hence the pair can be used at most twice if we take one realizing path per distinct final offset.

## 2. The number of different records forced by the phases

Give each record the following tag on $\mathcal P$:
$$
                     \xi(Z,p)=\sigma^{pQ}(Z+C-1\bmod D).
$$
If $\phi_j$ is the normalized phase at the start of block $j$, this tag is $\sigma^{jQ}\phi_j$. The relation $\phi_{j-1}=\sigma^{P+1}\phi_j$ follows from the $P$ clock advances and one hold. In particular consecutive tags satisfy
$$
                \xi_{j-1}=\gamma\xi_j,\qquad
                             \gamma=\sigma^{1+DQ}.                  \tag{4}
$$
All orbits of $\gamma$ have size $t$.

Choose one path for each final offset counted by $F_h$. Let $n_\xi$ count distinct records of tag $\xi$ in the entire list of visits. By Section 1, $\sum n_\xi\le3|\mathcal A_h|$. Let $M_\xi$ count the occurrences, on the chosen paths, of a pair at $j,j+1$ with first tag $\xi$. By (3)–(4),
$$
                        M_\xi\le2 n_\xi n_{\gamma^{-1}\xi}.
$$
On one orbit $\mathcal O$ of $\gamma$ let $f$ be the number of chosen paths using it. If $f>0$ then
$$
 \sum_{\xi\in\mathcal O}M_\xi=N f,\qquad
 \max_{\xi\in\mathcal O}M_\xi\le f\lceil N/t\rceil,\qquad
 \sum_{\xi\in\mathcal O}\sqrt{M_\xi}\le\sqrt2\sum_{\xi\in\mathcal O} n_\xi.
$$
The last inequality is the arithmetic-geometric mean inequality applied to neighboring tags. The sum of the square roots is at least $Nf/\sqrt{f\lceil N/t\rceil}$. Since $\lceil N/t\rceil\le2N/\min(N,t)$, we obtain
$$
             N\min(N,t) f\le4\left(\sum_{\xi\in\mathcal O} n_\xi\right)^2.
$$
Sum over the orbits and bound the sum of squares by the square of the sum. This proves (1).

## 3. Upper bound on the same set of visits

Use $G_Q$ as in HarmonicSteps, Section 4. The visits inside the chosen band are successive iterations of $G_Q$. In particular the first visit to $A-2$ and its predecessors are inside this band. Consider two cases.

If its remainder is at least $Q/2$, the next index is $A-1$, with value $A Q+z$. By (4) of HarmonicSteps the negative displacement satisfies
$$
                       -z/R=(2-A/K+o(1))K .
$$
Indeed at index $A-2$ the final normalized parameter is $2((A-2)/K-1)+o(1)$, and the last removal time divided by $KR$ is $2-(A-2)/K+o(1)$. The next application of $G_Q$ gives the visit at $A$. The grid estimate (2) of UniformGrid at index $A$ over an interval of $o(K)$ consecutive input cells gives $o(K\ell)$ outputs. Its residual parameter is near $0.70K$, bounded away from both ends. The error $O(\ell/(\beta^2\log b))$ there is $o(K\ell)$.

Otherwise the first visit at $A-3$ must have small remainder as well, since large remainders persist with increment one. Write $x$ for that remainder. It satisfies
$$
                 x/(K R)=\Phi^{-1}(1.35-1)-1.35+o(1).
$$
Indeed away from this separating value, the following remainder is at least $Q/2$ by HarmonicSteps, Sections 1–2. Even if the following step has increment zero, this implies a large remainder at the first visit to $A-2$. The argument uses the continuous inverse of $\Phi$ on the part strictly decreasing from one. Its displayed value after subtracting $1.35$ is strictly positive. Since the predecessor of the **first** visit to $A-3$ has index $A-4$, [SeparatingStates, (1)](SeparatingStates.md) in the all-cycle form of UniformGrid gives $o(K\ell)$ choices of this visit. There are at most four steps from it to the first visit at $A$. The number of outputs is bounded by the number of inputs since the first-visit rule is deterministic. This proves (2). $\square$

**Sufficient condition.** A bound $|\mathcal A_h|=o(\sqrt{K\min(K,\ell)})$ uniformly on a family of sufficiently large bases and all large $h$ with $t=\ell$ would exclude every failure there. One can prescribe this phase condition on an arithmetic progression of $h$ by [RecordRuns, Section 1](RecordRuns.md). The simultaneous merger of the early table by [PhaseBridge](PhaseBridge.md) can use the same progression. Thus this smaller bound would prove one meeting class per label in the family, for every drift. It is an additional condition.

The [integer checks](verify_adjacent_visits.py) cover the phase identity, the two-index bound, and the counting inequality on finite cyclic systems.
