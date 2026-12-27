# First exits with drift nearly as large as the exponent

Let $b-1=D=2^\alpha m$, $m$ odd, $s=s_b$. For $T_d(x)=x+s(x)+d$ consider the permitted inputs $x\ge0$, $x+d>0$, with $x+d\bmod m$ on one nonzero doubling cycle $\mathcal R$ of period $\ell$. Use $B_{d,k}$ for the number of distinct first offsets at $b^k$ on this label from **all** such inputs below $b^{k-1}$. The smaller natural domain for $d>0$ uses $x<d+Dk$ and has rank $R(d,k)$ and image $A(d,k)$ as in [NaturalRanks](NaturalRanks.md).

Suppose the mean distance to an integer on the normalized negative stable cycle is bounded below by a positive constant. This includes any family of bounded periods and every family with $\ell\ge b^{3/4}$. Write $K=(\Xi+\Lambda)b/\log b$ as in [HarmonicSteps](HarmonicSteps.md). The new input here is the estimate at **every** large height in [SeparatingStates, (8)](SeparatingStates.md).

**Theorem.** For all sufficiently large bases there is an integer $r_b$ for this label with
$$
          \ell\le r_b\le\ell+o(\ell/\log b)
$$
such that, for every sufficiently large integer $k$ at this base,
$$
      \boxed{\qquad
        0\le d\le k-(b+2)\log_b k
                  \quad\Longrightarrow\quad B_{d,k}\le r_b .
                  \qquad}                                         \tag{1}
$$
In particular one can use $r_b=\ell$ for periods $O(\log b)$ under the moment hypothesis. The earlier bound of [ConstantExcess](ConstantExcess.md) has a smaller error for $d\le k^\gamma$ with $\gamma<1$ fixed. Here the drift may approach $k$ with a logarithmic gap. We will also give a family allowing drifts exponentially large in $k$ near selected powers.

## 1. A test available at every large height

Use the physical entrance list of SeparatingStates at $P=b^h$, $H=Dh$, with initial index $\lfloor0.93K\rfloor$ and size $M_h$ after coefficient $C$. Take all integers $q$ with
$$
 0.78b\le A_q=C-q+D-1\le0.80b,\qquad
             d_q=P-H-A_q-1,\qquad u=2h+2 .
$$
There are at least $b/100$ choices and $q\le0.4b$. As in [LinearExits, Section 1](LinearExits.md), the block of width $P^2$ with prefix $b$ at drift $d_q$ has coefficient $A_q$. The preceding ones, read backwards from that block, have coefficients $C-q,\ldots,C,C+1,\ldots,C+\lfloor0.93K\rfloor$. The first prescribed prefix in chronological order is at least two. Thus all natural inputs reach the list at a permitted stable offset, since they start below $P^2$ and the preceding steps have size $P+O_b(h)$.

Continue each list member through the blocks of coefficients $C-1,\ldots,C-q$. The entrance test at $A_q$ can fail for at most one $q$ per member by [RadixCount, Section 4](RadixCount.md). The succeeding members give at most $\ell$ different visits in that block. Therefore
$$
      \sum_q (R(d_q,u)-\ell)_+\le M_h,\qquad
              \min_q R(d_q,u)\le\ell+100M_h/b.                     \tag{2}
$$
By (8) of SeparatingStates, $\limsup_h M_h=o(K\ell)$. Taking $r_b$ to be the larger of $\ell$ and $\limsup_h\min_q R(d_q,u)$ gives the stated size. A bounded integer sequence is eventually at most its upper limit. Fix one successful $q$ for each sufficiently large height, writing $d_h^*=d_q$ and $J_h^*=d_h^*+Du$.

## 2. Using all digits of a prefix

If $a\ge1$ and an exponent $s_0$ satisfies
$$
       a<d_h^*,\qquad J_h^*\le J=a+Ds_0<b^u,                       \tag{3}
$$
then $R(a,s_0)\le r_b$. Indeed $1\le d_h^*-a\le D(s_0-u)$, so choose a prefix of length $s_0-u$ of this digit sum with nonzero last digit. Leading zeros are harmless. Every start below $J$ reaches the indicated block of width $b^u$, since the jumps are at most $J$ below $b^{s_0}$. The preceding block has prefix weight one less, so its final step is at most $d_h^*-1+Du<J_h^*$. This gives entry to the natural test at $d_h^*$, with the correct label by congruence of the prefix with its digit sum. Continuation preserves the rank bound. The argument spends just $\lceil(d_h^*-a)/D\rceil$ digits of the available prefix.

Apply (3) at $a=d+1$, $s_0=k-1$. All starts below $b^{k-1}$ reach the second child of the $k$th block at offsets below $d+D(k-1)$. Thus (3) bounds $B_{d,k}$ as well. In particular it suffices to have
$$
          d+1<d_h^*,\qquad J_h^*\le d+1+D(k-1)<b^u .               \tag{4}
$$
For example if $k=2h+5$ and $d=d_h^*-2$, then $d\sim b^h$ and (4) holds. This last example does not cover all drifts through that size at the same $k$.

To prove (1), choose $h$ least with
$$
                P\ge\sqrt k,\qquad P-Dh-b-2\ge d+1 .
$$
Then $h\le\log_b k+O_b(1)$ and $h$ tends to infinity. The first strict inequality of (4) holds, as does the last one because $b^u=b^2P^2\ge b^2k$. It remains to prove
$$
                 J_h^*=P+Dh+O_b(1)\le d+Dk+1-D .
$$
If $P/b<\sqrt k$ this is immediate. Otherwise the preceding height fails the drift condition, so $P\le bd+bDh+O_b(1)$. Hence
$$
                     J_h^*\le d+D\big(d+(b+1)h\big)+O_b(1).
$$
Now $k-d\ge(b+2)\log_b k$ leaves a margin tending to infinity. This proves (1), including the natural rank when $d>0$.

## 3. Consequences if the upper rank is attained

Suppose $r_b$ disjoint orbits exist at some fixed drift $e$ on this label. For every sufficiently large $k$ and $e<d\le k-(b+2)\log_b k$, the first exit at $b^k$ on the domain below $b^{k-1}$ then determines the **permanent** partition at $d$. Indeed the natural rank is at least $r_b$ by [ExitCertificate](ExitCertificate.md); at all larger exponents (1) still applies. The next natural domain fits in the current full domain. Thus all distinct exits stay distinct by the proof of [SaturatedRanks, Section 1](SaturatedRanks.md).

The same conclusion holds under (4) for all sufficiently large $h$, when $d>e$. On increasing $k$ the first two inequalities of (4) persist up to the start of (1). If $k$ is initially outside (1), then $k\le 2P$ since $d<P$ and $k$ is large. By exponent $2P$ the range of (1) applies, while $d+1+D(2P-1)<b^u$. Thus the two ranges overlap. In this argument $k\ge u+2$ by (4), so all domains and entry bounds used at the indicated powers fit.

In particular there is an absolute choice $c_b=10b$ such that for all sufficiently large $h$ and
$$
                    P+H+c_b\le J\le 2P
$$
the following single set $S_J$ works for the entire progression
$$
                   e+2\le d\le P-H-c_b,\qquad d\equiv J+1\bmod D.   \tag{5}
$$
Use $S_J=A(a,(J-a)/D)$ at the least $a>e$ with $a\equiv J\bmod D$. Its $r_b$ members stay pairwise disjoint **permanently** at every $d$ in (5). Indeed take $k=(J+1-d)/D$. Both $d-1$ and $d$ satisfy (4) at $k$ and all larger exponents up to the overlap, by the slack $c_b$. The image $A(d-1,k)$ contains $S_J$ by last-subblock inclusion at the same $J$, and equality follows by cardinality. The second child of the $k+1$ block at drift $d-1$ must act injectively on this set. Otherwise the full domain at $k$ could not preserve its $r_b$ different classes. This child has drift $d$, and $S_J$ lies below $b^{k-1}$. The permanent partition there proves the assertion. In fact its exit set at $b^k$ is exactly $S_{J+1}$, using the same last-subblock inclusion also at $J+1$. At $J=2P$ this notation uses the same definition at $2P+1$, for which all the estimates still hold.

Thus, in a saturated family with bounded periods, one can take starts below $P+Dh+O_b(1)$ which remain separate for all compatible drifts up to $P-Dh-O_b(1)$, with no exceptions in $J$ in the stated interval. This conclusion uses saturation. The exit bounds (1)–(4) do not.

The [checks](verify_linear_drifts.py) test the integer windows, the choice of prefix, the two children and exact containment at a common endpoint index. They do not infer saturation from finite ranks.
