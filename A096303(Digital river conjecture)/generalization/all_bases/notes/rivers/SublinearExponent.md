# A sublinear dependence on the radix in the exponent of the class bound

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for $e\ge0$. Write $R_b(e;X)$ for the number of meeting classes of permitted starts up to $X$, allowing different iteration counts at a meeting. Use the iterated logarithm with tower $B_0=1$, $B_{j+1}=b^{B_j}$, and put
$$
 H_X=1+\log(2+e+\log_b^* X).
$$

**Theorem.** For every $\epsilon>0$, for all sufficiently large bases $b$,
$$
 \boxed{R_b(e;X)\ll_{b,\epsilon} H_X^{\epsilon b}
          \qquad(e\ge0,\ X\ge1).} \tag{1}
$$
Equivalently, the least nonnegative integer exponent for a bound of this form with a constant depending only on the base is $o(b)$ as $b\to\infty$. Existence of such an integer for the other bases is already given by [SparseClocks](SparseClocks.md).

The change from the exponent $57D$ there, or $4D$ for $b\ge11$ in [ModularWords](ModularWords.md), comes from choosing the cost separately for each label. We can bring the cost for crossing and the cost for a bounded comparison within $o(b)$ of each other. The proof does not give a uniform constant in $b$. In particular (1) does not imply a finite bound independent of $X$ at a fixed radix.

## 1. Choosing the two costs

Fix a physical doubling label $\mathcal R$ modulo $m$. Use its stable lift modulo $D$, consisting of multiples of $2^\alpha$, and **negate** that lifted cycle. For this comparison cycle let $\Lambda_b$ be the threshold of [AllDepthThreshold](../comparison/AllDepthThreshold.md). Choose
$$
 \eta=\min(1/16,\epsilon/8),\qquad
 \delta_-=\lfloor b(\Lambda_b-\eta)\rfloor,\quad
 \delta_+=\lceil b(\Lambda_b+\eta)\rceil,\qquad
 p=\delta_+-\delta_- .
$$
Here $1\le p\le2\eta b+2$ and both costs have absolute value at most $2b$, since $-1\le\Lambda_b\le1/2$. For large $b$ these two costs give, respectively, the all-depth lower and upper conclusions, uniformly in the cycle.

For $P=b^h$ with $h$ sufficiently large for this fixed base and margin, set
$$
 d=P-Dh-1+\delta_- .
$$
For any fixed $C>0$, among inputs $0\le X_0<P+Ch$ with $X_0+d$ on the stable physical cycle modulo $D$, we have the local bound
$$
 \#\{T_d^P(X_0)\}\ll_{b,\epsilon,C} h^{p+3}. \tag{2}
$$
The count here is at a common number of ordinary steps.

## 2. Recording the path

Set aside the $O_{b,C}(h)$ possible inputs at or above $P$, together with the $O_b(1)$ for which $0\le P-1-X_0<\max(0,\delta_-)$. On every remaining path start with
$$
 w_i=(i+1)P-1-X_i,\qquad X_i=T_d^i(X_0).
$$
Until $w$ leaves $[0,P)$ it has
$$
 w_{i+1}=F(w_i)+1-\delta_- -s(i),\qquad
 w_i-i-\delta_-\equiv-(X_i+d)\pmod D .
$$
In particular the initial count in AllDepthThreshold is nonnegative by $w_0\ge\delta_-$. The lower conclusion forces $w_t\ge P$ by some $1\le t\le P$, without earlier negative value. At the first such time use $r_t=w_t-P\ge0$. Its size is $O_b(h)$ by the last step.

Put $r_i=iP-1-X_i$ and $y_i=-1-r_i$. The two possible rules, while the input is in the indicated strip and $i<P$, are
$$
 \begin{array}{ll}
 r_{i+1}=F(r_i)+1-\delta_- -s(i-1),&0\le r_i<P,\\
 y_{i+1}=F(y_i)+\delta_- -1-s(P-1-i),&0\le y_i<P .
 \end{array} \tag{3}
$$
Each switch of sides gives a fresh entry $O_b(h)$, and the phase of $r_i$ at clock $i-1$ is still $-(X_i+d)$ in the shifted comparison coordinates. Every nonnegative $y$ portion from such a fresh entry has peak $O_b(h)$ by [AnyStride, (2)](../comparison/AnyStride.md) on a decreasing clock at a coefficient fixed with the base.

Mark all $q\ge0$ with $s(q)\le p$. Record at the first $i\ge t$ with $i-1$ marked, or at $P$ if earlier. If there are intervening updates, they lie in a single open gap of unmarked arguments following a mark $j$. As shown in [SparseClocks, Section 2](SparseClocks.md), $s(j)=p$ and $s(q)=p+s(q-j)$ everywhere in this gap. Indeed, if $s(j)<p$ its successor is marked. Otherwise adding from zero in the trailing zero positions and then increasing the last nonzero digit gives this identity until that digit overflows, at which point the new number is marked.

On this gap the first rule of (3) has cost $\delta_-+p=\delta_+$ and clock $(i-1)-j$. Its phase remains unchanged because $j\equiv p\bmod D$. Apply the arbitrary-entry upper bound of AllDepthThreshold with
$$
 r=\max(h_0,\lceil\log_b(C_b(1+h))\rceil),
$$
where $h_0$ is the fixed floor exponent in that theorem and $C_b$ covers the fresh entries. Each nonnegative $r_i$ portion before the record has peak $O_b((1+h)^3)$. These bounds validate both strips by first crossing, since this is $o(P)$. Thus at the record there are at most $O_b(h^3)$ possible values for each possible time.

There are at most $\binom{h+p}{p}$ marked arguments below $P$, by distributing up to $p$ units among $h$ digits. Include one extra terminal time. Each recorded time and position determines the output at time $P$, irrespective of later signs. This proves (2). The larger entry estimate costs three powers of $h$ here. No optimization of this fixed number is needed.

## 3. Returning to the fixed physical drift

First advance all starts by $\alpha$ steps at $e$, so their shifted residues are stable. They now lie below $X'=2^\alpha(X+e)+1$, since $T_e(x)+e\le2(x+e)$. The label is unchanged and the same original meeting classes are represented.

Use $M_j$ and $J_0(X')$ of [SparseBoundary](SparseBoundary.md), so $s(M_j)=j$, $F(v)\le M_j+j$ for $0\le v\le M_j$, and $J_0(X')=\log_b^*X'+O_b(1)$. For a sufficiently large constant $C_b'$ choose
$$
 h=\lceil\log_b(2(J_0(X')+e+C_b'))\rceil,\qquad
 P=b^h,\quad Q=b^{2h+2}.
$$
The constant may incorporate all fixed thresholds after $\epsilon,b$ are chosen. We have $d\ge J_0(X')+e$ for every label and $h\ll_{b,\epsilon} H_X$, using $\log_b^*X'\le \log_b^* X+e+O_b(1)$.

For each label separately take $Y=M_{d-e} Q$. All starts under consideration precede it. The entry bound in [SparseClocks, Section 3](SparseClocks.md) gives offsets at most $d+D(2h+2)=P+O_b(h)$. Indeed for a last point $vQ+r$ below $Y$, $v<M_{d-e}$ and $s(v)+e\le M_{d-e}+d-v$, which gives the bound after one step. The local rule on this block is exactly $T_d$ and $Y+e\equiv d\bmod D$, so the local inputs are stable on the required label. All the next $P$ steps fit inside it by the bound
$$
 P+O_b(h)+P(d+D(2h+2))<Q .
$$
Hence (2) bounds the classes of this label. We may sum even though different labels used different placements. For sufficiently large $b$, $p+3\le2\eta b+5\le\epsilon b$. This proves (1). $\square$

## 4. A local rank consequence

For a single label the same estimate on the number of outputs holds at the first exit from a block of drift $d-1$ and exponent $2h+3$, on its natural entry interval as in [NaturalRanks](NaturalRanks.md). The first child of width $Q$ starts with all inputs below $P+O_b(h)$. Every path takes more than $\alpha$ steps in that child and supplies an offset below $P+O_b(h)$ to the second, whose drift is $d$. Its input therefore satisfies the stability requirement of (2). Distinct exits of the parent need distinct outputs in (2). This also works for a fixed enlargement of the original entry bound to $O_b(P)$, since its passage through the first child has the same exit bound. Thus the estimate can initialize the fixed-domain reductions of [CommonTransversals](CommonTransversals.md) separately for each label.

The [finite examples](verify_sparse_threshold.py) check the record and both recurrences at small powers. They make no assumption that small bases meet the asymptotic cost hypotheses.
