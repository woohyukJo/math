# Natural ranks and a dense set of admissible terminal heights

Use [RaisedCoefficient](RaisedCoefficient.md) at a fixed sufficiently large $b$, on one nonzero physical label $\mathcal R$ of period $\ell$. Write $D=b-1=2^\alpha m$, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. Let $C$ be the raised coefficient, $\delta=1-C$, and $\mathcal P$ the full stable lift of $-\mathcal R$.

We give a sufficient condition in which the eligible heights need only have **positive lower density**. In exchange there is a spacing condition on the early leads. The drift is allowed to depend on the pair to be merged. The argument uses a common set of first exits before choosing the pair or the next drift.

## 1. The early table at the raised coefficient

For $P=b^h$ use clock-zero through clock $\lfloor\sqrt b\rfloor$ starts of height at most $h^{12}$ in the comparison
$$
       x(i+1)=F(x(i))+C-s(i),\qquad x(i)-i+C-1\equiv2^i p\bmod D,
                         \quad p\in\mathcal P .
$$
Require nonnegative count, that is $x(i)=i+\delta+d_i+Dn_i$, with $d_i$ the representative in $[0,D)$ and $n_i\ge0$ at entry. By [FasterMargin](../comparison/FasterMargin.md) all such paths hit $P$ by $P$, with no lower exit. They also attain each $jQ$, $1\le j<b$, by its own clock, where $Q=P/b$. Write $(\tau,w)$ for the first-hit pair at $P$, and $\xi=2^Pp$ for its deadline tag. By RaisedCoefficient all pairs lie in a fixed finite rectangle with $\tau\ge1$.

**Lemma.** For all sufficiently large $h$ there is precisely one early pair for each $\xi\in\mathcal P$, independent of $h$. This table covers every arrival treated by the final block in RaisedCoefficient.

To prove it consider the two intermediate levels $jQ$ with $j=b-2,b-1$. At the corresponding clocks the excess $x(jQ)-jQ$ is at most $O_b(h)$ by the upper cell estimate of [FirstUnitCoefficient, Section 1](../comparison/FirstUnitCoefficient.md). No such level can be reached before its own preceding cell. On any subsequent fall below the level before its clock the deficit is at most $D(h-1)+O_b(1)$ initially. It is at most $D(h-1)+o_b(h)$ thereafter by the decreasing-clock bound of [AnyStride](../comparison/AnyStride.md). Indeed until leaving the deficit chart the rule at time $t<jQ$ is $v'=F(v)-C-s(jQ-1-t)$ for $v=jQ-1-x$, since a hit occurred in the last $Q$ clocks. This also justifies the chart range by first crossing.

After removing $jQ$ in both coordinates, the signed rule on a negative input $z$ at local time $t$ is
$$
             z'=z+D(h-1)-1-s(-1-z)+C-s(t).
$$
It gives a nonnegative input at clock one, or leaves negative magnitude $o_b(h)$ followed by a large nonnegative input at clock two. A nonnegative input within these clocks gives a nonnegative count by clock $\lfloor\sqrt b\rfloor$ or a short lower exit followed by a large entry, as in RaisedCoefficient, Section 2. Indeed $s(t+1)=s(t)+1$ on these early clocks. All heights at this restart are $O_b(h)$ and therefore within the smaller polynomial floor. After reaching nonnegative count the comparison is exact and nonnegative to the next hit. It cannot have reached that hit during the initial bounded number of clocks.

Thus each terminal pair is also in the preceding table by projecting the last cell. The nested finite lists stabilize. Each pair in the stabilized table has a predecessor in the same table at $(b-1)Q$ by the projection from $(b-2)Q$. From this predecessor the transfer to the terminal pair is the signed rule of [RecurringPassages, Section 2](RecurringPassages.md) at order $h-1$. The input stays within its domain by the preceding deficit estimate and the nonnegative restart. The transfer is deterministic and surjective, hence a permutation for every sufficiently large order. The collisions of Section 3 there force uniqueness for each tag. Every tag is available by choosing a fixed sufficiently large initial count at the appropriate phase. This proves the lemma. The physical entries in block zero use the same early nonnegative count after a possible lower exit or an initial reset, by RaisedCoefficient, Sections 2–3.

Let $E$ be this table of $\ell$ pairs. For $i=(\tau_i,w_i)\in E$ put
$$
                  \chi_i=2^{\tau_i}(1-C-\tau_i-w_i)\pmod m .
$$
These phases on first arrival above the physical cut are all distinct, since they are the negatives of the deadline tags projected modulo $m$.

## 2. Good heights and a spacing criterion

Use $H=Dh$ and $J_h=P+H-C$. Call $h$ good if for every positive $a\le P/2$ with $k=(J_h-a)/D$ integral, all starts of this label below $J_h$ at drift $a$ visit one of
$$
                         b^k-\tau_i P-1-w_i,\qquad i\in E ,
$$
before crossing $b^k$. The last blocks have the required drifts, because $a+D(k-2h)=P-H-C$. The starting positions are below $2P$ and the jumps before the cut are bounded by $J_h$. Thus excluding all exceptional entrances of [RecordRuns](RecordRuns.md) suffices for goodness. By [IntermediateCounts, Section 4](../comparison/IntermediateCounts.md) positive lower density follows, for example, under the conditions there that all gaps are at most one and $s_1<K_0$.

For each pair of elements in $E$ order them so that $\tau_i\le\tau_j$, and set $q_{ij}=\tau_j-\tau_i$. Their allowed ratios form the finite set
$$
    V_{ij}=\{k/q_{ij}: 1\le k<q_{ij},\quad 2^k\chi_i=\chi_j\bmod m\}.
$$
Use the empty set when $q_{ij}\le1$. For $2\le r\le\ell$ define $d_r$ to be the minimum lead diameter among the $r$-element subsets of $E$. Define $w_r$ to be the maximum, over such subsets, of the length of the largest open interval in $(0,1)$ missing every allowed ratio of its pairs. Then
$$
                   w_r\le\min(1,\ell/d_r), \tag{1}
$$
using the bound one if $d_r=0$. Indeed take the pair of extreme leads. Its permitted numerators form one congruence class modulo $\ell$.

**Theorem.** Suppose the good heights have positive lower density. If $q\ge2$ pairwise disjoint orbits occur on the label at some fixed drift, then $q\le\ell$ and
$$
                              \sum_{r=q}^{\ell} w_r\ge1 . \tag{2}
$$
In particular the following lead test suffices for coalescence on the label at every fixed drift:
$$
                          \sum_{r=2}^{\ell}\min(1,\ell/d_r)<1 . \tag{3}
$$
For instance, it suffices that the minimum pairwise separation of leads exceed $\ell\sum_{j=1}^{\ell-1}1/j$. No such separation is assumed to be automatic.

## 3. A family of rank bounds

Use $R(a,k)$ for the natural rank of [NaturalRanks](NaturalRanks.md). For $0<v<1$ put
$$
 \beta(v)=\frac{2v}{D(1-v)},\qquad
 r(v)=\liminf_{a\to\infty}
 \min_{\substack{1\le k\le b^{\,b^{\beta(v)a}}\\
                      a+Dk\le b^k}}R(a,k).
$$
The function is integer-valued, nonincreasing, and satisfies
$$
                             q\le r(v)\le\ell . \tag{4}
$$
For the lower bound place a chosen exit test at the original drift using [ExitCertificate, Section 1](ExitCertificate.md). Every sufficiently large drift in the test covers the prescribed finite starts, regardless of the exponent. For the upper bound take unbounded good heights with $a$ within $D$ below $P/3$ in the required residue for $k=(J_h-a)/D$. Each early point gives a single first exit. The exponent is $O_b(a)$.

Take any two points $v_1<v_2$ in an open interval where $r(v)=r$ is constant. We show that some $r$-element subset of $E$ misses every pairwise test in $(v_1,v_2)$. Suppose instead that every such subset admits one. Keep just this finite collection of allowed tests, and choose
$$
          \beta(v_1)<c'<\min\{\beta(v):v \text{ in the collection}\}.
$$

There are arbitrarily large witness drifts $w$ with an admissible $k_w\le b^{\,b^{\beta(v_1)w}}$ and $R(w,k_w)=r$. Also every admissible pair $(a,k)$ with sufficiently large $a$ and $k\le b^{\,b^{\beta(v_2)a}}$ has rank at least $r$, by the integer liminf at $v_2$.

For such $w$ choose a good $h$ in
$$
                 \varepsilon b^{c'w}\le h\le b^{c'w}
$$
where $\varepsilon>0$ is fixed and sufficiently small for the lower density. Require also that all the tests in the collection succeed as in [IntermediateLag, Section 5](IntermediateLag.md), with $X=Dh$ and drift residue $2-C$. This is possible because the union of their exceptional sets has density zero. The logarithmic drift formula in that note gives for each test at ratio $v$
$$
            d_v=(1+o(1))\frac{c'w}{\beta(v)},\qquad
            d_v<w-\epsilon' w,\qquad
            \beta(v_2)(d_v-1)>c'w+\epsilon'w \tag{5}
$$
for some fixed $\epsilon'>0$ and large $w$. The same $h$ works even though the drifts may differ. The two phases in a test are those at the actual offsets above the cut since $d_v\equiv2-C\bmod D$.

## 4. Choosing the pair from a common image

Choose $a_*$ within $D$ below $(1-\epsilon'/2)w$ in the residue class $J_h\bmod D$, decreasing $\epsilon'$ in (5) if needed. Put $k_*=(J_h-a_*)/D$. Then
$$
 k_w+w-a_*\le k_*\le\psi^{w-a_*}(k_w),\qquad
            \psi(t)=t+\lfloor (b^t+1)/D\rfloor .
$$
Indeed $\log_b k_*=h+O_b(1)$ and $c'>\beta(v_1)$ give the first inequality. For the other, $b^{k_w}\ge w$, so four or more iterates of $\psi$ exceed $b^{\,b^{c'w}+O_b(1)}$ for large $w$, and $w-a_*$ grows linearly. NaturalRanks gives $R(a_*,k_*)\le r$, while the lower bound at $v_2$ gives equality. The common image $S$ at $(a_*,k_*)$ is a set of $r$ distinct offsets coming from good-height pairs in $E$. Select one pair per offset to form an $r$-element subset.

By assumption this subset admits one of the tests, say at $v$. Write
$$
                a=d_v-1,\qquad k=(J_h-a)/D>k_* .
$$
These exponents are integral since $d_v-1\equiv1-C\equiv J_h\bmod D$. All starts of the natural test at $(a,k+1)$ are below $b^k$ since $J_h+D<b^k$. Just before $b^k$, the last interval of width $b^{k_*}$ has effective drift
$$
                    a+D(k-k_*)=a_* .
$$
Its preceding interval has drift $a_*-1$ and hence sends the starts into it at offsets below $J_h$. No interval can be skipped since the jump bound is far below $b^{k_*}$. Therefore the exits at $b^k$ form a subset of the **already chosen** $S$.

In the next interval of width $b^k$ the local drift is $a+1=d_v$. The selected two members of $S$ meet under this drift by IntermediateLag, well before the end of the interval. The offsets are $O_b(h)$ and the number of steps is $O_b(\log h)$, so the test fits. A subset missing one of the two already has size at most $r-1$. In either event $R(a,k+1)\le r-1$. But (5) places this exponent within the budget at $v_2$, contradicting the lower bound. This proves the missing-ratio assertion.

Since a nonincreasing integer function with range contained in $[q,\ell]$ is constant on intervals whose lengths sum to one, the length at value $r$ is at most $w_r$. Indeed take the supremum over the two interior points $v_1,v_2$. This proves (2), and hence (3). $\square$

The [finite checks](verify_rank_intervals.py) test the congruence of the ratios, the diameter bound and the comparison of a common image with the next block. Neither the density nor the spacing assumption is inferred from a computation.
