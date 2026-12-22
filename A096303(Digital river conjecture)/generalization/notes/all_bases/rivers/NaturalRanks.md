# How a finite exit rank propagates to smaller drifts

Fix $b\ge2$, $D=b-1$, $m$ its odd part and a doubling cycle $\mathcal R$ modulo $m$. A start at drift $d$ belongs to this label if $x+d\bmod m\in\mathcal R$. Write $T_d(x)=x+s_b(x)+d$. Meetings may use unequal step counts.

For integers $d,k\ge1$ set
$$
 Q_k=b^k,\qquad J(d,k)=d+Dk .
$$
Call the pair admissible if $J(d,k)\le Q_k$. Let $f_{d,k}$ be the first position at or above $Q_k$ under $T_d$, minus $Q_k$, on all starts of the given label in $[0,J(d,k))$. Write $A(d,k)$ for its image and $R(d,k)$ for the size of that image. This is the entry interval of [ExitCertificate](ExitCertificate.md). Each exit offset lies in $[0,J(d,k))$ and belongs to the original label at drift $d+1$.

The input domain changes with the exponent. In particular, an equality of two successive ranks at fixed drift would by itself allow old exits to merge and new inputs to supply replacements. The common block below excludes that possibility in a specified range.

## 1. A full interval of exponents for one unit of drift

Define
$$
 \psi(k)=k+\left\lfloor\frac{b^k+1}{D}\right\rfloor .
$$
For every admissible $(d,k)$ and $1\le s<d$,
$$
 R(d-s,n)\le R(d,k)\qquad(k+s\le n\le\psi^s(k)), \tag{1}
$$
where superscripts on $\psi$ denote iteration. All the pairs on the left are admissible.

**Proof.** For one unit put $Q=Q_k$, $J=J(d,k)$. The upper limit is exactly the condition
$$
 J(d-1,n)\le Q+J .
$$
Every allowed start at drift $d-1$ either begins below $Q$ or starts in the next block at an offset below $J$. In the former case its first offset at $Q$ is below $d-1+Dk=J-1$. Both cases therefore pass through $[Q,2Q)$ with local drift $d$ and the right label. At $2Q$ all outputs are in $2Q+A(d,k)$. Since $Q_n\ge2Q\ge Q+J$, subsequent deterministic iteration proves (1), including the case of equality at the boundary. For $s$ units, compose. The intervals $[u+1,\psi(u)]$ for consecutive $u$ have no integer gap and the endpoints increase. This gives exactly the stated range. $\square$

**Persistence.** If $n<n'$ both lie in $[k+1,\psi(k)]$ and
$$
 R(d-1,n)=R(d-1,n')=R(d,k)=r ,
$$
then $f_{d-1,n'}$ restricted to the domain of $f_{d-1,n}$ has exactly the same partition into fibers as $f_{d-1,n}$. In particular **every** choice of one representative per earlier exit stays distinct up to and including the later exits.

Indeed both domains must use every member of $2Q+A(d,k)$ and each continuation must act injectively there. Otherwise the corresponding final rank would be smaller than $r$. Equality of outputs on the smaller domain at either boundary is precisely equality at $2Q$.

## 2. The minimum and partitions on its constant stretches

For each positive drift put
$$
 \rho(d)=\min_{k:\,(d,k)\ {\rm admissible}} R(d,k),\qquad
 K_d=\min\{k:R(d,k)=\rho(d),\ (d,k)\ {\rm admissible}\}.
$$
The minima exist by well-ordering and $\rho$ is nondecreasing by (1). This definition does not provide a finite stopping rule for finding $K_d$.

Suppose $a<d$ and $\rho(a)=\rho(d)=r$. If $R(d,k)=r$, then at drift $a$ every exponent in
$$
 [k+d-a,\ \psi^{d-a}(k)] \tag{2}
$$
has rank $r$. The partitions agree by restriction throughout (2).

Indeed equality follows from (1) and the minimum. For consistency, consider the last drop from $a+1$ to $a$. At drift $a+1$ all exponents in $[k+d-a-1,\psi^{d-a-1}(k)]$ have rank $r$. For each such $u$ the persistence assertion applies on $[u+1,\psi(u)]$. Consecutive intervals overlap since $k\ge2$ (as $d\ge2$) and $\psi(u)\ge u+2$ for $u\ge2$. Chaining the restrictions proves the claim.

In particular if $r\ge2$, the smaller domain of size bound $J(a,k+d-a)$ already has $r$ starts whose paths stay pairwise disjoint through the first crossings of $b^{\psi^{d-a}(k)}$. The ratio of scales here is controlled even when $k$ is very large.

## 3. An exact rule for losses

The following identity allows one to work with just the earlier exit set. Write $Q=Q_k$, $J=J(d,k)$ and choose $1\le s<d$ with $D\mid2s$. Put $a=d-s$. Suppose $U$ is a positive integer with digit sum $s$ such that every start below $UQ$ at drift $a$ enters $[UQ,(U+1)Q)$ at an offset below $J$. Define
$$
 n=k+(UQ+s)/D,\qquad Z=(U+1)Q .
$$
This is integral since $UQ\equiv s\bmod D$. We have $J(a,n)=UQ+J$ and $b^n\ge Z$ because $b^{n-k}\ge1+D(n-k)\ge U+1$. For a position $v$ use $E_{a,n}(v)$ for its first point at or above $b^n$ minus $b^n$, allowing zero steps. Then
$$
 A(a,n)=\{E_{a,n}(Z+z):z\in A(d,k)\}. \tag{3}
$$
In fact all inputs at drift $a$ pass through the block at $UQ$ at offsets below $J$. Conversely every such offset of the label is an allowed input **in that block** by the domain equality. The local drift there is $d$ and the shifted labels match. This proves equality of the sets at $Z$ and then (3).

Two prefixes satisfy the entry condition.

* For $s=Dt$ take $U=b^t-1$. Every previous block of width $Q$ has drift at most $d$, so its outgoing offset is below $J\le Q$ and no block is skipped.
* For general $s$ take $U=bM_{s-1}+1$ with $M_i$ from [ExitCertificate, Section 1](ExitCertificate.md). Its overshoot estimate is exactly the required entry condition.

The first choice has $Z=b^{k+t}$ and $n=k+t+(b^t-1)b^k/D$. Until reaching $2Z$ the continuation from $Z+z$ is $T_{a+1}$ on offsets. Since $b^n\ge2Z$ here, if $R(d,k)=\rho(a)$ the points of $A(d,k)$ must have disjoint paths at drift $d+1-Dt$ up to their first exits at $Z$. Otherwise (3) would contradict minimality at $a$. If the minimum at $d$ is constant back through many such drifts, the **same** exit set must survive all these choices.

The [integer checks](verify_natural_ranks.py) test (1), preservation of fibers and the first family in (3) against direct iteration. They neither compute the infinite minima nor rule out a minimum greater than one.


## 4. When a constant minimum gives permanent classes

The propagation also identifies what would have to go wrong if minimum exit ranks overestimated the number of permanent classes. Fix a drift $a\ge1$ and suppose $\rho(d)=r$ for every $d\ge a$. Suppose that for all sufficiently large $d$
$$
 K_{d+1}+d+1-a\le\psi^{d-a}(K_d). \tag{4}
$$
Then at drift $a$ this label has exactly $r$ permanent meeting classes.

For the upper bound, apply the finite certificate at $(d,K_d)$ to successively larger finite sets of starts at drift $a$. The cut in Section 1 of [ExitCertificate](ExitCertificate.md) tends to infinity with $d$, and each set is covered by at most $r$ exits. For the lower bound consider the intervals (2) with $k=K_d$. Their left endpoints $K_d+d-a$ are nondecreasing since $K_d\le K_{d+1}+1$ by (1) and minimality. Their right endpoints tend to infinity. By (4) they overlap successively. The rank $r$ partitions therefore agree by restriction through **all** sufficiently large exponents. Choose representatives for the $r$ parts at any one such exponent. An eventual meeting of two representatives would identify their exits at every boundary above that meeting, contradicting persistence.

In particular, if the minimum is eventually a constant $r>1$ but the conjecture holds, then for every $a$ in that constant range
$$
 K_{d+1}>\psi^{d-a}(K_d)-(d+1-a)
$$
infinitely often. This is a condition on jumps in the **first minimizing exponent**, not an estimate on how hard it is to compute it. Polynomial growth of $K_d$, or even a bound by a fixed number of exponential iterations in $d$, would rule out such jumps, since $\psi(u)\ge u+1$ and $\psi(u)\ge b^u/D$. Neither eventual constancy nor a bound on the minimizing exponents is assumed in the [density theorem](RankDensity.md).
