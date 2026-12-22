# How far the two-residue comparison persists when the coefficient changes

Write $b=3m+1$, $D=3m$, $M=b^2$, $s=s_b$, $F(x)=x+s(x)$. The arguments below are asymptotic as $m\to\infty$ and use the index in [the coefficient-one proof](OrderTwoReturn.md). Their conclusion also applies to the actual rivers with a large additive drift.

**Theorem.** Fix $0<\eta<1$. For every sufficiently large $b=3m+1$ and every integer $c$ with
$$
 |c|\le (1-\eta)\log_3 b ,
$$
consider
$$
 v_{i+1}=F(v_i)+c-s(i)+D\lambda_i,\qquad
 v_i-i+c-1\equiv \pm m\pmod D , \tag{1}
$$
where $\lambda_i$ may be any nonnegative integers. Let $E=d b^n$, $1\le d\le D$. From any nonnegative input $v_i<E$ with
$$
 i\bmod b\le m/2,\qquad v_i-i+c-1>0
$$
there is an upper exit $v_j\ge E$ by clock $j=E$, without any negative value before exit.

Thus both phases allow upper exit for every fixed coefficient once the radix is sufficiently large. The behavior at $c=0$ in radix ten, where one phase stays small, cannot persist at that same coefficient throughout this family.

## 1. A reverse estimate with a variable coefficient

For $R\in\mathbb Z$ put $a_R=\lfloor(3R-1)/2\rfloor$. Recall that the $a_R$ list the integers not divisible by three. Use $A_C(H)$ from [OrderTwoReturn.md](OrderTwoReturn.md), Section 2. Thus $x'\le F(x)+c_0-s(j)$ with $j$ decreasing, $c_0\le C$ fixed, $x\equiv j-c_0-1\pm m$ at each input and with the appropriate output residue. Fresh starts at most $H$ are permitted at any clock.

For every fixed $L>0$ and
$$
 0\le C\le (1-\eta)\log_3 b+O(1)
$$
we have, uniformly in this range,
$$
 A_C(LD)\le M/6+o(M),\qquad A_C(M)\le 7M/6+o(M). \tag{2}
$$
Rounding the floors up makes no difference.

To prove the first estimate use $z=x$. To prove the second use $z=x-M$ on nonnegative excursions. At $j=qb+t$, $D\ge t\ge0$, let $a=s(q)-c_0$ in the first case and $a=s(q)-c_0-1$ in the second. Then
$$
 z'\le F(z)-t-a,\qquad
 z=mK+t-1+a,\qquad K=a_R .
$$
For the second assertion this uses $s(M+z)\le1+s(z)$. An input $x<M$ can inject $z'\le 2D-2-t-a$. With $a$ replaced by any smaller congruent integer the same inequalities hold.

Put $C_*=\lceil C\rceil+1$. When $a\ge D-C_*-1$, replace it by the congruent value in $[D-C_*-1,2D-C_*-2]$ and call the block high. All other blocks have $-C_*\le a<D-C_*-1$. Every fresh entry or crossing in either argument has index at most a fixed even $J\ge6$, depending only on $L$. Indeed $mK\le LD+2+C_*$ at an ordinary fresh start, and $mK'\le2D-2(t+a)$ at a crossing in the second argument.

As in Section 1 of the coefficient-one proof, write $K=3l+\epsilon$, $\epsilon=1,2$, $l=\lfloor(R-1)/2\rfloor$. The index gains at most one per step, drops by at least one when $t+a\ge2m+l+2$, and preserves any even bound $R\le I$ while $t+a\ge m+I/2+1$. Re-entry can always be allowed by keeping a ceiling at least $J$. These rules hold while $l\le m+t+a-1$. All the bounds to be used have $R\le m+o(m)$ and $a\ge-C_*$, which verifies this condition by first crossing.

At block seams the change of $mK$ is $a_{\rm old}-a_{\rm new}-b$, always a multiple of $D$. It is less than $D$ even after the indicated replacements. Hence the index cannot increase. In a high block the drop condition holds throughout, because $l\le m/2+o(m)$ and $a\ge3m-O(\log b)$. Its endpoint has index at most $J$.

In a non-high block with $a\ge 2J$ and initial index at most $m$, the first $m$ steps bring the bound to $J$. Indeed at $t=3m-j$ while following the bound $m-j$ one has $l\le(m-j-1)/2$, giving the drop condition. The bound $J$ is preserved through the step $t=m-J$, and the remaining $m-J$ steps end at most at $m$.

It remains to bound successive blocks with $a<2J$. They occur in clusters of at most $C_*+2J$ blocks. Within a cluster $a$ drops by one at each transition: a larger change of prefix sum gives $a_{\rm new}\ge D-C_*-1$ and hence a high block. If the incoming index is at most $m+e$, $e\ge0$, put
$$
 d=e+2C_*+4 .
$$
During the first $m-d$ updates the index at step $j$ is at most $\max(J,m+e-j)$. For $m-j\ge d$ the inequality
$$
 m-j-C_*\ge\lfloor(m+e-j-1)/2\rfloor+2
$$
gives the required decrease until reaching $J$. At the end of this part take the least even $I\ge\max(J,e+d)$. Preserve $I$ through $t=m+I/2+1+C_*$ and then allow at most that many increases. The endpoint is at most
$$
 m+3e+6(C_*+J+2).
$$
Consequently, starting at $e=0$, the excess in any cluster is
$$
 O_L\big((C_*+1)3^{C_*+2J}\big)=o(m).
$$
This validates $d<m$ and the index conditions for all the intervening steps. The last block of a cluster either ends the word or is followed by a high block. A truncated first block is covered by allowing its fresh entry at index at most $J$. We have proved $R\le m+o(m)$ everywhere. As $a=O(b)$ after replacement,
$$
 z\le\tfrac32m(m+o(m))+O(b)=M/6+o(M).
$$
This proves (2). The factor 3 in the cluster estimate is the source of the base of the logarithm in the theorem.

We also need
$$
 A_C(D(p+2))\le2b^p \qquad(p\ge2). \tag{3}
$$
For this, first prove $A_C(b^r)\le b^{6r}$ by strong induction on $r\ge2$. The base follows from (2). At $r\ge3$ use the pivot $b^r$ and bound the excess by $A_{C+1}(Dr+C+1)$. When its floor is at most $M$, (2) still applies with the coefficient increased by one. Otherwise $r\ge b-1$ for large $b$. By induction $A_C(Dr+C+1)\le b^{6v}$ with $v=\lceil\log_b(Dr+C+1)\rceil$. Raising once by the proof of Section 3 of the coefficient-one note gives exponent $18v+2$ since $C+2<D$. This exponent is at most $r$ for large $b$ uniformly at $r\ge b-1$, by $v\le2+\log_b(2r)$. For (3) apply (2) when the floor is at most $M$. Otherwise $p\ge b-2$ and $6\lceil\log_b(D(p+2))\rceil\le p$. This proves (3).

## 2. Crossing several digits at once

Write $\delta=1-c$. A checkpoint means $v-i-\delta>0$. Then $v-i\ge m+\delta>0$ for large $b$. Suppose that clock and state are in different blocks of length $M$, and let $k\ge2$ be their highest differing digit. Use the next multiple $C$ of $b^k$ above $i$, with $H=Dk$. The common parent block of length $b^{k+1}$ has right endpoint $B$. We have $C+b^k\le E$.

Follow the trajectory until the clock reaches $C$. If the state reaches $B$ before then, stop that passage and start a new comparison at this later input, unless there has already been exit through $E$. The new input is far above its clock, still in a different $M$-block. Before this stopping condition, any $v\ge C$ has $s(v)=s(C)+s(v-C)$. Thus $r=C-v$, $x=r-1$ on the left, satisfies, with $i=C-u$ and $j=u-1$,
$$
\begin{aligned}
 x'&\le H-2-c-s(j)&&\text{on entering the left side},\\
 x'&\le F(x)-c-s(j)&&\text{while already there},\\
 x&\equiv j+c-1\pm m&&\text{on the left}.
\end{aligned}
$$
The term $-D\lambda_i$ only improves these upper bounds. The reverse estimates below keep all such $r$ below $b^k$, so the local identities hold throughout.

We claim a new checkpoint occurs by clock $C+\lfloor m/2\rfloor$, unless an earlier stop was prescribed. It suffices to reach $r\le0$ by this clock. Indeed $v-i-\delta\ge-m/2-\delta>-m$, forcing positivity by its residue. While $r>0$ at $C+j$, $0\le j\le m/2$,
$$
 r'\le r+s(r-1)+\delta-H+j. \tag{4}
$$

**Orders $2\le k\le20$.** By (2) with fixed $L=22$, $r\le M/6+o(M)$ before $C$. At $C+j$ put $r+j+\delta=mK$, $K=a_R$. For a positive displacement this must be a positive index, since $r+j+\delta>-m$. At $j=0$ the initial index is at most $m+o(m)$. As long as the index stays positive, (4) gives
$$
 K'\le2K-3k-3\left\lfloor\frac{mK-j-\delta-1}{b}\right\rfloor .
$$
Use $R_j\le m+o(m)-3j$ up to recovery. Then $l\le(m+o(m)-3j)/2$, so $m\epsilon-j-\delta-1-l>0$. The floor is at least $l$ and the next index drops by at least $2k-1\ge3$. The claimed bound follows inductively. The time to reach $r\le0$ is at most $m/3+o(m)$.

**Orders $k>20$ with $H+|c|\le M$.** By (2), $r\le2M$ on the left. The digit sum in (4) is at most $2D+1$. The decrease in $\lfloor m/2\rfloor$ positive-input updates would exceed $2M$.

**All larger orders.** Put $Y=H+|c|$, $p=\lfloor\log_b Y\rfloor\ge2$, $S=b^p$. If $Y\le100S$, round it up to a multiple $P$ of $S$. Otherwise take $P=bS$. In both cases $s(P)\le100$. Subtract the pivot $P$ from $x$ on nonnegative excursions. The coefficient increases by $s(P)$, and crossings inject at most $D(p+2)$. Hence by (3)
$$
 r\le1+P+2S\le (4+b/100)Y+1.
$$
This is below $b^k$, since $k\ge b-1$ and the bound grows linearly in $k$. The digit sum in (4) is at most $D(p+2)=o(H)$ uniformly here. Thus the decrease per step while positive is at least $H/2$, enough in $\lfloor m/2\rfloor$ steps.

In every case a crossing before $C$ from the left to the right can be followed by a new injection. This is why the reverse bounds allow arbitrary restarts. During a recovery no upper bound on a positive boost is needed.

## 3. Between the large boundaries

Consider an input at a checkpoint in the same $M$-block as its clock. Let $t=i\bmod b$. As long as the high prefixes agree put
$$
 v-i-\delta=mK,\qquad K=a_R=3l+\epsilon .
$$
The two-digit formula gives
$$
 R'=R+1-2\left\lfloor\frac{t+\delta+m\epsilon-l}{b}\right\rfloor+2\lambda_i . \tag{5}
$$
In particular a positive index loses at most one, and parity alternates. Starting at $t_0\le m/2$, take $n=\lfloor9m/10\rfloor$. In the first $n$ updates the index gains at least one per step. At the $j$-th step counted from zero,
$$
 t+\delta+m\epsilon-l
 \le m/2+j+|\delta|+2m-\lfloor j/2\rfloor < b
$$
by induction. These steps fit inside the units block. After that, through $t=\lfloor7m/3\rfloor$, every odd index gains at least one. Indeed the index stays at least $n$ by parity, so $l\ge(n-2)/2$ suffices for $t+\delta+m-l<b$. Thus at most one index is lost in total in this middle part. The remaining at most $2m/3+1$ updates of the units block cannot destroy positivity. At the next units block the argument restarts with $t_0=0$.

This reasoning is stopped as soon as clock and state occupy different $M$-blocks. Section 2 either reaches the target, moves to another such comparison at a strictly later clock, or supplies a checkpoint whose clock ends in a digit at most $m/2$. All states remain nonnegative. If a clock reaches $E$ with a checkpoint, its state already exceeds $E$. This proves the theorem. $\square$

## 4. A consequence for actual rivers

Keep the same $\eta$, take $b$ sufficiently large, and put
$$
 L=\lfloor(1-\eta)\log_3 b\rfloor,\quad P=b^h,\quad H=Dh,\quad d=P-H-L.
$$
Fix the radix first and then take $h$ sufficiently large. Consider the actual map $T_d(X)=F(X)+d$. Represent a point as $X=qP+y$ with $-P\le y<P$, using the following convention. Begin at $q=0$, $0\le y\le H+1$. Tentatively advance $q$ by one on each update. If $y'<-P$ keep the same $q$ and add $P$ to $y'$. We call this a repeat. If $y'\ge P$ one would have to skip a row.

**Corollary.** For every such start with $X+d\equiv\pm m$, no skip is necessary up to assigned row $(2L+1)P+1$, and at least $2L+1$ repeats occur before first reaching this row. In particular the number of visits beyond the assigned row count tends to infinity with the radix, for both starting residues.

**Proof.** For $q=\ell P+j$, $0\le j<P$, the nonnegative input gives
$$
 y'=F(y)-H-L+s(q)=F(y)+\ell-L-s(P-1-j).
$$
In the finitely many blocks under consideration $s(\ell)=\ell$. Every new entry from the negative side is at most $H+2L+1$. All nonnegative portions therefore have $y\le H+o(h)$ by the unrestricted reverse estimate $R_C(Y)=Y+o(Y)$ at fixed $b,C$, proved in [Note 02](../../papers/BeyondTernaryRivers/BeyondTernaryRivers.tex). Apply it successively over the blocks. The number of blocks depends only on $b$. A putative first skip before the specified row would violate this bound. The step at $q=(2L+1)P$ itself has $s(q)=2L+1$ and cannot cause a skip either.

For $y<0$ the chart $v=-1-y$ has clock $i=q-1$. At such a step, tentative advance gives
$$
 v'=F(v)+L-s(i).
$$
If $v'\ge P$, the same physical point is $qP-1-(v'-P)$, so a repeat occurs and the new value $v'-P$ is less than $P$. A positive crossing back to $y'\ge0$ is bounded as claimed, since $y'=y+s(q-1)-L-s(-1-y)$.

For each $\ell=0,\ldots,2L$, take the first visit to assigned row $\ell P+1$. Such a visit exists since skips are excluded and each application of $T_d$ strictly increases the current position. If $y\ge0$, the next nonnegative output, if any, is $o(h)$, and a further step then makes the coordinate negative. Thus we have a nonnegative $v$ at a local clock $j=0,1$ or 2 in $i=\ell P+j$. The local coefficient is $c=L-\ell$, and
$$
 v-j+c-1\equiv-(X+d)\equiv\pm m .
$$
The starting gap is positive because it is at least $-L-3>-m$. The theorem with target $P$ forces a repeat at some assigned row in $[\ell P+1,(\ell+1)P]$. These row intervals are disjoint, proving the bound. $\square$

The corollary counts a compulsory delay. It does not assert that the two phases have identical total delays or that they meet. In particular any extension of a proof that selects one phase by showing that only it repeats must account for this common range of coefficients.
