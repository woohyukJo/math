# One partition across a tower of exit scales

Let $D=b-1$, let $m$ be its odd part, and write $T_d(x)=x+s_b(x)+d$. Fix a doubling cycle $\mathcal R$ modulo $m$. A start has this label if $x+d\bmod m\in\mathcal R$. We allow different numbers of steps at a meeting.

In [CommonTransversals](CommonTransversals.md) both the drift and the bound on the exit offset are close to a power $P$. Here the drift stays close to $P$ while the exit bound runs through many successive exponentiations. The partitions on the growing input domains agree by restriction. This allows comparisons between inputs whose leading digits are very far apart.

## 1. Statement

Suppose that at some fixed drift $e\ge0$ there are $q$ pairwise nonmeeting permitted starts of label $\mathcal R$. Take any sufficiently large $h$ and put
$$
 P=b^h,\qquad p=57D,\qquad L=\lfloor P/h^{p+4}\rfloor .
$$
Use the sequence
$$
 k_0=8P,\qquad H_j=4Dk_j,\qquad
 k_{j+1}=\left\lfloor b^{k_j}/(8D)\right\rfloor .
 \tag{1}
$$
In particular $H_{j+1}<b^{k_j}$. Put $H(k)=H_j$ when $k_{j-1}<k\le k_j$, $j\ge1$.

There exist indices $a\ge2$, $z\ge a+8L$, an interval $I\subset[P-P/h^2,P]$ of at least $8L$ consecutive positive drifts, and an integer
$$
 q\le r\ll_b h^p\log(2+h)
$$
with the following properties. For each $d\in I$ there is a partition $\mathcal K_d$ into $r$ parts of the starts of the prescribed label in $[0,H_z)$.

* For **every** $k_{a-1}<k\le k_z$, the first exit at $b^k$ from starts below $H(k)$ identifies exactly the pairs in the same part of $\mathcal K_d$. All $r$ parts occur already below $H_a$.
* Write $J=d+Dk$. The set of first exit offsets depends only on $J$ and is denoted by $A_J\subset[0,J)$. This set is independent of the choice of $d$ whenever both representations occur in the indicated ranges.
* Put $O=[P+D(k_{a-1}+2),D(k_z-2)]$. If $J\in O$, $d,d-1\in I$ and $d\equiv J+1\bmod D$, then $A_J$ contains exactly one member of each part of $\mathcal K_d$. Distinct members have disjoint trajectories under $T_d$ up to and including their first exits at $b^{k_z}$.

In particular one set of $r$ starts below $H_a$ can be chosen for each residue class of drifts. These starts survive up to the last boundary for **all** the indicated drifts in that class. The initial scale $H_a$ may itself be very large.

## 2. First exits with two input bounds

Write $S_d(H)$ for the starts of our label in $[0,H)$. For $d>0$, $J=d+Dk\le H<b^k$, let
$$
 f(d,k;H):S_d(H)\longrightarrow S_{J+1}(H)
$$
give the first position at or above $b^k$, minus $b^k$. Its values lie below $J$ by the digit bound on the last input. The residue rule follows from $b^k\equiv1\bmod m$. Write $R(d,k;H)$ for its image size.

At fixed $H$ the rank cannot increase when we replace $(d,k)$ by $(d-t,k+l)$ for integers $0\le t\le Dl$, provided both pairs are admissible. The old map occurs as a descendant with prefix of digit sum $t$ in the new block. This is the recursion of [CommonTransversals, Section 2](CommonTransversals.md). When $l=1$, $t=0$ gives the old map first and $t=D$ gives it last. At equal rank the former retains the input partition and the latter retains the output set.

Suppose $d>1$, $H\le H'<b^k$, and $d+Dk\le H$. Then
$$
 R(d-1,k+1;H')\le R(d,k;H),\qquad
 R(d,k;H)\le R(d,k;H')
 \tag{2}
$$
whenever the maps exist. For the first inequality, all starts below $H'$ begin in the first child of width $b^k$. They leave that child at offsets below $d-1+Dk$. The second child therefore acts by $f(d,k;H)$ on these offsets. Subsequent steps cannot increase their number. The second inequality follows by restriction. Equality in the second inequality gives identical image sets. The smaller partition is always the restriction of the larger one at the same $(d,k)$.

At a change of domain we use $H_j$ also at $k_j+1$ as an auxiliary domain. All the maps at exponents $k_j,k_j+1,k_j+2$ with bound $H_j$ or $H_{j+1}$ are admissible for $1\le d\le P$. Thus (2) applies from $k_j$ to $k_j+1$ and from $k_j+1$ to $k_j+2$.

## 3. Bounding the ranks

Set
$$
 d_j=P-Dh-30D-1-8Dj,\qquad
 M=\lfloor P/(16Dh^3)\rfloor,\qquad
 R_j=R(d_j,k_j;H_j)\quad(0\le j\le M).
$$
The first rank is $O_b(h^p\log(2+h))$. Indeed take exponent $2h+3$ at the same drift and domain $H_0$. The first child of width $b^{2h+2}>H_0$ delivers offsets below $P+O_b(h)$ to the second child. Its effective drift is $P-Dh-30D$. By [SparseClocks, Sections 2 and 3](SparseClocks.md) the first $bP$ steps in that child fit and have the claimed image bound. Increase the exponent to $k_0$ using fixed-domain monotonicity.

For each $j$, take the repunit $U$ of length $d_j-e$ and the block starting at $U b^{k_j}$ of width $b^{k_j}$. Each of the original $q$ orbits crosses its left endpoint from the immediately preceding block, since all steps below it are $O_b(P+k_j)<b^{k_j}$ and all starts are fixed. The entering offsets are below $d_j-1+Dk_j$ since $s_b(U-1)=s_b(U)-1$. They belong to $S_{d_j}(H_j)$. Their exits must be distinct, proving $R_j\ge q$.

To pass from $R_j$ to $R_{j+1}$, use the first inequality in (2) at $k_j$ and then decrease the drift by $8D-1$ while increasing the exponent to $k_{j+1}$ on the new domain. The latter is possible since $D(k_{j+1}-k_j-1)>8D$. Hence the ranks are nonincreasing. As $M/L\gg_b h^{p+1}$, there is a run
$$
 R_u=R_{u+1}=\cdots=R_{u+N}=r,\qquad N=16L .
 \tag{3}
$$
Otherwise there would be at least $\lfloor M/N\rfloor$ strict drops, exceeding $R_0$.

## 4. Keeping the same parts as the domain grows

Take
$$
 a=u+2,\qquad z=u+N-1,\qquad
 I=[d_u-5DN,d_u-3DN] .
$$
These have the required sizes and locations. For $a\le j\le z$, $k_{j-1}<k\le k_j$ and $d\in I$ we claim
$$
 R(d,k;H_j)=r. \tag{4}
$$
To compare from the first endpoint of (3), increase the exponent from $k_u$ to $k$ and spend one unit of drift for each change of domain by (2). The number of changes is $j-u$. Spend the remaining $d_u-d-(j-u)$ units on the interval from $k_u+1$ to $k_{u+1}$, where the domain is fixed. This is possible since the remainder is between zero and $P$ and this interval has length greater than $P$. This proves the upper bound. To continue to the last endpoint of (3), spend one unit for each of $u+N-j$ changes and the remaining $d-d_{u+N}-(u+N-j)$ units in the last fixed domain, from $k_{u+N-1}+1$ to $k_{u+N}$. This proves the lower bound.

For $a\le j<z$ the same equality holds at $(d,k_j+1;H_j)$. The upper bound follows by increasing $k_j$ by one. For the lower bound delay the transition to $H_{j+1}$ until the step from $k_j+1$ to $k_j+2$, using (2) there. The last fixed domain is still available for the remaining decrease.

For fixed $d$ the partitions therefore agree by restriction as $k$ increases. Inside each domain this follows from the first child. At a change use the auxiliary domain first, then enlarge it at the same exponent. This gives the claimed partition by taking the one at $k_z$. For fixed $J$, increasing $k$ by one decreases $d$ by $D$. The last child preserves the image, and the enlargement at the same exponent also preserves it by equality in (2). All intermediate representations lie in range. This gives $A_J$.

For the transversal claim put $k=(J+1-d)/D$. Then $k,k+1$ are in range. Use the parent of drift $d-1$ at exponent $k+1$ with domain $H(k)$, using the auxiliary case if needed. Its first two children have parameters $(d-1,k)$ and $(d,k)$ with the same domain. The first delivers $A_J$. The second acts injectively on it because the parent still has rank $r$. Thus $A_J$ meets every part once. At the last exponent these parts have distinct exits, so no two paths could have met up to their respective exits. Choosing $J$ of the desired residue among the first $D$ integers of $O$ gives $J<H_a$ as asserted. $\square$

## 5. Prefixes acting on the parts

Number the parts of each $\mathcal K_d$ from $1$ to $r$, and write $C_d(x)$ for the number containing $x$. The numbering is arbitrary. These functions satisfy $C_d(T_d(x))=C_d(x)$ whenever both arguments are in the domain, by their common exit at $b^{k_z}$.

Use positions $k_{a-1}+2\le k\le k_{z-1}-2$, so $b^{k+1}<H_z$. For a digit $1\le t\le D$ with $d,d+t\in I$, there is a permutation $\pi_{d,t,k}$ of the $r$ parts such that
$$
 C_d(t b^k+x)=\pi_{d,t,k}\big(C_{d+t}(x)\big)
 \qquad (x\in S_{d+t}(H(k))). \tag{5}
$$
In fact use the parent of exponent $k+1$ on $H(k)$. The $t$-th child, numbering from zero, has rank $r$, as does the parent. The incoming offsets into that child from the parent starts give all $r$ child outputs, and these must give distinct parent outputs. Every $x$ in (5) has one of these child outputs. Thus its translated position has the same parent exit as a parent start below $H(k)$, and different child outputs give different parts there. This proves (5).

There are two extensions of (5). In all statements involving $x$ its label at the indicated drift is understood.

**Without a carry.** If $t<D$ and $d+t+1\in I$, (5) holds for **every** $0\le x<b^k$. To see this, let $v$ be the exit offset at $b^k$ from $x$ at drift $d+t$. Then $v<d+t+Dk\le H(k)$. Following both trajectories to that exit gives
$$
 \begin{aligned}
 C_{d+t}(x)&=C_{d+t}(b^k+v)=\pi_{d+t,1,k}(C_{d+t+1}(v)),\\
 C_d(t b^k+x)&=C_d((t+1)b^k+v)=\pi_{d,t+1,k}(C_{d+t+1}(v)).
 \end{aligned}
$$
The ratio of the permutations agrees with $\pi_{d,t,k}$ on all $r$ parts by (5). At $t=D$ the second prefix would have digit sum $1$ instead of $t+1$.

**With a carry.** For any $t$ as in (5), let $l\ge1$, $k-l>k_{a-1}$ and $d+t+Dl\in I$. Then (5) holds throughout
$$
 0\le x<b^k-b^{k-l}. \tag{6}
$$
Indeed at drift $d+t$ every such start must enter the last subblock of width $b^{k-l}$. The step bound below $b^k$ is $J=d+t+Dk\le H(k-l)<b^{k-l}$, where the first inequality follows from $J=(d+t+Dl)+D(k-l)$. Its entry offset is below $J$. This last subblock has drift $d+t+Dl$ and the same $J$, so its exit lies in $A_J$. Choose $x_0<H(k)$ of the same label with this exit at drift $d+t$, possible by Section 1. Both $x$ and $x_0$ give identical exits, and their translates by $t b^k$ also give identical exits relative to the end of that child. Thus (5) for $x_0$ gives (5) for $x$. For $t=D$ the translated exit can exceed $b^{k+1}$ by less than $H(k)$, still below $H_z$ by (1).

## 6. A product rule at arbitrary spacings

Let $w=k_{a-1}+2$. For $d\in I$ choose any digits $t_i$ in positions $w\le i\le k_{z-1}-2$ with
$$
 U=\sum_i t_i b^i,\qquad s_b(U)=s,\qquad d+s+D\in I .
$$
Then for $0\le x<b^{w-1}$ at drift $d+s$ we have
$$
 C_d(U+x)=
 \left(\prod_{i\ \mathrm{decreasing},\ t_i>0}
 \pi_{d+\sum_{j>i}t_j,t_i,i}\right)(C_{d+s}(x)),
 \tag{7}
$$
with the highest position giving the outermost permutation. To remove digit $i$, examine the consecutive digits just below it equal to $D$ and let their number be $l-1$. There is a zero at position $w-1$, so $i-l\ge w-1$. The remaining suffix satisfies (6), and the needed drift increase $D l$ is paid for by those $l-1$ digits and the reserve $D$. This proves (7) successively, including consecutive nonzero positions. The residue condition at every removal follows from $b^i\equiv1\bmod m$.

For example one can choose $L$ disjoint ordered pairs of positions, each pair entirely below the next, so that placing a single digit 1 at either member of each pair gives $2^L$ distinct translations with exactly the same coloring on the whole suffix interval $[0,b^{w-1})$, simultaneously for all $d\in I$ with $d+L+D\in I$. Indeed the vector of permutations for digit 1 over all eligible drifts takes at most $(r!)^{|I|}$ values. Divide the available positions into $L$ consecutive segments and find a repeated vector in each segment. There is room since $\log((r!)^{|I|})=O_b(P h^{p+1})$ by Section 1 and (1) gives $k_{z-1}-w> L((r!)^{|I|}+2)$ for large $h$. Apply (7).

These identities concern a finite partition defined by first exits. Even with $q=1$ the construction works for every label. To settle the conjecture by this route it would suffice to force $r=1$. The permutation identities alone do not establish that conclusion. The [small models](verify_tower.py) test the changes of domain, first exits and prefix permutations. The asymptotic conclusion is a hand proof.
