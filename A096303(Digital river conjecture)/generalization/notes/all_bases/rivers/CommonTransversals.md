# Common transversals at different drifts

This strengthens [CommonPair](CommonPair.md). It gives a two-parameter family of necessary conditions on a counterexample to the digital river conjecture. The finite functions in the conditions are defined entirely by forward iteration.

Fix a base $b\ge2$, put $D=b-1$, let $m$ be the odd part of $D$, and fix a doubling cycle $\mathcal R$ modulo $m$. Write $s=s_b$ and $T_d(x)=x+s(x)+d$. Put
$$
 P=b^h,\qquad p=57D,\qquad L=\lfloor P/h^{p+4}\rfloor.
$$
For an integer $a$ let $S_a$ consist of the integers $0\le x<2P$ with $x+a\bmod m\in\mathcal R$. Subscripts differing by a multiple of $m$ give the same set.

For $d>0$, $b^k>2P$ and $J=d+Dk\le2P$, define
$$
 f_{d,J}:S_d\to S_{J+1},\qquad f_{d,J}(x)=T_d^n(x)-b^k,
$$
using the least $n$ with $T_d^n(x)\ge b^k$. The last input has digit sum at most $Dk$, so the output lies in $[0,J)$. Its shifted residue belongs to the indicated cycle since $b^k\equiv1\bmod m$ and $J\equiv d\bmod m$. Call $(d,J)$ admissible when it satisfies these conditions, including $D\mid J-d$. The rank is the size of the image.

## 1. Statement

Suppose some fixed drift $e$ admits $q$ pairwise disjoint permitted orbits with label $\mathcal R$. For all sufficiently large $h$ there are two intervals $I$ and $O$ of consecutive integers, each of length at least $L$, contained in $[P-P/h^2,P+P/h^2]$, and an integer
$$
 q\le r\ll_b h^p\log(2+h)
$$
with the following properties.

1. Whenever $d\in I$, $J\in O$ and $J\equiv d\bmod D$, the map $f_{d,J}$ exists, with $k=(J-d)/D\ge L$. It has rank $r$.
2. In this rectangle the partition into fibers depends only on $d$. Write it as $\mathcal K_d$. The image depends only on $J$. Write it as $A_J$.
3. For **every** $J\in O$ and **every** $d\in I$ with $d\equiv J+1\bmod D$, the set $A_J$ meets each part of $\mathcal K_d$ exactly once.
4. For each such $J$ and $d$, the $r$ starting points in $A_J$ have disjoint trajectories through time $b^{\lfloor L/2\rfloor}$ at drift $d$. Moreover for any $J'\in O$ with $J'\equiv d\bmod D$ the restriction of $f_{d,J'}$ is a bijection from $A_J$ to $A_{J'}$.

Here a fiber is the set of inputs giving a specified exit, and a transversal is a choice of one input from each nonempty fiber. The statement applies to all nonempty labels, with $q=1$ unconditionally. A failure of the general conjecture would require $q\ge2$ for at least one label.

## 2. The exact recursion

For a block with parameters $(d,J)$ and exponent $k$, split the block into $b$ pieces of width $b^{k-1}$. If this width exceeds $2P$, then, in order from left to right, the maps are
$$
 f_{d+t,J-D+t},\qquad 0\le t\le D .
 \tag{1}
$$
Their composition in this order is exactly $f_{d,J}$. Indeed the digit sum of $t b^{k-1}+v$ is $t+s(v)$ for $0\le v<b^{k-1}$. Every exit fits into the next piece, because it is below $2P$. At each interface the label sets match. The last output is the exit offset from the full block.

Consequently the rank at $(d,J)$ is no greater than the rank at **any** admissible $(d',J')$ with $d\le d'$ and $J'\le J$. Indeed the difference of exponents is $l=((J-J')+(d'-d))/D$. One can write $d'-d$ as a sum of $l$ digits in $[0,D]$. At the corresponding descendant block (1) gives precisely $(d',J')$. All intermediate parameters are admissible since the smallest width in this argument is $b^{k-l}>2P$.

If just $J$ increases by $D$, the old map occurs first in the new composition. Its fibers can only merge. If just $d$ decreases by $D$, the old map occurs last and the image can only shrink. These are inclusions of actual partitions and sets, not merely inequalities of ranks.

## 3. A region of bounded rank

Put
$$
 d_*=P-Dh-30D,\qquad k_*=2h+2,\qquad J_*=d_*+Dk_* .
$$
To apply the sparse-clock bound after the incoming interval has been narrowed, take the parent
$$
 (d_0,J_0)=(d_*-1,J_*+D-1)
$$
of exponent $k_*+1$. The first child now gives outputs below $J_*-1$. The second processes them at drift $d_*$ and exponent $k_*$. They start at most at $P+O_b(h)$ and the first $bP$ steps fit by [SparseClocks](SparseClocks.md), Sections 2 and 3. Hence their rank, and therefore the rank of the parent, is $O_b(h^p\log(2+h))$.

Consider all admissible pairs with
$$
 d_0-M\le d\le d_0,\qquad J_0\le J\le J_0+M,\qquad
 M=\lfloor P/h^3\rfloor .
 \tag{2}
$$
The upper bound just obtained holds throughout this region by Section 2.

For the lower bound, let $U$ be the repunit with $d-e$ ones. The prefix at $Y=Ub^k$ gives the desired effective drift $d$. The digit length below $Y$ is at most $d-e+k=O_b(P)$, whereas $b^k\ge b^{k_*+1}$. Thus each original orbit must first enter the block immediately before $Y$. Since $s(U-1)=s(U)-1$, its first offset at $Y$ is below $d-1+Dk=J-1$ and lies in $S_d$. Two equal outputs from these entries would be a meeting at the original drift. Therefore the rank at each admissible point of (2) is at least $q$.

## 4. Extracting the rectangle

Take $s=4DL$ and consider the diagonal sequence
$$
 (d_0-js,J_0+js),\qquad 0\le j\le\lfloor M/s\rfloor.
$$
All its pairs are admissible. The ranks are nonincreasing integers. Since $M/s$ has order $h^{p+1}$ whereas the first rank is $O_b(h^p\log(2+h))$, two consecutive ranks are equal for large $h$. Write their pairs as $(d_1,J_1)$ and $(d_1-s,J_1+s)$. Every admissible point in the intervening rectangle has that same rank $r$ by the two inequalities of Section 2.

Use the interior intervals
$$
 I=[d_1-3DL,d_1-DL],\qquad O=[J_1+DL,J_1+3DL].
$$
These satisfy the stated size and location conditions. The exponent at a compatible pair is at least $2L$. Moving along a fixed row or column in increments of $D$ gives equality in the inclusions of Section 2. Thus the partition and image in part 2 are well defined, also on the surrounding rectangle wherever the relevant coordinates occur.

For $d\equiv J+1\bmod D$, take the parent $(d-1,J+D)$. Its first two children are $(d-1,J)$ and $(d,J+1)$. All three belong to the constant-rank rectangle. The second child must act injectively on the image of the first child, since any loss is irreversible. That image is $A_J$ and the second partition is $\mathcal K_d$. This proves the transversal assertion. Every compatible map with first coordinate $d$ has the same partition and so acts bijectively on that transversal onto its own image.

Finally, $2P(1+b^{\lfloor L/2\rfloor})<b^k$ for $k\ge2L$ at large $h$. Since each step below the boundary has size at most $J'\le2P$, every orbit from $A_J$ stays below the boundary of $f_{d,J'}$ through the indicated time. Two distinct members cannot meet there, proving part 4.

## 5. A restriction on the small members of every transversal

Let $\delta=1/20000$. In the rectangle above, reduction modulo $m$ is injective on
$$
 A_J\cap[0,P^\delta]\qquad(J\in O).
$$
In particular if $r>|\mathcal R|$ then at least $r-|\mathcal R|$ members of **each** $A_J$ exceed $P^\delta$.

Here is the precision in the choice of drift needed for this assertion. For large $h$ the [PowerDrift construction](PowerDrift.md) can place its drift in $I$, in any prescribed residue modulo $D$. Take its size parameter to be $\lfloor P/2\rfloor$, its digit count $M=\lfloor\log_b\lfloor P/2\rfloor\rfloor$ and its slot parameter $\lambda=\lfloor M/4096\rfloor$. In Section 2 of that construction replace the high place by $R=b^{M-\lambda}$. Write $u=\min I$ and take the leading multiplier $c=\lceil u/R\rceil+1$. Thus
$$
 u+R\le cR<u+2R,\qquad R=o(L).
$$
The bound $c=O_b(b^\lambda)$ is adequate for the complementary slot, whose argument must be below $b^{5\lambda}$. Its contribution paired with the leading product remains exactly $8D\lambda$ for each multiplier in the construction. There is no overlap with the bottom slots, which, including the trailing zeros, use at most $1320\lambda$ places. Their total contribution to the integer drift is $o(R)$, as is the subtracted constant. Thus the new drift lies in $I$. All the other identities, including the prescribed congruence, are unchanged. Only the location estimate has changed, and a drift at most $2P$ suffices for the same local construction.

For any chosen $J\in O$, prescribe $d\equiv J+1\bmod D$. The construction merges all inputs in $[0,P^\delta]$ with equal residues modulo $m$, since $P^\delta<\lfloor P/2\rfloor^{1/16384}$ eventually. Its time bound is below $b^{\lfloor L/2\rfloor}$. Part 4 of Section 1 proves the assertion.

## 6. What is still required

For a fixed residue class of $d$ modulo $D$ the same collection of transversals works for all partitions with that first-coordinate residue. The shift $J\equiv d-1\bmod D$ in the transversal condition comes from crossing one boundary. If one can exclude rectangles with $r>1$ at arbitrarily large heights for each fixed label, the full conjecture follows. No exclusion of such rectangles for general $b$ is proved here.

The [finite checks](verify_transversals.py) compare direct exits with compositions and test the equal-rank implications on small blocks. The asymptotic extraction uses the proof above.
