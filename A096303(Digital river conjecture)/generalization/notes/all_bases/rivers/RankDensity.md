# Most exit sets persist under changes of drift

Fix a base $b\ge2$, write $D=b-1$, let $m$ be the odd part of $D$, and fix a doubling cycle $\mathcal R$ modulo $m$. Use the first-exit maps $f_{d,k}$, images $A(d,k)$ and ranks $R(d,k)$ of [NaturalRanks](NaturalRanks.md). Their domain consists of the starts of this label below $J(d,k)=d+Dk$. In particular the domain changes with the height. Set
$$
 p=57D,\qquad \psi(k)=k+\lfloor(b^k+1)/D\rfloor,\qquad
 B(X)=(1+\log X)^p\log(2+\log X).
$$

[CommonTransversals](CommonTransversals.md) and [TowerPartitions](TowerPartitions.md) give the existence of suitable rectangles. Here the exponents can be prescribed in advance and we count the exceptions. One choice gives a test with all entry bounds linear in $X$. Another gives disjointness through an iterated exponential in the starting scale. These are separate choices of exponents.

## 1. The set of tests

Use large integers $X$, $M\le X$ and a positive integer $L\le\min(X,M)/16$. Fix **any** sequence
$$
 k_0=8bX,\qquad k_i+6\le k_{i+1}\le\psi(k_i)
 \qquad(0\le i<M).
 \tag{1}
$$
Test the cells
$$
 X\le d\le 2X,\qquad 0\le j\le M .
$$
At all but a fraction
$$
 O_b\left(L B(X)\left(\frac1X+\frac1M\right)\right) \tag{2}
$$
of the cells we have $2L\le j\le M-2L$ and the following properties.

1. All ranks at the integer pairs
$$
 d-L\le a\le d+L,\qquad k_j-L-1\le n\le k_{j+L} \tag{3}
$$
are equal to $R(d,k_j)$. At fixed $a<d+L$ the partitions agree by restriction for $k_j-L\le n\le k_{j+L}$. Images at equal $a+Dn$ coincide throughout (3).
2. Take **any** drift $a$ satisfying
$$
 d-L+1\le a\le d+L-1,\qquad a\equiv d+1\pmod D. \tag{4}
$$
The same $A(d,k_j)$ consists of starts of the given label at drift $a$. The paths of distinct members stay disjoint up to and including their respective first exits at $b^{k_{j+L}}$, even with unequal counts. Their offsets at that boundary exhaust $A(a,k_{j+L})$.

The conclusion is unconditional, and includes the case where the set has only one element. The content for a possible counterexample is that the sets would have to be nontrivial throughout the table for every sufficiently large $X$.

## 2. Counting decreases along diagonals

First, throughout the enlarged table $X/2\le d\le3X$, $0\le j\le M$, all ranks are $O_b(B(X))$. To see this, take $P=b^h$ to be the smallest power at least $5X$, set $c=P-Dh-30D$ and $u=2h+2$. The [sparse-clock image estimate](SparseClocks.md), Sections 2 and 3, applies to the full entry interval below $J(c,u)=P+O_b(h)$. Its first $bP$ steps fit below $b^u$, so $R(c,u)\ll_b h^p\log(2+h)$. For large $X$, $c>4X$ and
$$
 u+(c-d)\le k_0,\qquad \psi^{c-d}(u)\ge\psi(u)>k_0 .
$$
Moreover $k_j\le\psi^j(k_0)\le\psi^{c-d}(u)$, since $j+1\le X+1\le c-d$ for large $X$. Apply (1) of NaturalRanks to obtain the claimed bound at once.

Along a diagonal of constant $d+2j$, increasing $j$ by one decreases $d$ by two. The rank cannot increase by NaturalRanks since the next exponent lies between $k_j+2$ and $\psi^2(k_j)$. There are $O(X+M)$ diagonals in the enlarged table and each has at most $O_b(B(X))$ strict decreases. For an interior cell consider the two endpoints
$$
 (d+4L,k_{j-2L}),\qquad (d-4L,k_{j+2L}).
$$
Each strict decrease spoils at most $4L$ such comparisons, as their centers are on the same diagonal. Discarding also the end columns gives the bound (2).

If the two endpoint ranks agree, every rank in (3) lies between them. Indeed the drift spent in passing from the first endpoint to a point of (3), or from that point to the last endpoint, is between $3L$ and $5L$. In both comparisons the increase of the exponent is at least $5L$ by (1). For the upper limit, $k_{j+L}\le\psi^{3L}(k_{j-2L})$ and $k_j-L-1\ge k_{j-L}$, so $k_{j+2L}\le\psi^{3L}(k_j-L-1)$. These are precisely the two required applications of NaturalRanks.

## 3. Why the same representatives survive

At fixed $a<d+L$, compare consecutive exponents $n,n+1$ beginning at $n\ge k_j-L$ in (3). The row of drift $a+1$ at exponent $n-1$ has the same rank and $\psi(n-1)\ge n+1$. Persistence in [NaturalRanks, Section 1](NaturalRanks.md) identifies the two partitions on the smaller domain. This rules out replacement of a lost exit by one of the extra starts.

At fixed $a+Dn$, a move from $(a,n)$ to $(a-D,n+1)$ preserves the image. Indeed the latter block has the former as its last child. All exits fit into the next child and all inputs start in the first child, since the entry bound is the same on the two domains and at most $b^n$. The image inclusion is an equality by rank. Every intermediate representation of that sum also lies in (3).

Now let $a$ satisfy (4), put $c=a-1$ and $u=k_j+(d-c)/D$. The row $(c,u)$ has the same image $A(d,k_j)$ and $k_j-L\le u\le k_j+L$. Its parent at $(c,u+1)$ still attains the full rank on the **smaller** domain of $(c,u)$ by persistence. Its first child therefore delivers exactly $A(d,k_j)$ and the second child $(a,u)$ acts injectively there. Indeed the second domain contains these offsets since $J(a,u)=J(c,u)+1$. The label is correct since $c\equiv d\bmod D$. The injectivity persists at every later exponent in (3) by the partition assertion for $a$. At $k_{j+L}$ equal rank then gives the whole image. This proves both claims. $\square$


## 4. Two consequences with different size bounds

Take
$$
 M=X,\qquad L=\left\lfloor\frac{X}{(1+\log X)^{p+2}}\right\rfloor .
$$
The exceptional fraction tends to zero. Suppose that the conjecture fails on $\mathcal R$ at some fixed drift $e$, with $q\ge2$ disjoint orbits. Every table rank is then at least $q$ for large $X$ by the [finite certificate](ExitCertificate.md). This follows uniformly since $d\ge X$ and the entry cutoff in that result is at least $b^{k_0}$. In fact the weaker assumption $\rho(d_*)\ge q$ for some $d_*$ already suffices by monotonicity of the minimum in NaturalRanks.

**Linear entry bounds.** Choose $k_j=8bX+6j$. Then $A(d,k_j)$ lies below $(2+D(8b+6))X$. For a fraction $1-o(1)$ of all cells its members satisfy the following restrictions.

* For two distinct members $v,w$ of the same phase,
$$
 |v+s_b(v)-w-s_b(w)|\ge D\log_b X-O_b(\log\log X).
$$
This follows from [DigitSteering, Section 6](DigitSteering.md) on the progression (4), since the first bounded number of steps lies below the last boundary. At most one member per phase lies below $X^{1/20000}$, by placing [PowerDrift](PowerDrift.md) in this progression as in [CommonTransversals, Section 5](CommonTransversals.md). There the leading multiplier remains $O_b(b^\lambda)$ since the drift is between $X/2$ and $3X$, and the place-value error $O_b(X/b^\lambda)$ is still $o(L)$.
* Even for different phases, no ordered pair $v,w$ of distinct members can have $w-v-s_b(v)$ in (4). This is the immediate one-step merger. More generally for any fixed $s\ge1$ and $a$ in (4), the first $s$ iterates from any members have no common position, with independent counts. The restriction extends until the first exits specified in Section 1.

**Long disjointness.** Choose $k_j=\psi^j(8bX)$. For a fraction $1-o(1)$ of the cells every pair of distinct members remains disjoint as in Section 1 through the first crossings of $b^{\psi^L(k_j)}$. The height of the initial domain is now allowed to depend on $j$. This choice also gives a test using starts at the **original** drift $d$ of each cell, without changing drift at all.

Specifically, choose one start in each fiber of $f_{d,k_j}$, for example its least member. For all the nonexceptional cells every pair of these starts has disjoint paths through the first exits at $b^{\psi^L(k_j)}$, by the partition assertion. Put $u=J(d,k_j)$. Define $B_0=1$, $B_{i+1}=b^{B_i}$ and $\log_b^* v=\min\{i:v\le B_i\}$. Then
$$
 \log_b^*\big(b^{\psi^L(k_j)}\big)\ \ge\ \log_b^* u+L-O_b(1). \tag{5}
$$
Indeed $u\le (D+1)k_j$. Choose a fixed $c$ with $b^c\ge D(1+c)$. Whenever $k\ge B_i+c$, $\psi(k)\ge B_{i+1}+c$ for $i$ large enough. For $k=k_j$ this induction can begin at $i=\log_b^* k_j-2$ for large $X$. Multiplication by $D+1$ costs at most one additional level in bounding $\log_b^* u$. This proves (5).

In particular, if there is any counterexample, then for a fraction $1-o(1)$ of the **drifts** in $[X,2X]$ there are pairs with this delay at a fraction $1-o(1)$ of the prescribed starting scales. This follows by excluding the rows with exceptional fraction larger than the square root of (2), using its upper bound. The pairs may change with the cell. Long disjointness is a finite assertion, even for the exponents in (5).

## 5. A test of a single neighboring pair per drift

A single diagonal suffices. Let $X=2^v$ for a positive integer $v$, use $M=X$ and $L$ as in Section 4, and take the linear schedule $k_j=8bX+6j$. For each $X\le d<2X$ let
$$
 j=\lfloor(2X-d)/2\rfloor,\qquad k=k_j,\qquad k'=k_{j+L}.
$$
The cells lie on two diagonals of constant $d+2j$. On each there are at most $O_b(L B(X))=o(X)$ exceptions by the proof of Section 2, including the end margins. The same estimate on a diagonal holds for any schedule (1).

For the chosen label seek the **least** $x$ with $x,x+m$ in the domain of $f_{d,k}$ such that
$$
 F(x+m)>F(x),\qquad f_{d,k}(x)\ne f_{d,k}(x+m),\qquad F(x)=x+s_b(x).
 \tag{5}
$$
Call the test successful if no such pair exists, or if the chosen pair has equal exits at $k'$.

**Criterion.** If the successful fraction has positive limit superior as $v\to\infty$, then $\rho(d)=1$ for every positive $d$ on this label. In particular, if this condition can be shown for each label then the conjecture follows in this base at every drift.

**Proof.** Suppose $\rho(d_*)>1$ for some $d_*$. At each nonexceptional cell for sufficiently large $X$ the rank at exponent $k-1$ is then at least two. Its partition agrees with that at $k$ on the smaller domain. Apply [RisingEdges, Section 2](RisingEdges.md) with $B=J(d,k-1)$ and colors given by exits at $k$. The size condition there holds since $k\ge8bX$, and $B+m\le J(d,k)$ since $m\le D$. This gives (5). The two exits stay distinct at $k'$ by persistence. Thus the number of successes is $O_b(L B(X))$, a contradiction. If $\rho(d)=1$ at every positive drift then unbounded successful certificates exist, as required in [ExitCertificate](ExitCertificate.md). $\square$

This is a finite test for each $d$, not a proof of the condition on the successful fractions. In fact a merger at the second check after a successful search for (5) can occur only at an exceptional cell. The criterion makes explicit how much uniformity is needed in a proposed selection of persistent witnesses.

The first image gap in (5) is always $m$ or $2m$. In Section 1 the starts of the common transversal are fixed across a progression of drifts. In (5) the neighboring pair can depend on the drift. The fixed-pair conclusion of [DigitSteering](DigitSteering.md) therefore does not directly apply to this selection.

[AffineWindows](AffineWindows.md) handles moving locations near rational affine functions and their early iterates. [DigitSpace, Section 5](DigitSpace.md) gives a sufficient condition using a bounded number of additions, subtractions and digit sums on each of a sublinear number of drift intervals. The least witness has not been shown to admit such descriptions.

[RealLines](RealLines.md) treats all bounded real slopes for fixed tolerances. [FiniteSelectors, Section 7](FiniteSelectors.md) gives a separate condition using a finite automaton reading the digits of the drift and candidate position. [InvariantMatrix](InvariantMatrix.md) studies classifiers at one fixed drift. Whether the actual exit tables have the required complexity bounds remains open.
