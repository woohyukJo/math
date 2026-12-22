# Decimal units at coefficient two

Write $s=s_{10}$ and $F(x)=x+s(x)$. Call $1,2,4,5,7,8$ the units modulo 9. These are exactly the nonzero residues not divisible by 3.

**Exit theorem.** Let $E=d10^n$, $1\le d\le9$. For
$$
 w_{i+1}=F(w_i)+2-s(i),\qquad w_i-i+1\text{ a unit modulo }9,
$$
any input $i\le w_i<E$ forces a value at least $E$ by clock $E$, without an earlier negative value.

We call $w_i\ge i$ a checkpoint. The normalized gap $g=w_i-i+1$ doubles modulo 9, so the unit condition persists. At equality $w_i=i$ the next state is $i+2$.

## 1. Reverse bounds

Use $G(X)=\max_{0\le x\le X} F(x)$ and the reverse peak $R_c(H)$ of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2, with update $X'=\max(H,G(X)+c-s(j))$ on descending clocks. At floor 100 start from 148, with $j=99,\ldots,0$. These are the endpoints after each group of ten updates.

| $c$ | Ends | Peak among outputs |
|---:|---|---:|
|$-2$|106, 107, 108, 109, 112, 113, 114, 116, 121, 148|148|
|$-1$|107, 108, 109, 112, 113, 114, 116, 121, 148, 224|224|

For $G(X)$ try $X$ and every nonnegative $10^a\lfloor X/10^a\rfloor-1$ by the highest differing digit. All nonfinal blocks of length 100 have at least one additional unit of cost. Thus
$$
 R_{-2}(100)\le148,\qquad R_{-1}(100)\le224 .
$$
We also use
$$
 R_{-1}(9(p+1))\le10^p/4\qquad(p\ge3). \tag{1}
$$
The preceding bound suffices up to $p=10$. Raising once in Note 02 with input exponent 3 and depth 5 gives $R_0(100)\le100+90\cdot10^5<10^7$. The joint rounding at depth 5 is allowed because $13.5\cdot3-9\cdot5\le-1$ in the initial decrease proof. At pivot $10^r$ we have $R_{-1}(10^r)\le10^r+R_0(9r)$, so the bound for $r=3$ suffices through $p=110$.

More generally $R_{-1}(10^r)\le10^{4r}$ for $r\ge2$. The bounds above cover $r\le11$. For $r\ge12$ use the same pivot and strong induction with $v=\lceil\log_{10}(9r)\rceil$. One raise from exponent $4v$ at depth $6v+1$ gives $R_0(9r)<10^{12v+2}$, where $12v+2\le4r-1$ using $v\le2+\log_{10}r$. This proves (1) at $p\ge111$ as well.

## 2. Losing a checkpoint

At a strict checkpoint use the highest differing digit $k$ of the state and the clock, with units at position zero. At $k=0$ the gap doubles exactly. Otherwise let $C$ be the next multiple of $10^k$ after $i$ and write
$$
 i=C-u,\qquad w_i=C+z,\qquad H=9k.
$$
Here $\nu_{10}(C)=k$, $C+10^k\le E$, and $s(w_i)=s(C)+s(z)$ by the common higher prefix. Put $r=C-w$. The first displacement is
$$
 r'=H-3-F(z)-s(u-1). \tag{2}
$$
A loss needs $r'>u-1$, so $u\le H$. At $k=1$ this requires $u+z+1\in\{2,4\}$ by the unit condition and the next gap $2g-9$ for these small inputs. The complete recoveries below list $w-C$ after each update.

| $(u,z)$ | Displacements |
|---|---|
|$(1,0)$|$-6,-1,8$|
|$(1,2)$|$-2,7$|
|$(2,1)$|$-3,-3,5$|
|$(3,0)$|$-4,-4,-5,1$|

For $k\ge2$ stop at the next checkpoint. During a continuing lag before $C$ we have $r>0$ and
$$
 r'=F(r-1)-1-s(u-1).
$$
Thus $r-1$ starts at most at $H-4$ and has reverse coefficient $-2$. At $C+j$, $j\ge0$, the positive case becomes
$$
 r'=F(r-1)-H+s(j). \tag{3}
$$
The following bounds justify the two adjacent blocks by first crossing.

For $k=2,3$ read $j=H-1,\ldots,0$ with $R=0$ initially and
$R'=\max(H-3,G(R-1)-1)-s(j)$, omitting an empty $G$. This allows a first loss at every clock by (2). After $C$ use (3) with $G$ for $F$.

| $k$ | Before and including $C$ | After $C$ |
|---:|---|---|
|2|7, 8, 9, 10, 13, 14, 15, 17, 13, 9, 8, 9, 10, 13, 14, 15, 17, 22|11, 1, $-16$|
|3|16, 17, 18, 19, 22, 25, 27, 23, 19, 18, 17, 18, 19, 22, 25, 27, 32, 30, 31, 32, 33, 34, 35, 37, 42, 49, 59|44, 25, 5, $-16$|

For the larger orders the columns below give an upper bound $V$ for $r$, a ceiling $S$ for $s(r-1)$ and a time $J$ by which (3) becomes nonpositive.

| $H$ | $V$ | $S$ | $J$ |
|---|---:|---:|---:|
|36 through 104|149|18|11|
|105 through 204|325|20|5|
|205 through 1000|1225|27|8|
|$H>1000$, $P=10^p\le H<10P$|$10P+P/4+1$|$9(p+2)$|11|

The first line uses the floor 100. For the next two subtract 100 and 1000 respectively from $r-1$, obtaining coefficient $-1$ with injection at most 100. For the last use the pivot $10P$ and (1). In every line $V<10^k$ and
$$
 J(H+1-S)-\sum_{j=0}^{J-1}s(j)>V.
$$
Indeed the final line follows already at $p=3$ with increasing margin. Thus the decreases in (3) suffice.

## 3. A lag to the right of the boundary

At the first nonpositive $r$ put $x=-r$. If $x<j$ we have $x\le j-2$ since $x-j+1$ is a unit, and use $x'=F(x)+2-s(j)$ until a checkpoint or a negative $x$. For $j<10$ this doubles $x-j+1$ exactly. A first negative output from these clocks has $-x\le7$ and clock at most 10. At $k\ge4$ the next (3) gives a checkpoint since $12-36+9<-11$. At $k=2,3$ we started with $j\le3,4$ respectively. Direct doubling gives $-x\le3$ at the first negative output, by clock 6 or 7 respectively. The bounds $4-18+6=-8$ and $4-27+7=-16$ in (3) suffice.

For $j=10,11$ these are all continuations, using suffixes of the displayed paths where applicable.

| Initial clock | Values including the initial $x$ |
|---:|---|
|10|1, 3, 6, 11, 11, 10, 7, 9, 12, 8, 8, 16, 22|
|10|2, 5, 10, 10, 9, 15|
|10|4, 9, 18|
|10|5, 11|
|10|7, 15|
|10|8, 17|
|11|0, 0, $-1$|
|11|2, 4, 7, 12, 12, 11, 8, 10, 4, 0, 0, $-1$|
|11|6, 12|
|11|8, 16|

A negative tail occurs only at $j=13,22$, and (3) gives a checkpoint in one step for $k\ge4$. Throughout these repairs the states are nonnegative in the original coordinates and the clock stays before $C+10^k$. Advancing from checkpoint to checkpoint proves the theorem. $\square$
