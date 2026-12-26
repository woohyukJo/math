# Wider meeting intervals from a delayed remainder

Let $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. We improve [SingleDrift](SingleDrift.md) in three ways.

* On the right of a row origin the loss in the number of digits can be reduced from $T^\beta$, $\beta>2/3$, to a fixed power of $\log T$. On the left it can be reduced to $O_b(\sqrt{T\log T})$.
* A single construction works on **every row** in a long initial range. The rows separate into tracks by their index modulo the multiplier. Meetings are guaranteed within each track.
* A progression of drifts has the same final updates in local coordinates. Even the final offsets agree across the different drifts after the appropriate translation and phase correction.

All claims concern actual orbits, at one fixed drift per orbit. The new ingredient is to put the remainder used to choose the final clock far above the variable low digits. Its digit sum can then be prescribed independently of its residue. The proof uses the terminal part of SingleDrift but does not require a high power of the multiplier's low part to have few digits.

## 1. Statement

Fix a sufficiently large integer $J$, any class modulo $D$, and take
$$
 T=\lfloor\log_b J\rfloor,\quad l=\lceil4\log_b T\rceil,\quad
 (1+l)^{110}\le L\le T^{1/200},\qquad t=L^{50}.
$$
Here $L$ is an integer. The lower endpoint is allowed eventually. Write
$$
 r=T-L-t,\quad P=b^r,\quad
 X_+=b^{T-14t},\quad X_-=b^{T-\lceil C_b\sqrt{T\log T}\rceil},\quad K=b^{T-4t}
$$
with $C_b$ a sufficiently large constant. In particular $t\le T^{1/4}$. The high power in the minimum $L$ is just a convenient allowance for the existing terminal construction. It has not been optimized.

There exist one multiplier $Z$ with $b^{t+L}\le Z<b^{t+L+3}$ and one residue $c\bmod D$ such that **every**
$$
 D(r-5t)\le C\le D(r-4t),\qquad C\equiv c\bmod D \tag{1}
$$
gives a drift
$$
 d=PZ-C\in[J,J+4J b^{-L})
$$
in the requested class, with the following properties.

For each $0\le a<Z$ there is an integer $n_{a,C}$ strictly between $K$ and $J$. Use all pairs $(k,x)$ with
$$
 0\le k\le K,\quad x\ge0,\quad
 -X_-\le x-(a+kZ)P\le X_+. \tag{2}
$$
At fixed $a,C$, for any two such pairs,
$$
 T_d^{n_{a,C}-k}(x)=T_d^{n_{a,C}-k'}(x')
 \quad\Longleftrightarrow\quad
 2^{-k}(x+d)\equiv 2^{-k'}(x'+d)\pmod m . \tag{3}
$$
The inverse powers are taken modulo the odd number $m$. For $m=1$ the condition is empty. In particular the **same** drift works for all the intervals of (2), and the time difference for a match in one track is prescribed.

There is a stronger common normalization. Put
$$
 B_{a,C}=P(a+n_{a,C}Z),\qquad
 R_{a,C}(k,x)=T_d^{n_{a,C}-k}(x)-B_{a,C}.
$$
For any two data sets, even with different $a,C$, these offsets are equal exactly when
$$
 2^{n_{a,C}-k}(x+d)-d-B_{a,C}
$$
has the same residue modulo $m$ for both. This compares translated outputs. It does not identify the physical outputs of different tracks.

Taking $L=(1+l)^{110}$ gives
$$
 X_+\ge J b^{-O_b((1+\log\log J)^{5500})}.
$$
Thus $\log_b(J/X_+)=o((\log J)^\epsilon)$ for every fixed $\epsilon>0$. The interval remains $o(J)$ and there are gaps between the rows. Neither the whole entry interval at drift $d$ nor the identification of distinct phases at the same row is asserted.

## 2. The multiplier and the terminal parameters

Take
$$
 p=\lceil J/b^{r+t}\rceil+1,\quad Z=p b^t+W,\quad
 n=r-t,\quad g=\lfloor T/2\rfloor,\quad q_0=t+L+5,\quad N=b^l .
$$
The letter $p$ here is the leading multiplier as in SingleDrift. We use exactly the slots of [SingleDrift, Sections 4–5](SingleDrift.md). We record their inputs and outputs to specify which estimates must be checked when $L$ changes.

With $G=L^5$, $E=L^{35}$, these sections provide $W\equiv1\bmod b$ of at most $L^{46}$ digits and $0\le C_0\le L^{16}$. On the final decreasing list of indices $j$ they prescribe the sequence
$$
 H_j=C_0-s(jp)-s(jW-1). \tag{4}
$$
The conclusions used below are as follows.

* For $j\le b^E$ one has $H_j\le L^2-s(jp)$. For $J_1\le j\le b^G$ with $j\equiv1\bmod b$ one has $H_j\le L^2-1000bDG$, and $|H_j|=O_b(G^3)$ throughout $J_1\le j\le b^G$.
* Here $M=N/b^4$, $J_0=N+M+1$ and $J_1=J_0+\lfloor M/l^3\rfloor$. Below $J_1$ the values in (4) are those of (10) in that note, including the initial rise and all the adjustable additions $D d_j$ at its final indices. They are independent of the incoming path. The auxiliary $h$ of that construction can be any integer $0\le h<D$ and $C_0$ increases by one with it.
* The residue $W\bmod D$ is independent of $h$ and the adjustable choices. In fact $W\equiv1-p\bmod D$. In the slot list the terms $1,\widehat p$ give this residue. Complements of multiples of $b^\ell-1$, constant pairs, modifications changing digit sums by multiples of $D$, and the extra threshold slots all contribute zero modulo $D$. Thus $Z\equiv1\bmod D$.

For the size bounds, the initial list has $O_b(l^{103})$ padded slots before the threshold slots are included, each using $O_b(L)$ digits before padding. Its baseline is $O_b(l^{103}L)=o(L^2)$. The threshold list has $O_b(G^2)$ slots of length $O_b(G)$ before padding, with total baseline $O_b(G^3)$. With $2E$ places per slot the length is $O_b(EG^2)<L^{46}$. All the remaining size comparisons there follow from $l^{104}=o(L)$, $L^{46}=o(t)$ and $G^3=o(T)$. In particular the product fields fit separately throughout the required indices. We choose $h$ so $1+C_0$ has the desired drift residue and use $c=-C_0\bmod D$ in (1). These choices precede the final adjustable additions. Since $P W=o(b^{r+t})$ and $C=O_b(T)$, the location of $d$ follows from the definition of $p$.

## 3. A separate high part for each track

Fix $a,C$ provisionally. We need a positive $w$ with
$$
 b^g w\equiv b^n-a\pmod Z,\qquad s(w)=Dn-C-C_0 . \tag{5}
$$
By (1) the right side is a multiple of $D$, say $D u$, with $2q_0\le u\le4t$ eventually. As $Z$ is prime to $b$ and to $D$, we may first find $0\le w_0<DZ$ satisfying the congruence and $w_0\equiv0\bmod D$. Then $s(w_0)\le Dq_0$. Take
$$
 j_0=u-s(w_0)/D,\qquad
 w=w_0+b^{q_0} Z(b^{j_0}-1).
$$
Here $j_0\ge q_0$ and $s(Z(b^{j_0}-1))=D j_0$ by complementation since $Z<b^{q_0}$. The low part does not overlap. This proves (5), with $w<b^{8q_0}$. Define
$$
 I=I_{a,C}=(b^n-b^g w-a)/Z,\qquad n_{a,C}=I-N .
$$
The numerator is $b^n(1-o(1))$ uniformly, giving $K<n_{a,C}<J$.

Write the position at assigned clock $i$ as $(a+iZ)P+y$. With $h_i=s(a+iZ)-C$ the signed formulas from SingleDrift now read
$$
 \begin{aligned}
 y'&=F(y)+h_i &&(0\le y<P),\\
 z'&=F(z)+C-Dr-s(a+iZ-1)
   &&(-P\le y<0,\ z=-1-y,\ z'=-1-y').
 \end{aligned} \tag{6}
$$
On a negative input $a+iZ>0$. A change of sign gives magnitude at most $H=100D(T+1)$ because $a+iZ<b^n$ for $i<I$. For $j=I-i$ with $1\le j\le b^{\lfloor T/3\rfloor}$ we have the crucial identity
$$
 a+(I-j)Z=b^n-b^g w-jZ,\qquad
 h_{I-j}=C_0-s(jZ-1). \tag{7}
$$
Indeed $jZ<b^g$, so the complemented integer is the disjoint sum $b^g w+(jZ-1)$. The high digit cost is exactly the amount in (5). When $j\le b^{\lfloor t/4\rfloor}$ the low field splits further into $jp b^t+jW-1$, so (7) equals (4). Also $\nu_b(a+(I-j)Z)=\nu_b(j)$ on this last range, since $Z$ is a unit modulo $b$.

Equations (6) in this range are therefore **identical on every track and at every allowed drift**. For the negative side one can equivalently write $y'=y+Dr-1+D\nu_b(j)-s(-1-y)+h_{I-j}$. The main estimate still needed is a uniform bound on $y$ when these last updates begin.

## 4. Entering the small signed region

Until a possible first failure we work in $-P\le y<P$. At every positive run the exact decreasing clock
$$
 v_i=b^n-1-a-iZ,\qquad h_i=Dn-C-s(v_i)
$$
has stride $Z$. The reverse estimate of [GrowingStride, Section 2](../comparison/GrowingStride.md) from floor $H$ gives a peak at most $b^{O_b(t^2)}$ with coefficient $Dn-C=O_b(t)$, also with this coefficient increased by one. Here $\log_b Z=O(t)$ and $\log_b H=O_b(\log T)$. On the negative side the depth in (6) has additive part at most $-4Dt$. Hence once $|y|\le H$ or a sign change has occurred, every negative run stays of magnitude at most $H$ and the positive peaks satisfy the preceding bound. In particular $t^2=o(T)$ keeps both charts valid.

We give the details before that first arrival. They are useful because the starting row number can have a large digit sum. Put $i_0=b^{n-q_0-2}$, so $k\le K<i_0$ and $a+i_0 Z<b^{n-1}/2$ for large $T$.

**Initial nonnegative run.** Through $i_0$ the height is at most $X_++b^{O_b(t^2)}$. At a crossing of the level $X_+$ the excess is at most $H$ by a single step estimate. On each nonnegative portion of the excess, subadditivity and $s(X_+)=1$ give the same reverse upper comparison with one extra unit. At $i_0$ we therefore have $y<b^A$, $A=T-13t$. The new clock origin has
$$
 s(a+i_0Z)\le s(a)+s(Z)\le2Dq_0 .
$$
Until a switch, the complement $v=b^A-1-y$ at clocks $i=i_0+j$ satisfies
$$
 v'\ge F(v)+ C-DA-s(a+i_0 Z)-s(jZ).
$$
The coefficient $C-DA-s(a+i_0 Z)$ exceeds $Dq_0+A_A$ where $A_A=O_b(\log T)$ is the increasing-clock allowance in [GrowingStride, Section 1](../comparison/GrowingStride.md). Indeed $C\ge D(r-5t)$ and $r=T-L-t$. That result keeps the complement nonnegative and forces it to reach $b^A$ while $jZ<b^{A+q_0}$, including the last output. The clock fits before $a+iZ=b^{n-1}$ by $A+q_0<n-2$. This proves the switch by first crossing.

**Initial negative run.** Write $u=\log_b X_-$. Before a switch, the depth stays below $b^{u+1}$. A fresh excess over $X_-$ is at most $H$ and its rule has coefficient at most $1-4Dt$ by subadditivity, preserving this bound. To force a switch use clocks just below $b^{n-1}$. For $v=b^{u+1}-1-z$ and $w'=b^{n-1}-(a+iZ)$, complementation in (6) gives the update
$$
 v_{\rm next}=F(v)+D(r-u-1)-C+D(n-1)-s(w').
$$
The explicit tree of [SquareRootReturn, Sections 1–3](../comparison/SquareRootReturn.md) at target exponent $u+1$ and stride $Z$ requires a complete decreasing residue list with exponent
$$
 u+1+\lceil\log_b Z\rceil+O_b(\sqrt{T\log T})
$$
and an additive coefficient $D\lceil\log_b Z\rceil+O_b(\sqrt{T\log T})$. The tree itself is independent of the stride. Since $t\le T^{1/4}$, taking $C_b$ sufficiently large makes this exponent at most $n-2$ and the available coefficient larger than required. The complete list in the necessary residue occurs after $k$ by the bound at $i_0$. Remaining negative would keep $v$ nonnegative and below the target throughout, which is impossible.

The initial bounds and the bounds after a switch are strictly smaller than $P$ for large $T$, justifying every use of the signed charts through the entry to the interval (7).

## 5. Reducing the preliminary peak

The bound $b^{O_b(t^2)}$ is too large to begin the short terminal construction. The space between exponents $g$ and $t$ permits a separate reduction. Start at $j=b^f$, $f=\lfloor T/3\rfloor$, reading $j$ downwards. For $0\le z\le b^{\lfloor f/3\rfloor}$,
$$
 s((b^f-z)Z-1)=s(Z-1)+Df-s(zZ)\ge Df/2
$$
eventually. This follows by complementing $zZ$ in the last $f$ digits. By (7), $C_0=o(f)$ and the initial peak has digit length $o(f)$. A positive run therefore falls by at least one per step until below $H$ or until a switch, within these steps. An initially negative input is already covered by the bound for negative runs.

For the rest of the range down to $j=b^{\lfloor t/4\rfloor}$ put
$$
 u_j=\lfloor(jZ-1)/b^t\rfloor=jp+\lfloor(jW-1)/b^t\rfloor .
$$
We have $h_{I-j}\le C_0-s(u_j)$. The $u_j$ decrease by $p$ or $p+1$. In every aligned block of $b^v$ integers, $v=\lfloor t/8\rfloor$, the latter step occurs at most once in the portion inside the block, since $b^v W<b^t$. From a positive input at most $H$, the one-block reverse bound of [GrowingStride, Sections 2–3](../comparison/GrowingStride.md) including one skipped unit gives peak
$$
 b^{O_b(L^{32})}=b^{o(t)}
$$
because $C_0\le L^{16}$ and $\log_b p=O(L)$.

For transfer between blocks, the first low clock in a new block is within $p+1$ of its top. Over the next $b^{\lfloor v/3\rfloor}$ inputs its digit cost is at least $Dv/2-O_b(1)$, by complementation and $p=b^{o(v)}$. A positive height inherited from the preceding peak decreases until it reaches the floor or switches before these steps end. If the last block is partial this descent cannot increase the peak. Fresh positive entries from the negative side are at most $H$. This proves the uniform $b^{o(t)}$ bound at $j=b^{\lfloor t/4\rfloor}$, independently of the number of blocks.

## 6. The common last updates

From now on (4) is exact. We detail how the hypotheses of [SingleDrift, Sections 3 and 6–7](SingleDrift.md) are met.

1. Use $H_j\le C_0-s(jp)$ from $j=b^{\lfloor t/4\rfloor}$ down to $j=b^E$. The entry has logarithm $o(t)$. Just below the first clock power the high digit cost returns any inherited positive portion below $H$, as in Section 5. The reverse bound at stride $p$ gives a peak $b^{O_b(L^{32})}=b^{o(E)}$. Apply the same argument from $j=b^E$ with $H_j\le L^2-s(jp)$ to get the peak $b^{O_b(L^4)}=b^{o(G)}$ at $j=b^G$.
2. Until $j=J_1$ every group of $b$ inputs contains the negative term from Section 2. At a provisional height $b^{G/2}$ the total gain of a positive run over a group is negative. On a sign change the new negative depth is $O_b(G^3)$ and the next gain in the signed coordinate is $Dr-O_b(G^3+\log T)$ or more. The descent and restart argument in SingleDrift therefore gives $-O_b(G^3)\le y\le 2H$ at $j=J_1-1$.
3. Equations (10)–(13) there use just (4), $r\sim T$, $\nu_b(a+(I-j)Z)=\nu_b(j)$ and this entry bound. The prescribed positive rise reaches $b^{30}M+\eta M+o(M)$ at $j=N+M$. The smaller comparison at $b^{30}M$ gives an $O_b(l)$ interval at the first adjustable index. The next contraction and finite folds in Section 7 of that note act on the entire containing interval, not on an individual starting value. Thus the **same choices** of all the remaining digits work for all $a,C,k,x$. The construction of $w,I$ can be made after those choices, since all bounds leading to this interval were uniform over them.

At $j=N$, the final offsets coincide exactly by their residue modulo $m$. This follows from the common folds and the invertibility of doubling on differences modulo $m$. At a fixed $a,C$ the shifted residue at clock $n_{a,C}=I-N$ equals $2^{n_{a,C}-k}(x+d)$. Subtracting $d+B_{a,C}$ gives precisely the residue of the final offset. This proves both (3) and the common normalization. $\square$

## 7. Shift to an arbitrary fixed external drift

Fix $e\ge0$. For any one allowed $d$, use a boundary $Y=V b^\lambda$ with $e+s(V)=d$, $b\nmid V$, and $b^\lambda>4J^2$. Then the local rule for offsets is $T_d$. Every point in (2) is below $2J^2$ for large $J$, and throughout the required steps the positions remain below $4J^2$ by $d=J+o(J)$, $n_{a,C}<J$ and $s(x)=O_b(T)$ at such positions. Thus (3) gives a family of meetings at the fixed external drift, simultaneously on every track. The physical boundary may depend on the chosen $d$.

The [integer checks](verify_delayed_remainder.py) verify the prescribed digit sums and residues, the exact final identities and both signs of the update. They use small multipliers in place of the long terminal program and do not test the asymptotic contraction by running the entire clock.
