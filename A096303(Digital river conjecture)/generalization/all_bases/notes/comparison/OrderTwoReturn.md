# Return for an entire family of nonzero cycles

Let $b=3m+1$, $D=b-1=3m$, $M=b^2$, $s=s_b$ and $F(x)=x+s(x)$. The two residues $m,2m$ form a cycle of length two modulo $D$, even when $m$ is even. We prove a uniform theorem for this cycle by keeping track of the possible gaps in order. The estimates for $m\ge4$ use no table of local carries. The three smaller bases use separate short comparisons.

**Theorem.** Take any $m\ge1$. Let
$$
 v_{i+1}=F(v_i)+1-s(i),\qquad v_i-i\equiv m\ \text{or}\ 2m\pmod D .
$$
For $E=d\,b^n$, $1\le d\le D$, start with $i\le v_i<E$. If $i\le2$ or $i\ge b\lceil m/2\rceil$, the path reaches a value at least $E$ by clock $E$ without ever becoming negative. In the latter range the assertion applies at **every** checkpoint $i\le v_i$.

The restriction on starting clocks has a concrete cause. For $m\ge3$ the checkpoint $(i,v)=(2m+1,b)$ gives successive values $m+2,3,4-2m$, ending at a negative value. The proof below treats $m\ge4$ through Section 5 and the three remaining cases in Section 6.

This is a comparison theorem for a single increasing clock. Its application to two different starting phases of the actual river still requires a mechanism that changes their relative timing.

## 1. Indexing the possible gaps

All congruences in this note are modulo $D$ unless specified. Write
$$
 a_R=\left\lfloor\frac{3R-1}{2}\right\rfloor\qquad(R\in\mathbb Z).
$$
This lists the integers not divisible by 3, in increasing order. If $K=a_R=3l+\epsilon$ with $\epsilon\in\{1,2\}$ then
$$
 l=\left\lfloor\frac{R-1}{2}\right\rfloor,\quad
 \epsilon=1\ \text{for odd }R,\quad
 a_{R+1}=2K-3l,\qquad a_{R+2}=K+3.
$$
We call $R$ the index of $K$. These identities also apply at negative indices.

For a descending units digit $t=D,\ldots,0$ and fixed integer $a\ge-1$ we shall use the estimate
$$
 K'\le 2K-3\left\lfloor\frac{mK+t-1+a}{b}\right\rfloor . \tag{1}
$$
Both $K$ and $K'$ are in the list. Since
$$
 mK+t-1+a=lb+m\epsilon+t-1+a-l ,
$$
we get three rules, as long as $l\le m+t+a-1$.

* The index increases by at most one.
* If $t+a\ge2m+l+2$, the index decreases by at least one.
* An even upper bound $R\le J$ is preserved when $t+a\ge m+J/2+1$. Indeed only $R=J$ needs checking and then $\epsilon=2$.

The rules are one-sided. No monotonicity of the digit sum is assumed.

## 2. A reverse bound at the square of the radix

On a decreasing clock $j$ consider the comparison
$$
 x'\le F(x)+c-s(j),\qquad x\equiv j-c-1\pm m .
$$
The output must also have the prescribed residue at $j-1$, including at $-1$ when applicable. Either sign is allowed in a comparison. For the exact update the signs alternate. Define $A_c(H)$ as the supremum of values in such nonnegative runs, with any fixed coefficient at most $c$ and arbitrary starts or restarts at most $H$. These coefficients are integers. Empty input ranges cause no problem. We claim
$$
 A_{-1}(M)\le M+m a_{m+9}-2,\qquad A_0(M)\le3M. \tag{2}
$$

Use the actual coefficient $c\le0$ and write $z=x-M$. In each block $j=qb+t$ take $a=s(q)-c-1$. If $a\ge D-1$, replace it by the congruent integer in $[D-1,2D-2]$. This only weakens the upper bound. Such blocks are called high. Otherwise $-1\le a\le D-2$ and the value is unchanged. For $z\ge0$ we have
$$
 z'\le F(z)-t-a,\qquad z\equiv t-1+a\pm m .
$$
Write $z=mK+t-1+a$, and use the same convention with $t-1$ for the next output, even at $t=0$. The inequality $s(z)\le z-D\lfloor z/b\rfloor$ gives (1).

A fresh start has $z\le0$. When $z=0$ its index, if defined, is at most 2. For a crossing from $z<0$, the maximum $F(M-1)=M-1+2D$ gives
$$
 z'\le 2D-2-t-a,\qquad K'\le6-2(t+a)/m .
$$
Thus every injection has index at most 4 and, when $t+a\ge m+1$, at most 2. Negative $z$ ends an excursion. We only bound nonnegative excesses.

**Block transitions.** At the seam between $q$ and $q-1$ the change of $mK$ is $a_{\rm old}-a_{\rm new}-b$, a multiple of $D$. With no reduction of either $a$ this is $-D(1+\nu_b(q))$, so the index drops by at least two. If either block is high, the change is at most zero because it is strictly less than $D$. Every high block starts at index at most $m+5$. Indeed a preceding low block with $a\ge1$ ends at most at $m+3$ as shown below. One with $a=0$ ends at most at $m+9$, but the next projected $a$ is at least $D-1$, so the seam drops the index by at least four. A block with $a=-1$ is final. In a high block $R\le m+5$ gives $l\le m$. The first $2m-1$ inputs have $t\ge m+2$, so $t+a\ge2m+l+2$. Each step decreases the index or injects at most 2. When these steps end the index is at most 2, since $m+5-(2m-1)\le2$. The same decrease rule continues to hold because now $l\le0$. This proves the claim about high blocks by induction from the first block. A high step cannot increase $z$ except by an injection at most $2D$.

For a block with $a\ge1$ that is not high, suppose the starting index is at most $m+1$. During the first $m$ steps at $t=3m-j$, $0\le j<m$, the index is at most $\max(2,m+1-j)$ before the step and falls toward 2. In fact $l\le\lfloor(m-j)/2\rfloor$ and $m-j\ge\lfloor(m-j)/2\rfloor+1$. Thus $R\le2$ at $t=2m$. By the even-bound rule this persists down through the update at $t=m$ if $a\ge2$, and through $t=m+1$ if $a=1$. In the remaining $m$ or $m+1$ steps we may add one per step. The first injection in this last part is still at most 2, and subsequent injections are at most 4. The final bounds are $m+2$ for $a\ge2$ and $m+3$ for $a=1$.

After the seam these give at most $m+1$. A non-high successor of a block with $a=0$ can only have $a=-1$, and a block with $a=-1$ is necessarily final. We give the two exceptional calculations.

At $a=0$ the starting bound is $m+1$. The first $m-2$ steps give $R\le3$ because $m-j\ge3$ implies $m-j\ge\lfloor(m-j)/2\rfloor+2$. Use the even bound 4 through the step $t=m+3$. At $t\le m+2$ use $R\le m+6-t$, adding one per step down to the input at $t=0$. Indeed at $t\ge1$, $l\le\lfloor(m+5-t)/2\rfloor\le m+t-1$. At $t=0$ the floor in the index rule may be $-1$ instead of zero, so allow three increases on this step. The endpoint is at most $m+9$.

The preceding bounds cover a truncated initial block and every injection. For $a\ge1$ in a low block the excess is at most $\tfrac32 m(m+3)+2D$. At $a=0$ before the final output it is at most $\tfrac32m(m+6)+D$. Both bounds are at most $m a_{m+9}-2$, which also bounds the last output by $z'=mK'-2$. In particular when $c\le-1$ this proves the first bound in (2).

The remaining block with $a=-1$, if present, is last. Use $z\le m a_{m+9}-2\le bD/2$ at entry. While $z<2M$ each gain for $z\ge0$ is at most $2D+2-t$ by the digit sum. An injection is at most $2D$, and
$$
 m a_{m+9}-2+b(3D/2+2)<2M
$$
because $m a_{m+9}-2<bD/2$ for $m\ge4$. This proves the second bound in (2) by first crossing.

## 3. Larger reverse entries

Two consequences of (2) are
$$
 A_0(b^r)\le b^{6r}\quad(r\ge2),\qquad
 A_0(D(p+1))\le3b^p\quad(p\ge2). \tag{3}
$$
For clarity, the coefficient argument in Section 3 of [Note 03](../../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex) works with the two residues above. Translating a block of clock length $b^n$ changes the effective coefficient by minus the digit sum of its prefix and gives exactly the required local residue set. In particular if $A_0(H)\le b^\ell$, $\ell\ge3$, then
$$
 A_1(H)\le b^{2n_0},\qquad n_0=\lceil3\ell/2\rceil+1 .
$$
To see this, partition into blocks of length $b^{n_0}$. In a nonfinal full block, from height at most $b^\ell$ the gain up to any of its first $u\le b^\ell$ uninterrupted steps is at most
$$
 (D\ell+1-Dn_0)u+\sum_{j<u}s(j)\le-u .
$$
This uses the mean bound $D/2$ on each digit in a prefix beginning at zero. A restart within the block is covered by $A_0(H)$, as is an incomplete initial block with nonzero prefix. Thus these blocks preserve $b^\ell$. In the final block the crude bound $b^\ell+(2Dn_0+1)b^{n_0}<b^{2n_0}$ suffices by first crossing.

For $A_0(b^r)$ start at $r=2$ with (2). At $r\ge3$ subtract $b^r$ from the state while above that pivot. Entries from below are at most $Dr$ and the coefficient increases by one, so
$$
 A_0(b^r)\le b^r+A_1(Dr).
$$
When $Dr\le M$ use the coefficient estimate with $\ell=3$, giving $A_1(M)\le b^{12}$. Otherwise $r\ge b+2$ and $v=\lceil\log_b(Dr)\rceil<r$. Use induction with $\ell=6v$ to get exponent $18v+2\le6r-1$. The latter inequality follows from $v\le2+\log_b r$ at $r=b+2$ and the growing margin thereafter. This proves the first assertion. For the second, use (2) when $D(p+1)\le M$. Otherwise $p\ge b+1\ge14$. Through $p=30$ use $D(p+1)\le b^3$ and $A_0(b^3)\le b^3+b^{12}<b^{13}$. From $p=31$ onward $6\lceil\log_b(D(p+1))\rceil\le p$ by the same estimate.

## 4. A carry of order at least two

At a checkpoint take the highest differing position $k\ge2$ in $i,v_i$. Put $C$ equal to the next multiple of $b^k$ above $i$, so $C+b^k\le E$ and $\nu_b(C)=k$. Write $i=C-u$, $v_i=C+z$, $H=Dk$, $r=C-v$. The first output displacement is
$$
 r'=H-2-F(z)-s(u-1).
$$
For a loss $r'>u-1$, so $u\le H$. Until a new checkpoint or the boundary, the continuing states satisfy $r>0$ and $x=r-1$ has the comparison
$$
 x'=F(x)-1-s(j),\qquad x\equiv j\pm m,\qquad j=u-1
$$
with $j$ decreasing. The first input to this comparison is at most $H$. As usual the formulas apply up to the first failure of the adjacent-block bounds.

### Carries of orders 2 and 3

Here write $u+z=mh$ at the initial crossing and put $V(y)=\sum_{a\ge1}\lfloor y/b^a\rfloor$. At the first loss the actual lag divided by $m$ is
$$
 L=3k-2h+3(V(z)+V(u-1))\le3k-h-\epsilon,
 \qquad h\equiv\epsilon\pmod3,\quad\epsilon=1,2 .
$$
The equality follows from $s(y)=y-DV(y)$. The inequality follows since $V(z)+V(u-1)\le(mh-1)/D<h/3$. Thus $h\le4$ for $k=2$ and $h\le7$ for $k=3$.

If there is a pre-boundary step left, its first clock is $j=u-2$. Write $j=qb+t$, $x=mK+t-1+a$ with $a=q+1\in[1,3]$. Then $K=L+3q$ at that first clock, and (1) holds throughout. There is only one entry. Each seam drops the index by two.

* For $k=2$, if $q=0$ and $h=1$ the index begins at most at 3 and there are at most $m-1$ steps left. For $q=0$ and $h\ge2$ the initial index is at most 2, so the even bound 2 through $t=m+1$ gives endpoint at most $m+3$. If $q=1$ then $h=4$ and $L\le1$. The initial index is at most 3, and $u-1-b\le m-2$ steps remain in that block. The next block starts at most at $m-1$ and Section 2 gives the bound $m+3$.
* For $k=3$ and $q=0$, the initial index is at most 5. Use the even bound 6 through $t=m+3$, then allow $m+3$ increases. For an initial $q=1$, we have $h\ge4$. If $h=4$, the initial index is at most 5 and at most $m-2$ steps precede the seam. Otherwise $L\le2$, so the initial index is at most 4. Use the even bound 4 through $t=m+1$ at $a=2$, leaving $m+1$ possible increases. In both cases the block with $q=0$ starts at most at $m+3$. It drops to at most 6 in its first $m-3$ steps since, with $j$ steps already taken, $m-j\ge4$ gives $m-j\ge \lfloor(m+2-j)/2\rfloor+1$. Then use the even bound 6 as above. Finally an initial $q=2$ requires $h=7$, $L\le1$. The initial index is at most 5 and at most $m-3$ steps precede the first seam. Both subsequent blocks are covered by Section 2.

For $k=2$ this gives index at most $m+3$ throughout. For $k=3$ allow a correction at the last update. In the last $m+3$ steps the incoming bound is $m+8-t$, giving $l\le\lfloor(m+7-t)/2\rfloor\le m+t$ for $t\ge1$. At $t=0$ it is enough to use $l\le m+1$ and allow three index increases instead of one. Thus the final bound is $m+11$. In the earlier steps of both arguments $l\le m+t+a-1$ holds directly from the displayed bounds. These applications of (1) have no injections after their initial input. Since $r=mK+t+a$, throughout the comparison we have
$$
 r\le \tfrac32m(m+3)+D+3\quad(k=2),\qquad
 r\le\tfrac32m(m+11)+D+3\quad(k=3).
$$
Both bounds fit in $b^k$. At $C$ itself, $r=mK$ with index at most $m+3$ or $m+11$, respectively. If $u=1$ there is no intervening step and the first displacement already has this property.

### Higher orders

For $k\ge4$ with $H\le M$, (2) gives $r\le M+m a_{m+9}-1$. For $H>M$ let $p=\lfloor\log_b H\rfloor\ge2$. Subtract $P=b^{p+1}$ from $x$ when $x\ge P$. The new coefficient is zero and crossings from below inject at most $D(p+1)$. By (3),
$$
 r\le 1+(b+3)b^p\le (b+3)H+1 .
$$
All these bounds are below $b^k$. In the last case use $k\ge b+2$ and $(b+3)Dk+1<b^k$.

### After the boundary

At $C+j$ while $r>0$ the update is
$$
 r'=r+s(r-1)-H+s(j). \tag{5}
$$
For $k=2,3$ keep the index of the lag divided by $m$, so $r+j=mK$. Until $j=b$, (5) gives
$$
 K'\le 2K-3k-3\left\lfloor\frac{mK-j-1}{b}\right\rfloor .
$$
For $k=2$ the starting index is at most $m+3$, so $l\le m-1$. Since $m\epsilon-j-1-l\ge-b$, its index drops by at least $2k-3=1$. Hence the first $r\le0$ occurs by $j=m+3$. For $k=3$, $l\le\lfloor(m+10)/2\rfloor\le m+3$. For the first $m+1$ updates $m\epsilon-j-1-l\ge-b$ still holds. Hence each step drops the index by at least 3, enough since $3(m+1)\ge m+11$. In either calculation $r$ decreases while positive.

For $k\ge4$ and $H\le M$, take $J=b+2$. The digit sum in (5) is at most $2D+1$. A positive displacement then decreases on every step, and the total decrease in $J$ such steps is at least
$$
 (b+2)(2D-1)-bD/2-3 > M+m a_{m+9}-1 .
$$

For $H>M$ take $J=b+2m$. Since $r-1\le (b+3)b^p<2b^{p+1}$, the digit sum is at most $(p+1)D+1$. Again the displacement decreases on every positive-input step. We have
$$
 (2m-3)H>1+J((p+1)D+1)+bD/2+m(2m+1).
$$
For $p=2$ use $H\ge D(b+2)$ since $H$ is a multiple of $D$ strictly above $b^2$. After substitution the difference is positive at $m=4$ and has positive coefficients in $m-4$. For $p\ge3$ it suffices that $(2m-3)b^p>1+J(p+3)D$, immediate at 3 and preserved on increasing $p$. Thus in $J$ steps the decrease would exceed $(b+3)H+1$. This proves first passage to $r\le0$ in every case.

If recovery has not yet occurred, put $L=C+j-v$ for the actual lag. At first passage to $r\le0$ we have $0<L\le j$. For $j<b$ the possibilities are $L=m,2m$. On the right, $L'=2L$. If this puts the state on the left, $r=L-j$ at that new clock is at most $3m$ since the first right-side clock was at least $m$. From the left at $j<b$ one has $L'=2L-H$. The only additional positive lag is $4m$, and the only left-to-right transition with lag still positive is $4m\mapsto2m$ for $k=2$. Thus through $j=b$ the possible positive lags are $m,2m,4m$.

For $H\le M$ we have reached the right by $j=b+2$. At $j=b$ a remaining lag $4m$ from an earlier crossing is on the left and gives $L'=8m-H-D<0$. If the first passage occurs at $b,b+1$ or $b+2$, only the lags $m,2m$ are possible. On the right between $b$ and $b+3$ they give $L'=2L-D$, hence at most two more steps suffice.

For $H>M$ the first passage can occur as late as $b+2m$. While $b\le j<2b$ on the right, $L'=2L$ if $j-L\ge b$, and $L'=2L-D$ otherwise. A passage to the left now gives recovery in a single further step by (5), since $H>M$ and all the displacements in this repair are below $2b$. Here are details of the short alternatives. At $j\le b+2m$ the lag on the right is one of $m,2m,4m,5m$. Before $b+2m$ a lag $m$ or $2m$ either recovers or remains in that pair. The lag $4m$ gives $5m$ and $5m$ gives $7m$ if still on the right. From $b+2m$ onward the positive lags follow a subpath of $m,2m,4m,5m,7m$. The last of these is necessarily on the left since $b+2m+4<7m$. These steps all occur before $2b$.

The first overshoot from (5) has size at most $H$, and all repairs stay in the adjacent blocks before recovery. In particular $2b<b^2$. This finishes the proof of return through every carry of order at least two.

## 5. The first digits and completion of the proof

Put $B=b\lceil m/2\rceil$. For a checkpoint at $i\ge B$, a differing units digit alone doubles the gap exactly. At highest differing position one, the [reflection identity](Returns.md) gives return by $C+u<C+b$, since the quotient $C/b$ is now at least $\lceil u/2\rceil$ on every loss. Together with Section 4 this handles all such clocks.

It remains to get from $i\le2$ to $B$, unless the upper exit has already occurred. At each checkpoint write $v_i-i=mK$, $K=a_R$. While $i<B$ and $v_i<M$, put $t=i\bmod b$. The two-digit formula gives the identities
$$
 K'=2K-3\left\lfloor\frac{t+mK}{b}\right\rfloor,\qquad
 R'=R+1-2\left\lfloor\frac{t+m\epsilon-l}{b}\right\rfloor .
$$
For positive $K$ this loses at most one index. At $0\le t\le m$ it gains at least one. At $m+1\le t\le2m$ it gains at least one on odd indices, so this middle part costs at most one index in total. Here the parity alternates.

In the first units block the path begins with index at least 1 and gets at least $m-1$ initial gains. In each subsequent block it gets all $m+1$ gains. At the first two steps of the middle part the gain is at least one regardless of parity because at $t=m+1$ we have $R\ge m$ and $l\ge1$, and at $t=m+2$ we have $R\ge m+1$ and $l\ge2$. The rest of the middle part costs at most one index. Thus this part ends with index at least $m+1$. The remaining $m$ updates leave index at least 1. These estimates hold for partial blocks as well, with positive index at every clock.

If an input at or above $M$ occurs in this initial range, the next gap is at least $M-B-D-\lceil m/2\rceil$, greater than $6m^2$. Its index is at least $4m$, and even losing one index at each remaining step of the current units block cannot invalidate positivity. This also handles repeated such inputs. We have therefore either exited or reached $B$ at a checkpoint.

Every further return advances the clock strictly. Each local passage stays nonnegative and finishes by $E$, or reaches the target earlier. An infinite sequence of checkpoints strictly below the target is impossible. This proves the theorem for $m\ge4$. $\square$

## 6. The three small parameters

For $m=3$ the theorem follows from [the decimal diagonal](../../../base10/notes/DecimalDiagonal.md), whose late starting range begins at 8. For $m=1,2$ we prove the assertion at **all** checkpoints. A one-digit loss is covered by [the reflection identity](Returns.md) even at the first positive boundary, since $\lceil m/2\rceil=1$. For higher carries use the formulas of Section 4. We include the elementary bounds to avoid relying on the longer finite checks in the earlier individual radix arguments.

### Three short reverse words

Use $G(x)=\max_{0\le y\le x}F(y)$. It is enough to try $x$ and the last numbers below each power-of-$b$ cut, namely $b^l\lfloor x/b^l\rfloor-1$ when nonnegative. This follows by looking at the most significant differing digit between $x$ and $y<x$. For a floor $H_0$ and ceiling $V$ begin at $V$ and take
$$
 X'=\max(H_0,G(X)+c-s(j)),\qquad j=b^n-1,\ldots,0 .
$$
Here are the successive ceilings after each group of $b$ steps. In each row the peak including the input is the larger of the input and the last number.

| $b$ | $H_0$ | $n$ | $V$ | $c$ | Group ends |
|---:|---:|---:|---:|---:|---|
|4|16|2|23|$-1$|17, 18, 19, 23|
|4|16|2|23|0|20, 19, 23, 38|
|4|64|3|78|$-1$|65, 66, 67, 68, 66, 67, 68, 69, 67, 68, 69, 70, 68, 69, 70, 78|
|4|64|3|78|0|68, 67, 68, 69, 67, 68, 69, 70, 68, 69, 70, 78, 83, 87, 102, 122|
|7|49|2|85|$-1$|71, 54, 55, 58, 59, 62, 85|
|7|49|2|85|0|80, 83, 106, 111, 134, 175, 236|

For example the first row begins with $G(23)=28$, and the four costs including the coefficient are $7,6,5,4$. These give the first group end 17. The coefficient $-1$ lines preserve the incoming ceiling. All nonfinal blocks in a coefficient-zero word have coefficient at most $-1$, so concatenation gives the listed peak bounds at arbitrary depth. Restarts in an initial suffix are allowed since the floor is always supplied.

Here is the minor adjustment to Section 3. In both bases $A_0(M)<b^3$. The coefficient proof gives the more precise bound $A_1(M)\le b^3+(12D+1)b^6$. Thus in base seven
$$
 A_0(7^3)\le 7^3+A_1(18)\le686+73\cdot7^6<2\cdot7^8 .
$$
The induction $A_0(b^r)\le b^{6r}$ remains valid. In base four for $6\le r\le11$ use $A_0(Dr)\le122<4^4$ before raising once. In base seven for $9\le r\le10$ use $A_0(Dr)<7^9$ before raising. For all remaining $r$ with $Dr>M$, $18\lceil\log_b(Dr)\rceil+2\le6r-1$ as required. In particular we may use
$$
\begin{array}{c|l}
 b& \text{bounds on } A_0(D(p+1))\\ \hline
 4 &38\ (p=3,4),\quad122\ (5\le p\le20),\quad4^p\ (p\ge21),\\
 7 &236\ (3\le p\le7),\quad 2\cdot7^p\ (p\ge8).
\end{array}
$$
For $21\le p\le30$ in base four use $A_0(4^4)\le4^4+A_1(12)<4^{13}$. For $8\le p\le30$ in base seven use the displayed bound at $7^3$. For $p\ge31$ use $6(2+\log_b(p+1))\le p$ in both cases.

### Carry bounds

For the lowest orders use $R=0$ and read $j=H-1,\ldots,0$ where $H=Dk$. At each step form
$$
 \max\big(\{H-2\}\cup\{F(x):0\le x<R,\ x\equiv j\pm m\}\big)-s(j)
$$
and round down to one of the residues $j\pm m$ to obtain the next $R$. This is the first-loss bound with an injection at any clock, as well as the continued bound on $r$ before $C$. The calculation is short because for each of the two residues only its largest input is needed in the ranges here, all below $b^3$. When adding $D$ below $b^3$ there are at most two carries. The rows give all successive upper values, ending at $C$.

| $b$ | $k$ | Values of $R$ |
|---:|---:|---|
|4|2|1, 3, 1, 1, 3, 4|
|4|3|4, 3, 4, 4, 6, 4, 4, 6, 7|
|4|4|4, 6, 7, 7, 6, 7, 7, 9, 8, 9, 9, 11|
|4|5|7, 9, 10, 7, 9, 10, 10, 9, 10, 10, 12, 13, 13, 15, 19|
|4|8|16, 18, 19, 19, 18, 19, 19, 21, 17, 16, 18, 19, 16, 18, 19, 19, 18, 19, 19, 21, 20, 21, 21, 23|
|7|2|3, 6, 7, 10, 11, 8, 3, 6, 7, 10, 11, 14|
|7|3|9, 12, 13, 16, 11, 10, 9, 12, 13, 16, 17, 14, 15, 14, 17, 18, 21, 28|
|7|4|15, 18, 19, 16, 15, 16, 15, 18, 19, 22, 17, 16, 15, 18, 19, 22, 23, 22, 21, 24, 25, 28, 35, 44|

The line for $k=8$ covers $k=6,7$ by taking a suffix. Now use (5), with the largest input in each of the two allowed residues $r\equiv-j\pm m$. The following rows end at the first guaranteed nonpositive displacement.

| $b$ | $k$ | Upper path from $C$ |
|---:|---|---|
|4|2|4, 1, $-4$|
|4|3|7, 1, $-7$|
|4|4|11, 3, $-6$|
|4|5|19, 7, $-4$|
|4|6 through 8|23, 9, $-6$|
|7|2|14, 9, 2, $-7$|
|7|3|28, 19, 8, $-5$|
|7|4|44, 27, 12, $-5$|

For the remaining orders the following coarser ceilings suffice. They bound $r$ throughout the left-hand part, including the clock $C$. Each pivot is subtracted from $r-1$. If the initial value can already exceed the pivot, its excess is included in the floor for $A_0$.

| $b$ | Range | Pivot or comparison | Ceiling | Post steps $J$ |
|---:|---|---|---:|---:|
|4|$9\le k\le10$|16, $A_0(16)$|55|4|
|4|$11\le k$, $p=2$|64, $A_0(16)$|103|6|
|4|$p\ge3$|$4^{p+1}$, $A_0(3(p+1))$|$4^{p+1}+1+A_0(3(p+1))$|6|
|7|$5\le k\le8$|$A_{-1}(49)$|86|6|
|7|$54\le H\le98$|49, $A_0(49)$|286|10|
|7|$H>98$, $p=2$|343, $A_0(49)$|580|10|
|7|$p\ge3$|$7^{p+1}$, $A_0(6(p+1))$|$9\cdot7^p+1$|10|

As before $p=\lfloor\log_b H\rfloor$. In the constant rows digit ceilings in order are $9,9,13,18,19$. For digit ceiling 13 use that $r-1<2\cdot49$. In the rows with $p\ge3$ one may use $(p+2)D$. Substitution gives
$$
 J(H-S)-\sum_{j<J}s(j) > \text{the ceiling on }r ,
$$
where $S$ is the chosen digit ceiling. At $p=3$ the minimal $H$ is 66 or 348, respectively. The increases in $H$ dominate the logarithmic digit bound thereafter. This proves the claimed step counts, with decreasing positive displacements. All pre-boundary bounds are below $b^k$.

### The first values to the right

In base seven, up to $j=b$ the lag calculation of Section 4 is still valid. From $j=b$ a lag $4m$ on the left recovers immediately, and lags $m,2m$ give recovery by $j=9$. For the latter statement $j=7$ gives local value 5 or 3, and the paths begin $5\to10$ and $3\to6\to11$. For $j=8,9,10$ in the larger orders we list the additional local possibilities below.

In base four with $k=2,3$, the possible positive displacements at $C$ are respectively in $\{1,2,4\}$ and $\{1,2,4,5,7\}$. Using (5), the first update either gives a checkpoint or leaves $r=1$, followed by a checkpoint. In the next five orders the first nonpositive displacement occurs by $j=2$. The larger orders use $j\le6$.

In the table the second entry is the first clock $j$ and the last column gives successive values of $v-C$ at consecutive clocks. Initial pairs on the interior of a line require just its suffix. These lines cover every $0\le v-C<j$ in the indicated ranges with $j-(v-C)\equiv\pm m$.

| $b$ | $j$ | Local values |
|---:|---:|---|
|4|1|0, 0, $-1$|
|4|2|1, 1, 0, 0, $-1$|
|4|3|2, 2, 4, 4, 3, 3, 5, 5, 4, 1, 0, $-3$|
|4|4|3, 6|
|4|5|1, 1, 0, $-3$|
|4|5|3, 5, 5, 4, 4, 3, 3, 2, 2, 1, $-2$|
|4|6|2, 2, 1, 1, 0, $-3$|
|7|8|0, $-1$|
|7|8|4, 7, 6, 9, 8, 5, 4, 7, 6, 9, 8, 5, 4, 1, 0, $-3$|
|7|8|6, 11|
|7|9|1, 0, $-3$|
|7|9|5, 8, 7, 4, 3, 0, $-1$|
|7|10|2, 1, $-2$|

At a negative local output at clock $j$, set $r=-(v-C)>0$. The next lag by (5) is
$$
 r+s(r-1)+s(j)+j+1-H.
$$
Before subtracting $H$ the expression is at most 11 for the first two base-four lines, at most 25 for all base-four lines, and at most 34 for base seven. The respective lower bounds on $H$ when these cases are needed are 12, 27 and 54. This completes recovery strictly inside the permitted blocks. Thus the asserted comparison holds for every radix $b\equiv1\bmod3$. $\square$

The argument concerns the order-two cycle even when the odd part of $b-1$ has other cycles. It makes no claim about return in those other cycles.
