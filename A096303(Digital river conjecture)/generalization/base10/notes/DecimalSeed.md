# Two starting scales for the decimal cycle of 3 and 6

Write $s=s_{10}$, $F(x)=x+s(x)$. Define
$$
 U(K)=10^{\lfloor K/18\rfloor},\qquad W(K)=10^{\lfloor K/45\rfloor}.
$$
For $\epsilon=0,1$ and $K+1-\epsilon\equiv0\bmod9$ use the decreasing clock
$$
 y'=\begin{cases}
 F(y)+1-s(t-1),&y\ge0,\\
 y+K+1-s(-1-y)-s(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
Both branches preserve the condition
$$
 (-1)^t(y-t+3)\equiv3\pmod9. \tag{2}
$$
Let $D_\epsilon(K)$ assert that (1) has a single output at clock zero from all inputs at clock $U(K)$ with $|y|\le W(K)$ satisfying (2). The added 1 in both branches is essential to the choice of words in [DecimalThree](DecimalThree.md).

**Seed theorem.** We have $D_0(9998)$ and $D_0(10^{1111}-2)$.

## 1. Preliminary bounds

For $K\ge9998$ the first $10^{\lfloor K/36\rfloor}$ steps take every input into $[-K/2,K+1]$. The positive cost $s(t-1)$ is at least $K/4-9$ there by complementing below $U(K)$, and both costs are at most $K/2$. The digit sums at state magnitudes up to $W(K)$ are at most $K/5+9$. Therefore until entry there is a loss of at least $K/40$ from above and a gain of at least $K/4$ from below. These steps suffice since $1+40W(K)/K<10^{\lfloor K/36\rfloor}$. Neither entrance can jump over the interval. During this reduction the interval is invariant, since on the positive branch the cost exceeds the digit sum plus 1 there. The lower bound persists thereafter.

Take $k=4$ or $1111$, $P=10^k$, $K=P-2$ and $\epsilon=0$. After this reduction set $z=y-P$ and $v=P-1-y=-1-z$. The nonnegative excess $z$ has rule $z'=F(z)+2-s(j)$ with $j=t-1$ and $z\equiv j-1-3(-1)^j-2$. A crossing from below is at most $9k-s(j)$ by $F(P-1)=P-1+9k$. A negative input always gives $z'<0$. Thus the comparison $A_2(9k-2)$ of [DecimalExit](DecimalExit.md), Section 1, applies while $z<P$.

For $k=1111$ the estimate $A_2(10^4)<10^{24}$ there suffices. For $k=4$ we sharpen one of the displayed bounds. In the proof of $A_3(16)$ the input to the last 100 updates is at most 143. On $j=99,\ldots,0$ use the same comparison $\max(16,F(x))+3-s(j)$ and the input residue $j-4-3(-1)^j$. Taking the greatest allowed input, and rounding down to the output residue, gives

| Quantity | Successive groups of ten updates |
|---|---|
|End|106, 114, 113, 121, 120, 128, 172, 243, 332, 430|
|Peak among outputs|136, 114, 113, 121, 120, 128, 172, 243, 332, 430|

This proves $A_3(16)\le430$. At pivot 100 the digit bound $G(99)=117$ in (3) of DecimalExit now gives
$$
 A_2(34)\le100+A_3(16)\le530 .
$$
Both bounds for $z$ are below $P$, justifying the rule by first crossing.

## 2. The word $t=2P-i$

For $0\le i<P$, $s(t-1)=9k+1-s(i)$. While $0\le v<P$ we therefore have
$$
 v'=F(v)-s(i),\qquad v-i-1\equiv6(-1)^i\pmod9. \tag{3}
$$
A negative input returns to the nonnegative side in one step in this region and for the rest of the word (1), since $y\ge-K/2$ and the costs and the digit sum of $-1-y$ are at most $9k+2$. The same holds for two preceding steps. A negative input thus has size at most $9k+2$ by the preceding cost. Its reset gives $v'=1+F(-1-y)+s(t-1)$. An entry from $z\ge0$ has $v'\le9k+1$. Hence every fresh interior entry is at most $3(9k+2)+2$, using $F(x)\le2x$. These bounds are below 200 and 40000, respectively.

At $t=P$ we have $y\ge0$ since the last positive-branch cost was 1. If $v$ is present, consider its final uninterrupted interior segment. No input on this segment with $i\equiv1\bmod10$ can have $v_i\ge i+1$, by the extended starting clocks in [DecimalDiagonal](DecimalDiagonal.md) and the exit theorem with target $P$. Nor can the segment start at $i=0$, since $v_0\equiv7$ there. It therefore starts at a fresh entry, possibly at the endpoint itself.

Use $j=i+1$ for the same states. The inequality $s(i+1)\le s(i)+1$ gives
$$
 v'\le F(v)+1-s(j),\qquad v-j\equiv3(-1)^j,\qquad
 v<j\ \text{at each input }j\equiv2\bmod10 .
$$
At $k=4$ the proof of [DecimalLag](DecimalLag.md), Section 2, with pivot 1000 gives $v\le999-734=265$ at $j=P$. At $k=1111$ [DecimalGap](DecimalGap.md) gives $v\le10^6-5000$ there. On the last step $i=P-1$ the state cannot increase since $s(i)=9k$. An entry on that step also satisfies the indicated bounds.

## 3. The word $t=P-i$

With $0\le i<P$, as long as $0\le v<P$ the update is
$$
 v'=F(v)-1-s(i),\qquad v-i-2\equiv6(-1)^i .
$$
A fresh entry from $z\ge0$ has size at most $9k$. At $k=1111$, use [DecimalForward](DecimalForward.md) at floor $10^7$ to get peak below $2\cdot10^{17}$.

At $k=4$ again advance the clock to $j=i+1$. Now $v'\le F(v)-s(j)$ in phase 3. In the first steps $1\le j<32$ the total possible rise while below 1000 is at most $\sum_{j=0}^{31}(27-s(j))=692$. Hence $v<1000$ through $j=32$. On $J=10^5+j$ the upper rule is $F(v)+1-s(J)$ in the same phase. The fixed pivot 1000 proof in DecimalLag applies from local time 32 of this power, since the excess is then absent. It gives $v\le1130$ throughout. These estimates exclude exit through $P$ and hence exclude further negative $y$.

## 4. Seven values and ten steps

At $k=4$ enter at $t=5140$. The bounds just proved give $-1131\le z\le530$. In this word the exact rule and residue on $z$ are
$$
 z'=\begin{cases}
 F(z)+2-s(t-1),&z\ge0,\\
 z+37-s(-1-z)-s(t-1),&z<0,
 \end{cases}
 \qquad z\equiv t-4+3(-1)^t . \tag{4}
$$

The following are interval bounds after each ten steps. For each single step round the two ends inward to the residue in (4) and take the least and greatest output separately on each sign present. Within magnitude 999 it suffices to try the two ends of each sign. Indeed $F$ is nondecreasing along each residue there, and $z-s(-1-z)=-1-F(-1-z)$. When the negative part extends farther, also try the first three and last three arguments on its residue, omitting repetitions. They suffice since the digit sum up to 1130 is at most 27, and moving three entries changes the linear term by 27. This is an interval comparison and permits additional intermediate states.

| Steps through | Consecutive bounds $(\min,\max)$ |
|---:|---|
|50|$(-1000,521),(-947,520),(-867,528),(-769,572),(-779,544)$|
|100|$(-780,498),(-772,506),(-728,514),(-657,513),(-568,521)$|
|150|$(-470,520),(-354,528),(-202,572),(-32,643),(-6,561)$|
|200|$(-7,461),(-8,361),(-9,261),(-10,161),(-11,61)$|

One further step gives $[-9,45]$ at $t=4939$. Only seven values on the required residue remain. Their exact images under (4) are

| $t$ | Possible values |
|---:|---|
|4939|$-9,0,9,18,27,36,45$|
|4938|$-22,-4,5,14,23,32$|
|4937|$-11,-2,7,16$|
|4936|$-6,3,12$|
|4935|$-13,-4,5$|
|4934|$-8,1,10$|
|4933|$-15,-6,3$|
|4932|$-10,-1,8$|
|4931|$1,19$|
|4930|$-12,15$|
|4929|$-1$|

All the inputs have thus agreed by $t=4929$. This gives $D_0(9998)$ by determinism.

## 5. The copy for $k=1111$

Take $t=P/10+u$ with $U(9998)=10^{555}\ge u\ge1$. Since $s(t-1)=1+s(u-1)$, on $z$ the rule is exactly (1) with $K'=9k-1=9998$, $\epsilon'=0$. Indeed $s(P+z)=1+s(z)$ for $z\ge0$ and $s(P+z)=9k-s(-1-z)$ for $z<0$ in the indicated bounds. The phase (2) is unchanged since $P\equiv P/10\bmod9$ and $P/10$ is even. At entry $|z|\le10^{24}<10^{222}=W(9998)$. The first seed therefore yields agreement, proving $D_0(10^{1111}-2)$. $\square$
