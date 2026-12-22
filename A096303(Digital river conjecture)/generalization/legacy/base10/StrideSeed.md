# Three signed phases on the even clock

> **Historical note.** These even-clock starting cases support [DecimalPairs](DecimalPairs.md). [DecimalTerminal](../../notes/base10/DecimalTerminal.md) gives the current ordinary-clock construction.

Use $s=s_{10}$, $F(x)=x+s(x)$, $\rho(i)=s(2i)$, $A=\{1,4,7\}$, $B=\{2,5,8\}$ modulo 9. In a signed word the positive integer $t$ counts **steps remaining**. The even clock of [StrideExit](../../notes/base10/StrideExit.md) is twice a step count. Put
$$
 U(K)=10^{\lfloor K/18\rfloor}/2,\qquad W(K)=10^{\lfloor K/45\rfloor}.
$$
For $\epsilon=0,1$ and $K\equiv2\epsilon-1\bmod9$ take
$$
 y'=\begin{cases}
 F(y)-2-\rho(t-1),&y\ge0,\\
 y+K-2-s(-1-y)-\rho(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
The phase $\chi=2^t(y-2t+2)\bmod9$ is unchanged. Write $S_\epsilon(K)$ if the inputs at $t=U(K)$ with $|y|\le W(K)$ have a single output at zero separately for each $\chi\in B$.

**Seed theorem.** Both $S_0(9998)$ and $S_0(10^{1111}-2)$ hold.

## 1. The two words at $P=10^k$

For $K\ge9998$ initial reduction gives $-K/2-2\le y\le K$ in the first $10^{\lfloor K/36\rfloor}/2$ steps. Indeed the positive clock costs are at least $K/4-10$ by complementing at $2U(K)$, and both clock costs are at most $K/2$. State digit sums up to the input bound are at most $K/5+9$. Thus a state above the interval loses at least $K/40$ and a state below gains at least $K/4$ per step, neither skipping the interval. The inequality $1+40W(K)/K<10^{\lfloor K/36\rfloor}/2$ suffices. The lower bound persists and the interval is invariant during this initial part.

Take $k=4,1111$ and $K=P-2$, $\epsilon=0$. Put $z=y-P$ and $v=P-1-y=-1-z$. While $0\le z<P$ we have $z'=F(z)-1-\rho(t-1)$ with entries at most $9k$ from below by $F(P-1)$. A negative input cannot give nonnegative $z$. By Section 1 of StrideExit the peaks are at most $R_{-1}(100)\le154$ for $k=4$ and $R_{-1}(10000)<10^8$ for $k=1111$, both below $P$. For the latter bound use the pivot 10000 and $R_0(100)\le196$. On the last $P$ steps and two earlier steps the costs are at most $9k+2$. The lower bound implies immediate return from a negative input, so each negative input on the last $P$ steps has magnitude at most $9k+4$ by the preceding cost.

For $t=P-i$, $0\le2i<P$, we have $\rho(t-1)=9k-\rho(i)$. In $0\le v<P$,
$$
 v'=F(v)+2-\rho(i),\qquad v-2i\equiv-2^{i-P}\chi\pmod9 .
$$
The local phase is in $A$ since $P$ is even. A negative input resets to $v'=4+F(-1-y)+\rho(t-1)$, and an entry from $z\ge0$ has $v'\le9k+1$. Thus all fresh entries are bounded by 216 and 40000 respectively.

At $t=P/2$, $y\ge-3$ since the last clock cost was 1. If the path ends this word in the interior, the last uninterrupted interior segment must lag at each even input clock $2i\equiv0,2,4\bmod10$ by StrideExit with target $P$. In particular it did not start at $i=0$. Thus the fresh entry bounds apply, also to a single endpoint. By [StrideForward](../../notes/base10/StrideForward.md) and [StrideGap](StrideGap.md) the respective endpoint ceilings are 188 and $10^5$.

On $t=P/2-i$, $0\le2i<P$, the interior now obeys
$$
 v'=F(v)+1-\rho(i),\qquad v-2i-1\equiv-2^{i-P/2}\chi\pmod9 .
$$
The initial exception $y<0$ resets as before. Further entries from $z\ge0$ are at most $9k$. The phase still belongs to $A$. Section 2 of StrideForward gives peak 1341 for $k=4$, and the larger-floor bound with $r=6$ gives peak below $2\cdot10^7$ for $k=1111$. This excludes any further negative $y$.

## 2. The first synchronization

At $k=4$, enter at $t=500$ in the second word. This is even clock 9000. By row IV of StrideForward the ceiling for $v$ is 188. Thus $-220\le z\le154$ suffices. The rule is
$$
 z'=\begin{cases}
 F(z)-1-\rho(t-1),&z\ge0,\\
 z+34-s(-1-z)-\rho(t-1),&z<0 ,
 \end{cases}
 \qquad z\equiv 2t-3+2^{-t}\chi .
$$
As in [UnitSeed](UnitSeed.md), on each sign round the interval inward to the required residue. The two ends suffice for extrema by monotonicity on the residue below magnitude 1000. Take the interval between the extreme outputs. These are the bounds after every five steps.

| $\chi$ | 495 | 490 | 485 | 480 |
|---:|---|---|---|---|
|2|$[-185,85]$|$[-194,31]$|$[-190,17]$|$[-184,14]$|
|5|$[-197,73]$|$[-191,16]$|$[-184,5]$|$[-172,8]$|
|8|$[-191,88]$|$[-188,37]$|$[-187,11]$|$[-187,2]$|

| $\chi$ | 475 | 470 | 465 | 460 |
|---:|---|---|---|---|
|2|$[-159,3]$|$[-138,6]$|$[-92,16]$|$[-56,16]$|
|5|$[-162,9]$|$[-126,18]$|$[-77,13]$|$[-35,10]$|
|8|$[-174,15]$|$[-141,12]$|$[-80,19]$|$[-32,22]$|

At 460 take the values between the indicated endpoints in steps of 9. The exact images give

| $\chi$ | 455 | 450 | 445 | Singleton $(t,z)$ |
|---:|---|---|---|---|
|2|$-7,2,11$|$-10,8,17$|$-12,-3$|$(421,3)$|
|5|$-1,8$|$2,11$|$-6,3$|$(442,-8)$|
|8|$5,14,23$|$-4,5,14$|$-9,0$|$(441,-2)$|

For phase 2 the additional pairs at $440,435,430,425$ are $(-9,0),(-8,10),(1,10),(-4,5)$ respectively. Agreement persists to zero.

## 3. The second synchronization

At $k=1111$ use $t=P/20+u$, $U(9998)\ge u\ge1$. Now $\rho(t-1)=1+\rho(u-1)$. On $z\ge0$ use $s(P+z)=1+s(z)$ and on $z<0$ use $s(P+z)=9k-s(-1-z)$. This is precisely (1) with $K'=9k-1=9998$, $\epsilon'=0$. The new phase is $2^{-P/20}\chi$ since $P\equiv P/10\bmod9$, again in $B$. At entry $|z|\le10^8<W(9998)$. The first case gives agreement at the second scale, proving the theorem. $\square$
