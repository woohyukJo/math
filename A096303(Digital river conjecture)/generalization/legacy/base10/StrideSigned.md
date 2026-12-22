# Lifting the three signed phases on the even clock

> **Historical note.** This induction lifts the even-clock pairings. [DecimalTerminal](../../notes/base10/DecimalTerminal.md) brings the six unit phases together on the ordinary clock.

Use $S_\epsilon(K)$, $\rho(i)=s_{10}(2i)$ and the phase $\chi=2^t(y-2t+2)\in B$ of [StrideSeed](StrideSeed.md). Put
$$
 k_2=(10^{1111}-1)/9,\qquad k_{j+1}=10^{k_j}\quad(j\ge2).
$$

**Theorem.** We have $S_0(9k_j-1)$ for $j\ge2$ and $S_1(9k_j-8)$ for $j\ge3$. The latter parameter is $9(k_j-1)+1$ and will match rows one decimal place below the ordinary construction.

## 1. Reverse bound

For $k=k_j$, $j\ge2$, we need
$$
 R_7(9k+20)\le9k+k/2 . \tag{1}
$$
Here $R$ denotes the reverse bound on even clocks in [StrideExit](../../notes/base10/StrideExit.md). At floor 10020 remove the pivot 10000. The bound $R_2(100)<10^7$ gives $R_1(10020)<10^8$. Starting at exponent 8, the raises in (2) of StrideExit give

| $c$ |2|3|4|5|6|7|8|
|---|---:|---:|---:|---:|---:|---:|---:|
| $n$ |13|25|43|70|112|175|270|
| New exponent |16|28|46|74|116|179|274|

At $k=k_2$, the pivot $9k+1=10^{1111}$ has weight one and the excess has coefficient 8 with entries at most 10020, since $G(10^{1111}-1)=10^{1111}+9998$. Hence $1+10^{274}<k/2$ suffices. At subsequent scales $k=10^a$, remove the pivot $9k$, of weight 9. The excess has coefficient 16 with entries at most $9a+16$. With $r=\lceil\log_{10}(9a+16)\rceil$ the exponent $4r$ for $R_1(10^r)$ increases by at most a factor of 4 in each of 15 raises. Thus the excess is bounded by $10^{4r\cdot4^{15}}<k/2$ since $a\ge k_2$ and $r\le3+\log_{10}a$. This proves (1).

## 2. Two equal words

Assume $S_0(9k-1)$ and take
$$
 P=10^k,\quad T=9P,\qquad (K,\epsilon)=(T-1,0)\ \text{or}\ (T-8,1).
$$
The initial reduction of StrideSeed gives $-K/2-2\le y<T$. Write $z=y-T$ and $v=T-1-y$. On $0\le z<P$ the upper rule has coefficient 7 on the decreasing even clock. Entries are at most $9k+20$ by $s(y)\le9k+8$ below $T$, and a negative input returns below $T$. Thus $z\le9k+k/2<P$ by (1). On the final $19P/2$ steps a negative input has magnitude at most $9k+20$ and returns to the interior in one step, by the persistent lower bound and clock costs also on the two preceding steps.

Take $t=t_0-i$ with $t_0=19P/2$ and then $10P/2$, each for $0\le2i<T$. In both portions $\rho(t-1)=9k+8-\rho(i)$. Indeed when $2i=lP+r$, $0\le l<9$, the leading prefixes of $2(t-1)$ are $18-l$ and $9-l$ of weight $9-l$, and the suffix $P-2-r$ has weight $9k-1-s(r)$. The rules are
$$
\begin{array}{rl}
0\le v<T:&v'=F(v)+2-\rho(i),\qquad v-2i\equiv-2^{i-t_0}\chi\pmod9,\\
y<0:&v'=T-K+2+F(-1-y)+\rho(t-1+\epsilon),\\
z\ge0:&z'=F(z)-1-9k+\rho(i).
\end{array} \tag{2}
$$
Here $2t_0\equiv1\bmod9$ and $t_0$ is even, so the interior phase belongs to $A$. Fresh entries are bounded by $40k$. At either endpoint $y\ge-3$ by the last clock cost 1.

Put $r=\lceil\log_{10}(40k)\rceil$, $a=\max(7,r+1)$ and $J=10^{2a+1}$. By [StrideForward](../../notes/base10/StrideForward.md) any fresh interior entry at $2i\ge J$ has peak below $2\cdot10^a$. We have $2\cdot10^a<P/20$ and $(J+20)(9k+10)<P/20$ since $k\ge k_2$ and $a\le4+\log_{10}k$.

At the first endpoint, a final uninterrupted interior segment must lag at each even input clock ending in 0, 2 or 4. Otherwise StrideExit forces an upper exit through $T$. If the segment begins during the last $Q=P/10$ even clock units it is late. Otherwise subtract $T-Q=89Q$ from position and even clock during these last units. The nonnegative excess starts absent, receives entries at most $9(k-1)$ by the digit bound at $89Q-1$, and obeys the same lag tests in $A$. The lag estimate gives $v\le T-Q+Q/2$ at the end. Thus any interior input at the start of the second word has gap at least $P/20$.

## 3. The one low entry

At the second word an interior start is a checkpoint. An initial negative $y$ gives a checkpoint at $i=1$ by (2). For $z\ge0$ the bound (1) gives entry within two steps: a first excess surviving to $i=1$ is at most $k/2+9\lceil\log_{10}(10k)\rceil$, so an entry at $i=2$ is at least 4.

At $i=1$ the only possible entry below the even clock 2 is $v=1$ by the phase modulo 3. Its consecutive outputs are
$$
 2,\quad2,\quad0,\quad-6 .
$$
Thus at $i=5$ we have $z=5$ and the last rule of (2) gives $v=9k-11$ at $i=6$. This is a checkpoint at even clock 12, an allowed starting clock. All these cases therefore give an upper exit through $T$ by StrideExit. Every such exit is late by the gap and the increment bound $9k+10$. The reset and all subsequent interior entries are late. At $t=P/2$ either $y\in\{-3,-2,-1\}$, $z\ge0$, or $0\le v<2\cdot10^a$.

## 4. The smaller signed copy

On $t=P/2-i$, $0\le2i<P$, the interior update is $v'=F(v)-7-\rho(i)$ with phase in $A$. A negative initial input resets in one step and fresh entries are bounded by $40k$. At floor $10^{a+1}$ StrideForward bounds the peak by $2\cdot10^{a+2}$, below $W(9k-1)-1$. This and (1) give $|z|<P$ after the first step.

At $t=9P/200+u$, $U(9k-1)\ge u\ge1$, the clock cost is $9+\rho(u-1)$. Since $y=T+z>0$, use $s(T+z)=9+s(z)$ on the positive side and $s(T+z)=9k+8-s(-1-z)$ on the negative side. The new rule is exactly that of StrideSeed at $(9k-1,0)$ with phase $2^{-9P/200}\chi\in B$. Its magnitude at entry is at most $W(9k-1)$. Thus $S_0(9k-1)$ gives agreement within each phase, proving both higher assertions by determinism. The initial $S_0(9k_2-1)$ holds by StrideSeed. $\square$
