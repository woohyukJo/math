# Signed starting cases for the decimal units

> **Historical note.** These starting cases support [DecimalUnits](DecimalUnits.md). The current proof uses the six first passages in [DecimalPassage](../../base10/notes/DecimalPassage.md).

Write $s=s_{10}$, $F(x)=x+s(x)$ and $\mathcal U=\{1,2,4,5,7,8\}$ modulo 9. Use $U(K)=10^{\lfloor K/18\rfloor}$ and $W(K)=10^{\lfloor K/45\rfloor}$. For $K+1-\epsilon\equiv0\bmod9$, $\epsilon=0,1$, read
$$
 y'=\begin{cases}
 F(y)-1-s(t-1),&y\ge0,\\
 y+K-1-s(-1-y)-s(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
The phase $\chi=2^t(y-t+1)\bmod9$ is unchanged. Let $V_\epsilon(K)$ mean that **within each** $\chi\in\mathcal U$ all inputs at $t=U(K)$ with $|y|\le W(K)$ have a common output at zero.

**Seed theorem.** We have $V_0(9998)$ and $V_0(10^{1111}-2)$.

## 1. A reverse bound

Use the notation of [UnitExit](../../base10/notes/UnitExit.md), Section 1. The two additional comparisons from 224 at floor 100 on $j=99,\ldots,0$ are as follows.

| Coefficient | Successive ten-step ends | Peak among outputs |
|---:|---|---:|
|$-9$|112, 100, 101, 102, 103, 104, 105, 106, 107, 108|205|
|0|209, 212, 213, 214, 216, 221, 248, 324, 387, 480|480|

In a descending comparison of coefficient zero, a block of length 100 with prefix $q$ has coefficient $-s(q)$. For $s(q)\ge2$ an input of at most 148 returns at most at 148. For $s(q)=1$ the input is at most 148 and the output at most 224 by UnitExit. If $q>1$ in this latter case, $q$ is a power of ten and its successor in the descending order has weight at least 9, restoring the bound 148 from 224. For $q=1$ there is only the final block left. Thus
$$
 R_0(100)\le480 .
$$
For the larger floor, first bound $R_{-1}(10000)$. At the pivot 10000 the excess for coefficient $-1$ has coefficient zero, with entry at most 36 since $F(9999)=10035$. Thus $R_{-1}(10000)\le10480<10^5$. The raise of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2, with depth 8 gives $R_0(10000)\le10000+144\cdot10^8<10^{11}$. Here we use $13.5\cdot5-9\cdot8\le-1$ in that proof.

## 2. The two intervals at a single-digit pivot

Take $k=4,1111$ and put $P=10^k$, $K=P-2$, $\epsilon=0$. The initial reduction of [DecimalSeed](../../base10/notes/DecimalSeed.md) applies with the constant lowered from $+1$ to $-1$. The same losses and gains used there follow from $K\ge9998$. The persistent lower bound can be taken as $-K/2-1$, because the positive update is at least $-K/2-1$ and negative inputs have positive gain.

Put $z=y-P$ and $v=P-1-y$. After initial reduction we have $y<P$. While $0\le z<P$, $z'=F(z)-s(t-1)$ with entries from below of size at most $9k$ by $F(P-1)$. Thus $z\le480$ or $z<10^{11}$, respectively. Both bounds are below $P$. On the final $2P$ clocks, and two preceding steps, a negative input returns to the nonnegative side in one step by the lower bound and the digit costs at most $9k+2$. Every negative input in the two intervals has magnitude at most $9k+3$.

### The first interval

On $t=2P-i$, $0\le i<P$, when $0\le v<P$ the rule is
$$
 v'=F(v)+2-s(i),\qquad v-i+1\equiv2^i p\pmod9
$$
for a unit $p$, since at these clocks $v-i+1\equiv-(y-t+1)$. A reset from $y<0$ gives $v'=3+F(-1-y)+s(t-1)$ and entry from $z\ge0$ gives $v'\le9k+1$. Hence fresh interior entries are bounded by 216 and 40000, respectively.

At $t=P$ the state has $y\ge-2$ by the last cost. If in the interior, its final uninterrupted segment strictly lags, by [UnitExit](../../base10/notes/UnitExit.md) with target $P$. Indeed any input with $v_i\ge i$ would force exit and $v_i=i-1$ is excluded by the phase. Thus this segment cannot start at $i=0$, and its first value is a fresh entry. By [UnitForward](../../base10/notes/UnitForward.md) and [UnitGap](UnitGap.md) the interior endpoint is bounded respectively by 240 and $10^5$.

### The second interval

On $t=P-i$, $0\le i<P$, the interior update becomes $v'=F(v)+1-s(i)$ with $v-i\equiv2^i p'$ for a unit $p'$. An exceptional initial negative $y$ resets in one step with the same bounds on fresh entries. UnitForward gives peaks at most 1330 and $2\cdot10^7$, respectively, using floor $10^6$ in the second case. This prevents any new exit through $P$.

## 3. Synchronization at the first scale

At $k=4$ take $t=1000$ in the second interval. On the last 250 inputs before $i=9000$ the comparison for $v$ has coefficient one and costs $s(9000-1-u)=35-s(u)$, $0\le u<250$. This agrees with the terminal upper comparison of UnitForward, Section 3. It gives $v\le219$ if present. For $z\ge0$ the clock prefixes on all length-100 blocks used up to this point have weight at least one, so the bound before the last block in Section 1 gives $z\le224$. We have obtained
$$
 -220\le z\le224\quad\text{at }t=1000 .
$$

For the remaining clock the rule is
$$
 z'=\begin{cases}
 F(z)-s(t-1),& z\ge0,\\
 z+35-s(-1-z)-s(t-1),&z<0,
 \end{cases}
 \qquad z\equiv t-2+2^{-t}\chi\pmod9. \tag{2}
$$
Round both ends of the interval inward to the indicated residue at each step. On each sign, only the two endpoints are needed for the least and greatest outputs since $F$ is nondecreasing on each residue below 1000. Take the interval between these extreme outputs. The table gives the resulting bounds after each ten steps.

| $\chi$ | 990 | 980 | 970 | 960 | 950 |
|---:|---|---|---|---|---|
|1|$[-181,89]$|$[-176,13]$|$[-153,18]$|$[-85,5]$|$[-17,10]$|
|2|$[-189,99]$|$[-178,11]$|$[-140,4]$|$[-66,15]$|$[-10,8]$|
|4|$[-187,83]$|$[-182,7]$|$[-168,12]$|$[-127,17]$|$[-68,4]$|
|5|$[-186,93]$|$[-184,5]$|$[-173,16]$|$[-108,9]$|$[-43,20]$|
|7|$[-184,95]$|$[-188,1]$|$[-174,6]$|$[-115,11]$|$[-56,16]$|
|8|$[-192,96]$|$[-172,17]$|$[-152,10]$|$[-96,12]$|$[-49,14]$|

From $t=950$ take all the values between the indicated endpoints in steps of 9. Now propagate the sets themselves by (2). The last column is the first singleton, with its clock.

| $\chi$ | 945 | 940 | 935 if needed | Singleton $(t,z)$ |
|---:|---|---|---|---|
|1|$-12,6$|$6,15$| |$(936,-1)$|
|2|$5,14$|$10,19$| |$(938,-4)$|
|4|$-51,-42,-33,3,12$|$-9,9$| |$(939,-3)$|
|5|$-16,-7,2$|$-5,4$|$-11,-2$|$(930,6)$|
|7|$-27,-18,-9,0$|$3,21$|$2,11$|$(927,0)$|
|8|$-19,-10,-1$|$-11,7$|$-5,13$|$(891,-1)$|

The additional pairs for phase 7 at 930 and phase 8 at $930,925,\ldots,895$ are
$$
\begin{array}{c|l}
 7&(-10,17)\\
 8&(0,18),(9,18),(-7,2),(-13,5),(4,13),(-8,1),(6,15),(-12,-3).
\end{array}
$$
Agreement persists, proving $V_0(9998)$.

## 4. The second scale

At $k=1111$ use $t=P/10+u$, $10^{555}=U(9998)\ge u\ge1$. The coordinate $z$ now follows (1) with data $K'=9k-1=9998$, $\epsilon'=0$ by $s(t-1)=1+s(u-1)$ and the two digit formulas at $P$. Its new phase $2^u(z-u+1)$ equals $2^{-P/10}\chi$ modulo 9, since $P\equiv P/10$. This is again a unit and the change is the same for every input. At entry $|z|<10^{11}<W(9998)$. The first scale therefore proves $V_0(10^{1111}-2)$. $\square$
