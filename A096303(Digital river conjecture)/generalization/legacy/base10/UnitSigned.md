# One signed output per unit phase in decimal

> **Historical note.** This induction synchronizes each unit phase separately. [DecimalTerminal](../../base10/notes/DecimalTerminal.md) joins all six phases at a common carry.

Use $V_\epsilon(K)$ and the signed rule (1) of [UnitSeed](UnitSeed.md), with the constant $-1$. The invariant phase is $\chi=2^t(y-t+1)\bmod9$. Put
$$
 k_2=(10^{1111}-1)/9,\qquad k_{j+1}=10^{k_j}\quad(j\ge2).
$$

**Theorem.** We have $V_0(9k_j-1)$ for $j\ge2$ and $V_1(9k_j)$ for $j\ge3$.

## 1. Explicit reverse bound

Take $k=k_j$ with $j\ge2$. We claim
$$
 R_8(9k+20)\le9k+k/2 . \tag{1}
$$
Here $R$ is the unrestricted reverse comparison of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2. From floor 10020 use the pivot 10000 to obtain $R_{-1}(10020)\le10000+R_0(100)\le10480$ by UnitSeed. For a previous exponent $\ell$, raise to coefficient $c$ with
$$
 n=\lceil3\ell/2+(c+1)/9\rceil .
$$
This joint rounding is sufficient in Note 02 by $13.5\ell+c-9n\le-1$. From initial exponent 5, the estimates $10020+(18n+c)10^n$ give the following.

| $c$ |0|1|2|3|4|5|6|7|8|9|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $n$ |8|17|31|52|84|133|207|318|484|734|
| Exponent |11|20|34|55|88|137|211|322|488|739|

At $k=k_2$ take the pivot $9k+1=10^{1111}$, of weight one. The excess has coefficient 9 and all entries are at most 10020 since $G(10^{1111}-1)=10^{1111}+9998$. Hence (1) follows. At later scales put $k=10^a$ and use pivot $9k$, of weight 9. The excess has coefficient 17 and entries at most $9a+16$. Put $r=\lceil\log_{10}(9a+16)\rceil$. By [UnitExit](../../base10/notes/UnitExit.md), $R_{-1}(10^r)\le10^{4r}$. Each of 18 raises multiplies the exponent by at most 4. Thus the peak of the excess is at most $10^{4r\cdot4^{18}}<k/2$, by $a\ge k_2$ and $r\le3+\log_{10}a$. This proves (1).

## 2. The two comparison words

Assume $V_0(9k-1)$ and put $P=10^k$, $T=9P$, $K=T-1+\epsilon$, $\epsilon=0,1$. After the initial reduction of UnitSeed the state can be taken below $T$ by one further step within the initial decrease. Put $z=y-T$, $v=T-1-y$. A nonnegative excess below $P$ has coefficient 8 and all entries are at most $9k+20$ since $s(y)\le9k+8$ below $T$ and a negative input returns below $T$. Thus $z\le9k+k/2$ by (1). The persistent lower bound and the costs on the last $19P+2$ clocks imply that negative inputs on the last $19P$ clocks have magnitude at most $9k+20$ and return to the interior in one step.

Take $t=t_0-i$ with $t_0=19P$ and then $10P$, $0\le i<T$. As in [DecimalThree](../../base10/notes/DecimalThree.md), $s(t-1)=9k+9-s(i)$. We obtain
$$
\begin{array}{rl}
0\le v<T:&v'=F(v)+2-s(i),\qquad v-i+1\equiv-2^{i-t_0}\chi\pmod9,\\
y<0:&v'=T-K+1+F(-1-y)+s(t-1+\epsilon),\\
z\ge0:&z'=F(z)-1-9k+s(i).
\end{array} \tag{2}
$$
In the first line use $t_0\equiv1\bmod9$. All fresh interior entries are bounded by $40k$, and $y\ge-2$ at both ends by the final cost 1.

Set $r=\lceil\log_{10}(40k)\rceil$, $a=\max(6,r+1)$, $J=10^{2a+1}$ and $B=2\cdot10^a$. By [UnitForward](../../base10/notes/UnitForward.md) the late interior entries at $i\ge J$ have peak below $B$. We have $B<P/20$ and $(J+3)(9k+10)<P/20$ by $a\le4+\log_{10}k$ and $k\ge k_2$.

At the first endpoint any final uninterrupted interior segment must strictly lag by [UnitExit](../../base10/notes/UnitExit.md) with target $T$. If it starts during the last $Q=P/10$ clocks, it is late. Otherwise subtract $T-Q=89Q$ from both clock and state on those clocks. The excess starts absent, has entries at most $9(k-1)$ by the digit bound at $89Q-1$, and obeys the same strict comparison in a unit phase. Thus UnitForward bounds the endpoint by $T-Q+Q/4$. In either case an interior input to the second word has gap at least $P/20$.

At the second word an interior input forces upper exit by UnitExit. At $y=-1,-2$ the first step of (2) gives a small checkpoint at $i=1$. At $z\ge0$ the upper bound gives entry within two steps. At $i=1$ the value 0 is excluded by the unit phase, and a first excess surviving to $i=1$ is at most $k/2+9\lceil\log_{10}(10k)\rceil$. The entry at $i=2$ is therefore a checkpoint as well. In all cases exit is late by the gap and the increment bound $9k+10$. All subsequent resets and interior entries are late. Thus at $t=P$ either $y=-1,-2$, or $z\ge0$, or $0\le v<B$.

## 3. Final copy

Use $t=P-i$ for $0\le i<P$. A negative initial $y$ gives a reset at most $40k$. The interior has rule $v'=F(v)-7-s(i)$ in a unit phase, with entries from $z\ge0$ at most $9k+1$. By UnitForward at floor $10^{a+1}$ the peak is below $2\cdot10^{a+2}$. In particular the bounds justify $|z|<P$ after the initial step, and put $|z|$ below $W(9k-1)$.

At $t=9P/100+u$, $U(9k-1)\ge u\ge1$, we have $s(t-1)=9+s(u-1)$. Since $y=T+z>0$, the coordinate $z$ follows the signed rule of UnitSeed at $K'=9k-1,\epsilon'=0$. The new phase is $2^{-9P/100}\chi$ and is in $\mathcal U$. The induction hypothesis gives agreement within each phase, which persists to the end of the larger word. This proves both higher assertions. Finally $V_0(9k_2-1)$ was proved in UnitSeed. $\square$
