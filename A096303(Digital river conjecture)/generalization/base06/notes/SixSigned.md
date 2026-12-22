# At most two nonzero classes in base six

Write $s=s_6$ and $F(x)=x+s(x)$. We use [the physical reduction](SixReduction.md) and prove its two individual synchronization statements. The resulting upper bound on the total number of classes is three. This proof does not yet show that the two nonzero representatives meet.

**Theorem.** For every fixed $e\ge0$, under $T_e(x)=F(x)+e$ the permitted starts $x+e>0$ with $x+e$ nonzero modulo 5 lie in at most two meeting classes. More precisely, one can select the two representatives at each of an unbounded sequence of scales as in Section 6. They need a time difference of $2\bmod 4$ for a meeting.

The [zero-cycle theorem](../../zero_cycle/notes/AlignedZero.md) gives one whole class for $5\mid x+e$. Thus the number of classes in this radix is either 2 or 3.

## 1. Signed statement and scales

Put
$$
 U(K)=6^{\lfloor K/10\rfloor},\qquad W(K)=6^{\lfloor K/25\rfloor}.
$$
At input clock $t$ write the output at $t-1$ as
$$
 y'=\begin{cases}
 F(y)-s(t-1),&y\ge0,\\
 y+K-s(-1-y)-s(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
Use $\epsilon=0,1$ and $K+1-\epsilon\equiv0\bmod5$. The phase
$$
 \chi=2^t(y-t+2)\bmod5
$$
is unchanged. Let $S_\epsilon(K)$ mean that, **separately for each** $\chi\in A=\{1,4\}$, the inputs at $t=U(K)$ with $|y|\le W(K)$ have a single output at zero.

Take
$$
 k_0=4,\quad k_1=(6^4-1)/5=259,\quad
 k_2=(6^{259}-1)/5,\quad k_{i+1}=6^{k_i}\ (i\ge2).
$$
We prove $S_0(5k_i-1)$ for $i\ge1$, and $S_1(5k_i)$ for $i\ge3$.

For our large parameters $K\ge1294$, use the initial reduction of [Note 03](../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex), Section 6. This part requires no phase hypothesis. In the first $6^{\lfloor K/20\rfloor}$ steps every state enters $[-K/2,K)$, which is invariant during these steps. Indeed the positive-branch costs are at least $K/4-5$ and both costs at most $K/2$. Until entry the digit sums of the state magnitudes are at most $K/5+5$, giving a drop of at least $K/40$ from above and a gain of at least $K/4$ from below. These steps suffice since $1+40W(K)/K<6^{\lfloor K/20\rfloor}$. The lower bound $-K/2$ persists thereafter. In the later portions used below, a negative input becomes nonnegative in one step, so the preceding local cost bounds the size of any negative state there.

## 2. A short starting calculation

At $K=19,\epsilon=0$ consider only $t=216$ with $-7\le y\le63$. With $\chi=1$ the initial values are $-5,0,5,\ldots,60$ in steps of 5. With $\chi=4$ they run from $-7$ to 63 in steps of 5. The image sets under (1) are as follows. The shorter column can stop as soon as it becomes a singleton.

| $t$ | $\chi=1$ | $\chi=4$ |
|---:|---|---|
|215|$-15,-5,0,5,10,15,20,30,35,40,45,50$|$-9,-4,1,6,16,21,26,31,36,46,51,56$|
|214|$-14,-4,1,6,11,21,31,36,41$|$-12,-7,-2,8,13,18,23,38,43,48$|
|213|$-11,-6,-1,4,14,24,34$|$-12,-2,3,8,18,28,33,38$|
|212|$-9,-4,6,16,31$|$-11,-6,-1,4,9,24,29$|
|211|$-4,1,11,26$|$-8,-3,2,7,17,27$|
|210|$-8,2,7,22$|$-6,-1,4,14,24$|
|209|$-10,-5,15$|$-6,4,14$|
|208|$-8,-3,7$|$-5,5$|
|207|$-3,2$|$-2$|

From there the two values for phase 1 have the consecutive images
$$
 (-7,3),\ (-4,1),\ (-7,3),\ (-7,-2),\ (-1,4),\ (-3,7),\
 (-1,4),\ (-1,9),\ (5,10),\ (-2,3),\ (-5,5),\ (0,0).
$$
These take the clock down to 195. The common outputs within each phase persist under any further deterministic updates.

## 3. First and second transitions

Take $k=4$ and then $k=259$. In each case put $N=6^k$, $K=N-2$ and $z=y-N$. The nonnegative excess, while below $N$, obeys
$$
 z'=F(z)+1-s(t-1)
$$
and a crossing from below injects at most $5k$ by $F(N-1)$. We first need an upper bound on $z$.

For $k=4$ we need this rule only while $t\ge216$. Divide the decreasing clock $t-1$ into length-36 blocks. For a prefix of weight at least 2, the cost gives coefficient at most $-1$, hence the incoming ceiling 63 returns to 63 by Section 1 of [SixExit.md](SixExit.md). For weight 1 the coefficient is zero and the bound is 179. Such a prefix is a power of six. A following block, as long as its prefix is at least 6, has weight at least 10 since the preceding power was at least 36. It restores the ceiling 63 from 179. Indeed the six-step ends of the floor-36 upper comparison from 179 at coefficient $-9$ are
$$
 144,\ 108,\ 72,\ 36,\ 36,\ 36.
$$
Thus $z\le179$ throughout the required segment and $z\le63$ at $t=432$, whose last block has prefix 12. A partial initial block obeys the same bounds by allowing injection at any time.

For $k=259$, $5k=1295$. The pivot 1296 of digit sum 1 gives
$$
 R_1(1295)\le1296+R_2(21)<6^{27}
$$
for the unrestricted reverse comparison of SixExit. The last estimate follows by raising from $R_1(36)<6^8$ to coefficient 2 with exponent 26. Both positive bounds are strictly below their respective $N$.

### The clock $t=2N-i$

During $0\le i<N$ use $v=N-1-y$. When $0\le v<N$ the update is
$$
 v'=F(v)+1-s(i),\qquad 2^{-i}(v-i)\equiv-\chi\in A .
$$
From a negative input the reset is $v'=2+F(-1-y)+s(t-1)$, and an entry from $z\ge0$ has $v'\le5k$. At $t=2N$ we have $y\ge-2$ by the preceding cost at $2N+1$. Inside this word $y\ge-5k-1$. The reset and the other fresh interior entries are therefore at most 110 at $k=4$ and at most $3\cdot1295=3885$ at $k=259$.

At $t=N$ the state either has $y=-1$, has $z\ge0$, or is in the interior. In the last case consider the final uninterrupted interior segment, including the possibility of a single endpoint. No input there can be a checkpoint by [SixExit.md](SixExit.md) with target $N$. In particular this segment did not start at $i=0$. Its first value is a small entry and it strictly lags. At $k=4$ the third small-entry comparison of [SixForward.md](SixForward.md) gives $v_N\le110$. At $k=259$ use [the fixed upper bound](SixGap.md) to obtain $v_N\le6^5$.

### The clock $t=N-i$

At $y=-1$ the first step gives $-1-z'=2+5k$. Otherwise, in $-N\le z<N$,
$$
 z'=\begin{cases}
 F(z)+1-s(t-1),&z\ge0,\\
 z+5k-s(-1-z)-s(t-1),&z<0 .
 \end{cases}
$$
Thus $v=-1-z\ge0$ has update $v'=F(v)-s(i)$ and phase $2^{-i}(v-i-1)\equiv-\chi$. Its later fresh entries are at most $5k$. At $k=259$ use Section 2 of SixForward at floor $6^5$ to obtain peak below $2\cdot6^8$. At $k=4$ the small-entry bound gives peak 264. Along with the positive bounds these estimates justify both coordinates up to the smaller copies.

In the first case $k=4$ we need a sharper lower bound on $z$ at $t=432$, or $i=864$. The final three length-36 blocks have prefixes $21,22,23$ of weights $6,7,8$. Their input at $i=756$ is at most 245 by the type 1 block comparison of SixForward. Fresh entries now have size at most 20. The same single-residue rule as there gives these six-step ends, concatenating each column of blocks.

| Phase $-\chi$ | Weight 6 | Weight 7 | Weight 8 |
|---|---|---|---|
|1|242, 225, 209, 212, 206, 189|188, 176, 170, 153, 132, 95|84, 52, 6, 9, 8, 6|
|4|224, 218, 211, 205, 188, 167|175, 169, 152, 131, 99, 48|16, 10, 8, 7, 5, 4|

Consequently $z\ge-7$ at $t=432$.

At $t=N/6+u$ use $s(t-1)=1+s(u-1)$ for $1\le u\le N/6$. The update on $z$ is exactly (1) with parameter $5k-1$ and $\epsilon=0$. Its phase is unchanged because $4\mid N/6$ and $N\equiv N/6\bmod5$. For $k=4$ enter at $u=216$, with $-7\le z\le63$. Section 2 gives agreement strictly before the end of the copy. For $k=259$ enter at $u=U(1294)=6^{129}$, where $|z|\le6^{51}=W(1294)$. The first transition now gives agreement. This proves $S_0(5k_1-1)$ and $S_0(5k_2-1)$.

## 4. Reverse estimates for higher scales

For $k=k_i$, $i\ge2$, we need
$$
 R_5(5k+10)\le 5k+k/2 . \tag{3}
$$
We give details because an asymptotic bound alone would leave the first use of the induction unjustified.

Start at $R_0(36)\le179<6^3$. With a previous exponent $\ell$ use
$$
 n=\left\lceil 3\ell/2+(c+1)/5\right\rceil .
$$
The coefficient increase proved in [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2, uses only $5n\ge15\ell/2+c+1$ in its initial decrease. Thus it permits this joint rounding. From floor 36 the bound $36+(10n+c)6^n$ gives
$$
\begin{array}{c|rrrrrrr}
 c&1&2&3&4&5&6&7\\\hline
 n&5&13&25&45&75&120&188\\
 \text{new exponent}&8&16&29&49&79&124&193
\end{array}
$$
At $k=k_2$ first use the pivot $6^{259}=5k+1$ and then $6^4=1296$. Their digit sums are 1. The first excess has bound $R_6(1300)$ since $F(6^{259}-1)+5-6^{259}=1299$. At the second pivot we can use $R_7(36)$ since $F(1295)+6-1296=25$. Hence
$$
 R_5(5k+10)\le5k+1+1296+6^{193}<5k+k/2 .
$$
At all subsequent scales write $k=6^a$ with $a\ge k_2$. Use the pivot $5k$ and the unrestricted estimate $R_{10}(X)\le6^{X/100}$ for $X\ge6^{216}$ from the [zero-cycle note](../../zero_cycle/notes/AlignedZero.md), Section 4.2. The excess is bounded by $R_{10}(5a+10)<k/2$. This proves (3).

## 5. Two consecutive words

Assume $S_0(5k-1)$, $k=k_i$ with $i\ge2$. Put $N=6^k$, $T=5N$, and use either $(K,\epsilon)=(T-1,0)$ or $(T,1)$. After initial reduction the nonnegative excess $z=y-T$ has coefficient 5 on the reverse clock $t-1$ and fresh entries at most $5k+10$. By (3), $z\le5k+k/2<N$. For $t\le11N$ the lower bound $y\ge-5(k+2)$ follows from the preceding cost and the return from negative inputs.

Use first $t=11N-i$, then $t=6N-i$, each for $0\le i<T$. In both words $s(t-1)=5k+5-s(i)$. In fact if $i=lN+r$, $0\le l<5$, $0\le r<N$, the leading prefixes of $t-1$ are $10-l$ and $5-l$ with the same digit sum $5-l$. Put $v=T-1-y$. The formulas are
$$
 \begin{array}{rl}
 0\le v<T:& v'=F(v)+1-s(i),\\
 y<0:& v'=T-K+F(-1-y)+s(t-1+\epsilon),\\
 z\ge0:& z'=F(z)-5k+s(i).
 \end{array}
$$
In the interior, $2^{-i}(v-i)\equiv-\chi\in A$ because $4\mid N$ and the two starting clocks are 1 modulo 5. All fresh interior entries are at most $15k$. At both endpoints $y\ge-1$ by the last positive-branch cost.

Let $r=\lceil\log_6(15k)\rceil$, $J=6^{6r+1}$ and $B=2\cdot6^{3r}$. Then $B<N/12$, $(J+5)(5k+6)<N/12$ and $2\cdot6^{3(3r+1)}+1<W(5k-1)$. These follow from $6^r<90k$ and $k\ge k_2$. Late interior entries at $i\ge J$ have peak below $B$.

At the end of the first word, any final uninterrupted interior segment must strictly lag since an interior checkpoint forces an upper exit through $T$. If the segment starts in the final $N/6$ clocks, it is late. If it is present throughout these clocks, subtract $T-N/6=29N/6$ from the clock and the value. The initial excess is negative, the prefix has digit sum 9, and the translated excess obeys the strict comparison with phase set $A$. A crossing has size at most $5(k-1)$ since the prefix 29 has nonzero units digit. The lag bound of SixForward at depth $k-1$ gives at the endpoint
$$
 v_T\le T-N/6+N/18=T-N/9 .
$$
Thus the second word starts either in the interior with this gap, at $y=-1$, or with $z\ge0$.

An interior start is a checkpoint and hence forces an upper exit, delayed by the gap to at least $J$. A start $y=-1$ gives a small interior checkpoint at $i=1$. From $z\ge0$ the upper bound $5k+k/2$ and $s(z)\le5\lceil\log_6(6k)\rceil$ give interior entry within two steps. At $i=2$ any such entry is large because the surviving excess at $i=1$ was at most $k/2+5\lceil\log_6(6k)\rceil$. At $i=1$ the phase allows a single subdiagonal possibility, $v=0$ only if $-1\equiv2p\bmod5$ with $p\in A$. This is impossible. Thus these are small checkpoints and their upper exits are also late.

After the upper exit the reset, if needed, is late. At $t=N$ we have either $y=-1$, $z\ge0$, or $0\le v<B$. Now read $t=N-i$. An initial $y=-1$ gives $v'=T-K+s(N-1+\epsilon)$. In all remaining steps up to the smaller copy use the range $-N\le z<N$. For $z<0$ we have
$$
 v'=F(v)-4-s(i),\qquad 2^{-i}(v-i-5)\equiv-\chi .
$$
New entries have size at most $5k+1$. With floor $6^{3r+1}$ the peak is below $2\cdot6^{3(3r+1)}$ by SixForward. With (3) this justifies the range by first crossing.

At $t=5N/6+u$ for $U(5k-1)\ge u\ge1$ we have $s(t-1)=5+s(u-1)$. The coordinate $z$ now follows (1) at parameter $5k-1$ with $\epsilon=0$, and the phase is unchanged by $4\mid5N/6$ and $5N/6\equiv T\bmod5$. Its magnitude at entry is at most $W(5k-1)$ by the size bounds. The induction hypothesis gives equality within each phase. Subsequent deterministic steps preserve this equality. This proves both higher conclusions and completes the signed induction.

## 6. Consequence for river classes

Apply SixReduction with $h=k_i$ for $i\ge3$. The actual paths end at at most two positions for all nonzero starts on its initial range by $S_1(5h)$. If there were three different nonzero classes, choose one representative of each and then a range containing all three. Two of these paths must meet, a contradiction.

To specify the residual pair let $N_0$ be the lifted prefix location of Section 5 of SixReduction. At $X=N_0+8P^2$ the artificial starts $X$ and $X+3$ have phases 1 and 4 because $X+e\equiv1\bmod5$. Their small coordinates 0 and 3 obey the same final-interval bounds and hence use the same signed word. At equal times they have distinct residues and exhaust its two outputs. Therefore all nonzero permitted starts meet if and only if $X$ and $X+3$ meet for arbitrarily large scales in this sequence. The congruence $2^{i-j}\equiv-1\bmod5$ forces a meeting time difference of $2\bmod4$. $\square$
