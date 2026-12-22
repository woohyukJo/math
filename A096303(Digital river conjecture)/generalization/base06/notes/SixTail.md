# Iterating the last signed descent in base six

The two offsets of [SixCarry](SixCarry.md) have an arbitrarily long prescribed initial string of nonzero digits, if the scale is sufficiently high for the chosen string. Removing those digits reduces the size of the pair without losing the choice of drift. All depth assertions below are for **fixed** depth.

Write $s=s_6$, $F(x)=x+s(x)$ and $A=\{1,4\}$ modulo 5. Use
$$
 U(K)=6^{\lfloor K/10\rfloor},\qquad W(K)=6^{\lfloor K/25\rfloor}.
$$

## 1. A signed comparison with a constant added

At decreasing positive clock $t$ take
$$
 y'=\begin{cases}
 F(y)+C-s(t-1),&y\ge0,\\
 y+K+C-s(-1-y)-s(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
Here $C\ge0$ is a fixed integer, $\epsilon=0,1$ and $K+1-\epsilon\equiv0\bmod5$. Direct reduction shows that
$\chi=2^t(y-t+C+2)\bmod5$ is constant.

**Descent lemma.** Let $k$ tend to infinity, $N=6^k$, $T=5N$, $K=T-1+\epsilon$. Start (1) at $t=U(K)$ with $|y|\le W(K)$ and $\chi\in A$. For $t\le U(5k-1)$, the coordinate $z=y-T$ follows (1) with data
$$
 (K',\epsilon',C')=(5k-1,0,C+5)
$$
and the same phase. At entry $|z|\le W(5k-1)$. At clock zero,
$$
 0\le z\le 5k+o(k). \tag{2}
$$

### Bounds before the comparison

In the first $6^{\lfloor K/20\rfloor}$ steps the states enter $[-K/2,K+C]$. Indeed the positive-branch cost is at least $K/4-5$, both costs are at most $K/2$, and digit sums at magnitudes up to $W(K)$ are at most $K/5+5$. Thus from above there is a loss at least $K/40$ per step, and from below a gain at least $K/4$, for large $k$. Neither entrance jumps over the interval. During these first steps it is invariant and the lower bound persists. All subsequent nonnegative portions of $z$ have coefficient $C+5$ on the reverse clock $t-1$, as long as $z<N$. Entries from $0\le y<T$ are at most $5k+C+5$ since $s(y)\le5k+4$ there. Negative inputs to (1) give $z'\le C$, and the initial reduction fits this ceiling. By the reverse estimate in [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2,
$$
 z\le R_{C+5}(5k+C+5)=5k+o(k)<N ,
$$
which validates the range by first crossing.

For $t$ bounded by any fixed multiple of $N$, every negative input immediately returns to the nonnegative side, by $y\ge-K/2$ and digit costs $O(k)$. Any such input has magnitude at most $5k+O_C(1)$ if the preceding clock is also in this range. We can always enlarge the fixed multiple by one.

### Two comparison words

Let $V$ be the least nonnegative integer with $s(V)=C+1$, and put $M=V-1$. If $C=5j+a$, $0\le a<5$, then $V=(a+2)6^j-1$ by filling the lowest digits first. Hence $s(M)=C$ and every $0\le w\le M$ has weight at most $C$. Use successively
$$
 t=(6M+11)N-i,\qquad t=(6M+6)N-i,\qquad 0\le i<T.
$$
In both words $s(t-1)=5k+C+5-s(i)$ as $s(M+1)=C+1$ and $s(M)=C$. Put $v=T-1-y=-1-z$. The three rules are
$$
\begin{array}{rl}
0\le v<T:& v'=F(v)+1-s(i),\\
y<0:& v'=T-K+F(-1-y)+s(t-1+\epsilon)-C,\\
z\ge0:& z'=F(z)-5k+s(i).
\end{array} \tag{3}
$$
In the interior $2^{-i}(v-i)\equiv-\chi\in A$. Fresh interior entries are $O_C(k)$ by (3). At either endpoint $y\ge-1$ by the final positive-branch cost and the return from below.

Here are details of the gap needed between these two words. By [SixForward](SixForward.md), Section 2, there is a polynomial threshold $J(k)$ after which fresh interior entries remain polynomially bounded in $k$. At the end of the first word a final uninterrupted interior segment must have $v_i<i$ on all its inputs. Otherwise [SixExit](SixExit.md) would force an exit through $T$ within the word. If this segment enters during the last $N/6$ steps, the late estimate applies. Otherwise translate both $v$ and $i$ by $T-N/6=29N/6$ on these steps. The initial excess is negative, and the nonnegative excess has the same coefficient, phase and strict lag, since the two prefixes agree and $4\mid N/6$. A crossing injects at most $5(k-1)$ by the nonzero units digit of 29. The lag lemma of SixForward, Section 3, gives $v_T\le T-N/6+N/18=T-N/9$. Thus any interior start of the second word has a gap at least $N/9$.

An interior start forces an upper exit by SixExit. The gap delays this exit past $J(k)$ since the increments are at most $5k+5$. An initial $y=-1$ gives $v'=T-K+1$ for $\epsilon=1$ and $v'=T-K+5k+5$ for $\epsilon=0$, both small checkpoints. If $z\ge0$ initially, (3) gives entry within two steps by the bound $5k+o(k)$. A surviving first excess is $o(k)$, so entry at $i=2$ has $v=5k-o(k)$ up to a bounded term. At $i=1$ the possibility $v=0$ is excluded by $-1\notin 2A$. Thus these starts also force a late upper exit. Any reset or subsequent entry is late. At $t=(6M+1)N$ the only possibilities are $y=-1$, $z\ge0$, or polynomially bounded $v\ge0$.

### The remaining prefixes

Write $t=(l+1)N-i$, $0\le i<N$, for $l=6M,\ldots,0$. While $0\le v<T$,
$$
 v'=F(v)+c_l-s(i),\qquad
 c_l=s(l)-C-4,\qquad 2^{-i}(v-i+c_l-1)\equiv-\chi .
$$
All $c_l\le1$ by the minimality of $V$. Equality requires $l=6w+5$ with $s(w)=C$. In that case group the five consecutive prefixes $6w+5,\ldots,6w+1$. Together they constitute another word of the second kind in (3). A polynomial interior start is a checkpoint with the required gap. An initial excess enters within two steps as above. The same late-entry argument therefore gives the same three possibilities at its end.

All ungrouped prefixes have $c_l\le0$. By SixForward each one takes a polynomial bound on $v$ to another such bound, including fresh entries of size $O_C(k)$. Immediately after a grouped word an exceptional $y=-1$ is reset in one step under prefix $6w$, with $s(w)=C$, to $v'=T-K+1$ or $T-K+5k$. The same assertion holds at $w=M$ after the two initial words. Since the number of prefixes depends only on $C$, these polynomial bounds are $o(N)$ and preclude any other exit through $T$. On the last prefix $l=0$, we have $|z|\le\operatorname{poly}_C(k)$ after its first step.

For the last $U(5k-1)$ clocks this gives $|z|<N$ and the claimed entry bound. In this range the state $y$ is positive. The identities $s(T+z)=5+s(z)$ for $z\ge0$ and $s(T+z)=5k+4-s(-1-z)$ for $z<0$ give the stated copy of (1). Its phase agrees since $T$ and 5 vanish modulo 5. To see the lower endpoint in (2), take a final polynomial number of clocks exceeding the bound on $v$ by a factor of $k$. For negative $z$ the gain per step is at least $5k-O_C(\log k)$, and a new negative entry has magnitude $O_C(\log k)$. Therefore old negative runs end, fresh ones return in one step and the last nonnegative input cannot become negative. This proves (2). $\square$

## 2. The iterated suffix

Fix $r\ge1$ and take $h=h_0$ from [SixSigned](SixSigned.md) at a sufficiently high index. Write $h_{j-1}=6^{h_j}$ for $1\le j\le r$ and set
$$
 B_r=5(h_0+\cdots+h_{r-1}).
$$
The offsets of SixCarry satisfy
$$
 u_a=B_r+x,\qquad v_a=B_r+y,\qquad
 0\le x,y\le 5h_r+o(h_r). \tag{4}
$$
Indeed the last interval in Section 2 of SixCarry, with $t=P-q$, gives (1) at $K=5h$, $\epsilon=1$, $C=8-a$, since $s(q-1)=5h-s(t)$ for $q\ge1$. The physical phase is $2^t(y-t+C+2)\in A$ in that notation. The estimates there give the first signed entry at $U(K)$. Applying the lemma $r$ times adds 5 to $C$ each time and subtracts the successive terms of $B_r$. Every application is at fixed coefficient and its parameter tends to infinity. This proves (4).

In particular $s(B_r)=5r$ and $B_r$ is a multiple of $h_{r-1}$. Below that suffix width the local map after the movable carry is exactly $T_{d+5r}$ on $x,y$. Consequently failure of coalescence at the original shift $e$ would imply, for all sufficiently large indices, that the two values in (4) have no meeting below $h_{r-1}$ for **any** shift
$$
 e+1+5r\le d'\le D-a+1+5r,\qquad d'\equiv-a\pmod5 .
$$
For example, after ordering $x<y$, any solution $2z+s(z)=y+F(x)$ with $z-F(x)$ in this range of sizes would suffice, since the congruence is automatic as in SixCarry.

This conclusion retains a growing lower bound on the allowed shifts when $r$ grows. The estimates are not uniform in $r$, and the reduction alone does not show that such a solution occurs.
