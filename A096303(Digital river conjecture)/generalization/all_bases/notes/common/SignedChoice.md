# Signed descent without a lag test

Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and a physical doubling cycle $\mathcal R$ modulo $m$. Use unit stride. Suppose that for the comparison phases $-\mathcal R$ an integer $a$ has both of these properties.

* The exact exit conclusion of [FiniteExit](FiniteExit.md) holds at $a$, with constants $S,I,R$ in that note. This includes the checkpoint conclusion at positive multiples of $S$.
* The upper bounded test of [FiniteBounds](FiniteBounds.md) holds for $c=a$, so coefficients through $a-1$ are bounded. In particular from floor $H$ at coefficient $a$ any portion beginning at clock at least $C_b(1+H)^2$ has peak $O_b(1+H)$.

The conclusions can be used directly if supplied by other arguments. By [GrowthEquivalence](../comparison/GrowthEquivalence.md) the only possible $a$ for these assumptions is the computable upper threshold. Our extra hypothesis there is the **exact** exit conclusion. Throughout, the phase requirement is imposed at every input, and the constants in estimates may depend on these fixed data.

## 1. Statement

Use [FiniteSigned](FiniteSigned.md) with $C=1-a$. Its remaining time $t$ decreases by one. The update at parameter $K$ and $\epsilon=0,1$ is
$$
 y'=\begin{cases}
 F(y)+C-s(t-1),&y\ge0,\\
 y+K+C-s(-1-y)-s(t-1+\epsilon),&y<0 .
 \end{cases} \tag{1}
$$
Use $K\equiv\epsilon-1\bmod D$. Let $\mathcal O_\epsilon(K,\chi)$ denote the set of outputs at time zero from $|y|\le b^{\lfloor K/(5D)\rfloor}$ at time $b^{\lfloor K/(2D)\rfloor}$ with $\chi=2^t(y-t+C+2)\bmod m$ in $\mathcal R$. Put $r_\epsilon(K)=\sum_{\chi\in\mathcal R}|\mathcal O_\epsilon(K,\chi)|$.

**Theorem.** Put
$$
 P=b^k,\qquad T=DP,\qquad
 \tfrac12 P^{1/4}\le\lambda\le P^{1/4},\qquad K=T-\lambda .
$$
For every sufficiently large $k$, apart from at most $O_b((1+k)^p)$ integers $\lambda$ for a fixed $p$, the following holds simultaneously for every $\epsilon$ of the indicated congruence and every $\chi$:
$$
 |\mathcal O_\epsilon(K,\chi)|
 \le |\mathcal O_0(Dk-1,2^{-D b^{k-1}}\chi)| . \tag{2}
$$
In particular $r_\epsilon(K)\le r_0(Dk-1)$. We use a **positive** $\lambda$ and subtract it, reversing the perturbation sign of FiniteSigned. The difference from that descent is that the gap before the second word is obtained by choosing the perturbation. There is no lag hypothesis.

## 2. The two words and the exceptional parameters

Use the estimates and coordinate identities of [FiniteSigned, Section 2](FiniteSigned.md), which precede the use of lag. Write $v=T-1-y$ and $z=y-T$. We have $z\le Dk+o(k)$ on the upper side. In the last $2bP$ steps every negative input has magnitude $O(k)$ and returns to the nonnegative side on the next step. Indeed the early reduction there gives $y\ge-K/2-O(1)$, and at $t\le 3bP$ the negative-branch gain is $K-O(k)$ until it returns. Subsequent negative entries are $O(k)$ by the digit costs.

Take the words $t=t_0-i$, $0\le i<T$, starting respectively at $t_0=(2b-1)P,bP$. On both words the same formulas hold,
$$
 \begin{array}{ll}
 v'=F(v)+a-s(i), & 0\le v<T,\\
 v'=\lambda-C+F(-1-y)+s(t-1+\epsilon),& y<0,\\
 z'=F(z)+C-Dk+s(i),&z\ge0 .
 \end{array} \tag{3}
$$
The comparison in the first line has the prescribed negative label. A negative $y$ therefore gives a fresh interior value $\lambda+O(k)$ on the next input if present. A return from $z\ge0$ enters at $O(k)$. Take $J=\lceil C_0 P^{1/2}\rceil$ with $C_0$ so large that from any fresh entry at or after local clock $J$ the interior height stays $O(P^{1/4})$ by the late bound. We have $kJ=o(P)$.

Consider the first word. Just before its beginning the nonnegative rule at $t=(2b-1)P+u$, $1\le u<P$, has the form
$$
 y'=F(y)+C-s(2b-1)-s(u-1).
$$
Take $W=b^{\lfloor3k/4\rfloor}$. All negative inputs on the final $b^fW$ of these steps return to height at least $W$ for large $k$, since $f$ from [SmallTerminal](../rivers/SmallTerminal.md) is fixed. The theorem there shows that the possible **nonnegative** starting values of the first word below $W/2$ are in a list $\mathcal L$ of size polynomial in $k$, common to all the allowed $\lambda,\epsilon$.

For each value in this list, use the positive branch of (1) alone until its first negative output in the first word, if any. Record the local clock $j$ of the next input, meaning the clock at which the negative output has been returned to $y\ge0$ by one further step. It suffices to record $j\le J$. This clock depends only on the list member, since the steps up to the first negative value are independent of $K,\epsilon$. Discard every $\lambda$ such that
$$
 |j-\lambda|\le k^5 \tag{4}
$$
for any recorded $j$. This discards only polynomially many integers. If an initial nonnegative value leads to such an early return, it is indeed in the list, since each nonnegative update loses at most $O(k)$ and $kJ=o(W)$. An initially negative value gives $j=1$, far to the left of (4).

## 3. A gap derived from a single late entrance

We use a consequence of the bounded test. Suppose an interior portion in (3) starts at
$$
 \tfrac13 P^{1/4}\le j\le J,\qquad v_j\le j-k^5/2.
$$
Then until it ends or the word ends, its height is at most $P+O(k)$. In particular it cannot exit through $T$.

Let $S_0=b^{\lceil4\log_b k\rceil}$ and $G=\lfloor S_0/2\rfloor$. In the interval $[d S_0,(d+1)S_0)$ containing $j$, the starting value is below $d S_0-G$ for large $k$. Every gain until entry into the excess over $d S_0$ is $O(k)$ since the height is below $T$. Thus the entry on the local clock is delayed by $\gg k^3$ and has size $O(k)$. The coefficient of the excess is at most $a$, since the two prefix sums cancel and digit sum is subadditive. The late bound confines it to $O(k)$ over the remainder of that interval. This restores the same gap $G$ at its end. Iterate to clock $P$.

On $[P,T)$ use just one pivot $P$. Since $s(P+u)=1+s(u)$ for $0\le u<(D-1)P$, the same delayed estimate applies to the excess over $P$ through the end, giving the claim. No previous lag condition was imposed at any intermediate time.

## 4. The gap before the second word

First recall the early alternatives, also used in [FiniteSigned, Section 4](FiniteSigned.md). An interior input at zero must exit through $T$ by time $T$ or leave below zero in $v$ by the stated fixed time. Such a short loss gives bounded $z\ge0$ and re-entry at $Dk+O(1)$ one step later, at an index at most $I$, so the large-entry exit test now applies. An initial $z\ge0$ gives either entry by clock one or a surviving excess $o(k)$ after one update of (3), followed by entry at $Dk+o(k)$ by clock two. In the former case a possible short lower loss is handled as before. In particular at least one negative $y$ occurs in the word or at its final output. An initial negative $y$ itself counts for this assertion.

If the negative $y$ occurs just at the end, its size is bounded by the last clock cost. Otherwise let $j$ be the first return time above. For $j\ge J$ the remainder consists only of small interior portions or the upper strip $z\ge0$. For $j<J$ we have $v_j=\lambda+O(k)$. There are two cases after (4).

* If $j<\lambda-k^5$, the path reaches a positive multiple of $S$ with $v_i\ge i$ before leaving the interior. This takes at most $S$ steps of size $O(k)$ and the initial height is far from either end. The checkpoint forces an exit through $T$. It is late since reaching $T$ from $O(P^{1/4})$ takes $\gg P/k$ steps. All subsequent fresh entries are late as well.
* If $j>\lambda+k^5$, Section 3 applies. Should the portion end through $v<0$, every later entry from $z\ge0$ has size $O(k)$ and starts at clock at least $\lambda$, so each is confined to $O(k)$ by the late bound. There is no further negative $y$ in this case.

At the end of the first word we therefore have a bounded negative $y$, or $z\ge0$, or an interior height at most $P+O(P^{1/4})$. In particular every interior input at the second word has gap at least $P/2$ from $T$.

## 5. Finishing and iterating

The early alternatives of Section 4 apply in the second word as well. If $y$ starts negative the fresh $v=\lambda+O(k)$ at clock one satisfies the large-entry test directly. Every exit through $T$ is now late thanks to the gap or the small re-entry. Thus at remaining time $P$ we have a bounded negative $y$, $z\ge0$, or $0\le v=O(P^{1/4})$.

Apply [FiniteSigned, Section 5](FiniteSigned.md) with any fixed $1/4<\beta<\gamma<1/2$. In the last $P$ updates the interior coefficient is $a-D$, so the bounded test suffices. The short copy at remaining time $D b^{k-1}+u$ has parameter $Dk-1$ and $\epsilon=0$. The output count and phase shift there give (2). This step uses no lag estimate.

In particular choose any sufficiently large $k_0$ and successively choose
$$
 k_{n+1}=b^{k_n}-z_n,\qquad
 \lambda_n=D z_n+1\in[\tfrac12 b^{k_n/4},b^{k_n/4}]
$$
outside the exceptional set for $k_n$. This is possible at every step since the interval grows exponentially and the excluded set is polynomial. Then $r_0(Dk_n-1)\le r_0(Dk_0-1)$. At each such $k=k_n$, all but polynomially many of the heights $h=b^k-z$ with $Dz\in[\tfrac12 b^{k/4},b^{k/4}]$ satisfy
$$
 r_1(Dh)\le r_0(Dk_0-1).
$$
These large sets of heights will be used for ordinary rivers. $\square$
