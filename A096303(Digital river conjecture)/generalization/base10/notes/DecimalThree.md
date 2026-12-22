# One decimal river for the residues 3 and 6

Let $s=s_{10}$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ with $e$ a fixed nonnegative integer. Starts are nonnegative with $x+e>0$. Write $x\sim_e y$ when two forward orbits meet, allowing independent iteration counts.

**Theorem.** The permitted starts satisfying $x+e\equiv3$ or $6\bmod9$ form exactly one meeting class under $T_e$. In particular all positive decimal multiples of 3 outside the multiples of 9 meet under $F$.

Together with the [zero-cycle theorem](../../zero_cycle/notes/AlignedZero.md) this gives the exact classification on all starts with $3\mid x+e$. There are two classes there, separated by divisibility of $x+e$ by 9. The six residues prime to 9 are treated in [the formal unit proof](LeanDecimalUnits.md).

The [Lean proof](LeanDecimalComplete.md) combines both starting scales and the large-scale induction with a common comparison. It uses a [direct calculation](LeanDecimalFirstSeed.md) for the first seed.

## 1. Choice of the signed word

The physical reduction in [DecimalReduction](DecimalReduction.md), Sections 2–6, brings the two residues to phase 3 in its last interval, of coefficient $-1$. Keep the clock $t=A-q$ on this interval, where $A=10^h$ and $q$ is the assigned row. At the last $U(9h)$ clocks the physical rule is exactly
$$
 y'=\begin{cases}
 F(y)+1-s(t-1),&y\ge0,\\
 y+9h+1-s(-1-y)-s(t),&y<0 ,
 \end{cases}
 \qquad (-1)^t(y-t+3)\equiv3\pmod9. \tag{1}
$$
Indeed $s(q-1)=9h-s(t)$ and the physical phase is $(-1)^q(q+y+2)$. The estimates throughout that interval give input magnitudes polynomial in $h$, including at this final window. Thus, using the definitions in [DecimalSeed](DecimalSeed.md), it suffices to prove $D_1(9h)$ for arbitrarily large $h$.

The added 1 is useful. At the pivot $9P$ below, the two successive words of length $9P$ now have coefficient zero in the complementary coordinate. This permits the same exit and late-entry estimates on both words. In particular the proof makes no use of the proposed bound $B(k)$ in [DecimalDescent](../../legacy/base10/DecimalDescent.md).

Define
$$
 k_2=(10^{1111}-1)/9,\qquad k_{j+1}=10^{k_j}\quad(j\ge2).
$$
The two starting scales of DecimalSeed give $D_0(9k_2-1)$ because $9k_2-1=10^{1111}-2$. We show at every $k=k_j$, $j\ge2$, that with $P=10^k$,
$$
 D_0(9k-1)\quad\Longrightarrow\quad
 D_0(9P-1)\ \text{and}\ D_1(9P). \tag{2}
$$

## 2. Bounding the positive excess from the first scale

We need an explicit bound from the start of (2). Use the reverse comparisons $A_c(B)$ and their translation and pivot properties from [DecimalExit](DecimalExit.md), Section 1. We claim
$$
 A_{10}(9k+8)\le 9k+k/2 . \tag{3}
$$

First record the coefficient estimate. If $16\le B\le10^\ell$ and $A_{c-1}(B)+8\le10^\ell$, take
$$
 n=\left\lceil 3\ell/2+(c+1)/9\right\rceil .
$$
For the coefficients $3\le c\le19$ and $\ell\ge11$ used here,
$$
 A_c(B)\le10^\ell+(18n+c)10^n. \tag{4}
$$
This is the block argument of (6) in DecimalExit. Each nonfinal block of length $10^n$ has effective coefficient at most $c-1$. Before injection, the first $u\le10^\ell$ updates from a ceiling $10^\ell$ have total gain at most $(13.5\ell+c-9n)u\le-u$, using the digit average on a prefix from zero. At zero the injection term suffices. After an injection the preceding coefficient estimate applies, with a translation of at most 8. Thus every nonfinal block preserves the ceiling. The final block stays below $10^{2n}$ by the increment bound $18n+c$ and first crossing, proving (4).

At $B=10000$ we have $A_2(B)+8\le10^{11}$ by the pivot $10000$ and $A_3(36)<10^{10}$ from DecimalExit, since $G(9999)=10035$. Applying (4) with this fixed floor gives the following exponents, each including the allowance of 8.

| $c$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $n$ |17|31|52|84|133|207|318|485|735|
| New exponent |20|34|55|88|137|211|322|489|740|

At $k=k_2$ use the pivot $R=10^{1111}=9k+1$. Since $G(R-1)=R+9998$ and $s(R)=1$, the excess has bound $A_{11}(10000)$. This proves (3) as $1+10^{740}<k/2$.

At later scales write $k=10^a$, $a\ge k_2$, and take pivot $9k$. Its weight is 9 and $G(9k-1)=9k+9a+7$. The excess has bound $A_{19}(9a+10)$. Put $r=\lceil\log_{10}(9a+10)\rceil$. The estimate $A_2(10^r)+8\le10^{6r}$ from DecimalExit starts the induction. Each use of (4) increases the exponent by a factor of at most 4. Thus $A_{19}(9a+10)\le10^{6r\cdot4^{17}}<k/2$, using $r\le3+\log_{10}a$ and $a>10^{1110}$. This proves (3).

## 3. Two words at coefficient zero

Use the signed rule of DecimalSeed with $\epsilon=0,1$ and $K=T-1+\epsilon$, $T=9P$. Set
$$
 z=y-T,\qquad v=T-1-y .
$$
After the initial reduction of DecimalSeed, $y\ge-K/2$. On $0\le z<P$ with $j=t-1$ the rule is $z'=F(z)+10-s(j)$ and $z\equiv j-1-3(-1)^j-10$. An entry from the positive branch below $T$ has $z'\le9k+8-s(j)$ by the digit ceiling $9k+8$. A negative input gives $y'<T$. During the initial reduction the positive branch has strictly negative drift. Once the state has entered $[-K/2,K+1]$, one more such step takes it below $T$ and all subsequent steps in that initial part keep it there. There is room for this step by the strict time bound in DecimalSeed. Thus the first nonnegative $z$ can be taken to start at an injection. By (3),
$$
 z\le 9k+k/2<P ,
$$
with the range justified by first crossing. On the last $19P$ clocks a negative input returns to the interior in one step and its magnitude is at most $9k+18$. Indeed both clock costs are at most $9k+18$ also for two earlier steps, so a return follows from $y\ge-K/2$, and a negative value can only come from the preceding positive branch.

Use the two consecutive words
$$
 t=19P-i,\qquad t=10P-i,\qquad 0\le i<T.
$$
In each, $s(t-1)=9k+9-s(i)$. For $i=lP+r$ with $0\le l<9$, the prefixes of $t-1$ are $18-l$ and $9-l$, both of weight $9-l$. Hence the three rules are
$$
\begin{array}{rl}
 0\le v<T:&v'=F(v)-s(i),\qquad v-i-1\equiv6(-1)^i,\\
 y<0:&v'=T-K-1+F(-1-y)+s(t-1+\epsilon),\\
 z\ge0:&z'=F(z)+1-9k+s(i).
\end{array} \tag{5}
$$
All fresh interior entries are at most $40k$ by these bounds and $F(x)\le2x$. At the end of each word $y\ge0$, since the final positive-branch cost was 1.

For [DecimalForward](DecimalForward.md) put $r=\lceil\log_{10}(40k)\rceil$, $a=2r+3$, $L=2a+1$, $J=10^L$, $B=2\cdot10^a$. Late interior entries at $i\ge J$ have peak at most $B$. We use
$$
 (J+3)(9k+9)<P/20,\qquad B<P/20 .
$$
Both follow from $r\le3+\log_{10}k$ and $k\ge k_2$.

### First word

If the word ends in the interior, its final uninterrupted interior segment must have $v_i<i+1$ on all input clocks $i\equiv1\bmod10$. Otherwise [DecimalExit](DecimalExit.md) and the starting-clock extension of [DecimalDiagonal](DecimalDiagonal.md) would force an upper exit through $T$.

Let $Q=P/10$. If the segment started during the last $Q+1$ steps, the late bound applies. Otherwise advance the clock to $j=i+1$ and use $s(i+1)\le s(i)+1$. This is the comparison of [DecimalLag](DecimalLag.md) in phase 3. Subtract $T-Q=89Q$ from clock and state. The excess is absent at local clock 2 by the lag test and residue 5. Its subsequent entries are at most $9(k-1)$ by the digit bound at $89Q-1$, and both phase and lag conditions are unchanged. The lag estimate gives
$$
 v_{T-1}\le T-Q+Q/5 .
$$
The last step cannot increase this bound because $s(T-1)=9k+8$. Thus either $z\ge0$ at the end or the second word starts in the interior with gap at least $P/20$ to $T$.

### Second word

An interior start is a checkpoint since the residue requires $v_0\ge7$. From $z\ge0$ the bound (3) gives entry within two steps. If entry occurs at 1, its residue is 5. If the first excess survives, it is at most $k/2+9\lceil\log_{10}(10k)\rceil+1$, so entry at 2 has $v_2\ge3$. Thus all cases give a checkpoint covered by DecimalExit. The gap and the increment bound in (5) ensure that the resulting upper exit occurs after clock $J$.

After the exit every reset and re-entry is late. Consequently at $t=P$ we have $z\ge0$ or $0\le v\le B$.

## 4. The smaller copy

Read $t=P-i$ on $0\le i<P$. While $0\le v<T$ we have
$$
 v'=F(v)-9-s(i),\qquad v-i-10\equiv6(-1)^i .
$$
New entries have size at most $9k$ from the positive excess. With floor $10^{a+1}$, DecimalForward bounds the peak by $2\cdot10^{2a+5}$. This is smaller than $W(9k-1)-1$ and than $P-1$ by $a\le9+2\log_{10}k$ and $k\ge k_2$. These estimates and (3) give $|z|<P$ throughout this last interval.

Now take $t=9P/100+u$ with $U(9k-1)\ge u\ge1$, so $s(t-1)=9+s(u-1)$. Since $y=T+z>0$, the exact rule on the two signs is
$$
 z'=\begin{cases}
 F(z)+1-s(u-1),&z\ge0,\\
 z+9k-s(-1-z)-s(u-1),&z<0 .
 \end{cases}
$$
This uses $s(T+z)=9+s(z)$ on the first sign and $s(T+z)=9k+8-s(-1-z)$ on the second. The phase is $(-1)^u(z-u+3)\equiv3$ since $T,9P/100$ are even multiples of 9. The entry bounds give $|z|\le W(9k-1)$. Thus $D_0(9k-1)$ gives agreement before the end of the larger word, and further identical updates preserve it. This proves (2).

Finally use (1) at $h=k_j$ for $j\ge3$. The outer-prefix construction of DecimalReduction covers arbitrarily large initial ranges at each fixed shift $e$. Any two permitted starts of the specified cycle lie together in a sufficiently large range, so they meet. Other residues cannot join them since $T_e(x)+e\equiv2(x+e)\bmod9$ and doubling permutes the residues. $\square$
