# Intervals of exponents with identical signed outputs in base six

Let $s=s_6$, $F(x)=x+s(x)$ and $A=\{1,4\}$, $B=\{2,3\}$ modulo 5. Use the signed map (1) of [SixTail](SixTail.md) with fixed integer $C\ge0$, and write
$$
 U(K)=6^{\lfloor K/10\rfloor},\qquad W(K)=6^{\lfloor K/25\rfloor}.
$$
The next result turns the sequence of [SixSigned](SixSigned.md) into intervals. Throughout each interval the endpoint is independent of the exponent. It also allows four different leading digits.

**Theorem.** Fix $0<\beta<1/2$. Let $k$ tend to infinity, $N=6^k$. Take
$$
 d\in\{2,3,4,5\},\qquad C+d\ge5,\qquad T=dN,\qquad
 \epsilon\in\{0,1\}.
$$
For any integer $\lambda$ with
$$
 -N^\beta\le\lambda\le4k,\qquad \lambda\equiv-d\pmod5,\qquad
 K=T-1+\epsilon+\lambda, \tag{1}
$$
start at clock $U(K)$ with $|y|\le W(K)$ and phase $\chi=2^{U(K)}(y-U(K)+C+2)\in A$ modulo 5.

1. At $t=U(5k-1)$, $z=y-T$ is within $W(5k-1)$ in absolute value. It follows the signed rule with data $(5k-1,0,C+d)$, with the same phase, down to clock zero. Its terminal value lies between $0$ and $5k+o(k)$.
2. If $S_0(5k-1)$ in SixSigned holds, then the output at clock zero is
$$
 T+b_\chi(k,C+d),\qquad 0\le b_\chi(k,C+d)\le5k+o(k). \tag{2}
$$
Here $b_\chi$ is independent of the input, $\lambda,\epsilon$ and the splitting of $C+d$ into its two summands. There are arbitrarily large $k$ satisfying the extra hypothesis by SixSigned.

All assertions are for sufficiently large $k$. The first conclusion needs no synchronization hypothesis.

## 1. A linear bound for the increasing clock

Consider the comparison and restarts of [SixForward](SixForward.md),
$$
 v'\le F(v)+c-s(i),\qquad v-i+c-1\equiv2^i p\pmod5.
$$
Call the ranges $p\in B,c\le1$ and $p\in A,c\le0$ the bounded cases. With floor $H$ tending to infinity, a peak of $13H$ suffices in either case. Moreover, with $l=\lceil\log_6 H\rceil$ there is a return to $H$ at every $6^n$, $n\ge 2l+10$. For $p\in B,c=2$ or $p\in A,c=1$ the same peak holds if entries begin only at $i\ge6^{2l+10}$.

To prove the peak, take the least power $R=6^r\ge2H$, so $R<12H$. Choose $a\ge2$ least with $6^a\ge5r+1$, and let $L$ be the exponent from Section 2 of SixForward for this $a$. Then $6^L$ is polynomial in $r$. Before the first crossing of $R$ each increment is at most $5r+1$, so the first $6^L$ clocks cannot give a crossing. On each later block $i=q6^L+t$, a nonnegative excess $v-R$ has upper coefficient $c+1-s(q)\le c$ by subadditivity. Its phase is unchanged, using $6^L\equiv1\bmod5$ and $4\mid6^L$. A crossing from below gives an entry at most $5r+1$. SixForward applies on each block and returns to $6^a$ at its end, so the excess is at most a polynomial in $r$. This proves the peak.

On the last $6^{l+2}$ clocks before $6^n$, the clock sum is at least $5(n-l-2)$ while $s(v)\le5(l+2)$ by the peak. The resulting negative drift takes every surviving run below the floor, allowing restarts. Finally, in the two additional cases split the late clocks into blocks of length $6^{2l+10}$. Removing the nonzero prefix gives a bounded case on each block with the same phase and a return at its end. In particular the late threshold is $O(H^2)$.

## 2. The two comparison words and their separation

Keep the variables $z=y-T$ and $v=T-1-y$ from SixTail. The initial reduction to $[-K/2,K+C]$ still applies since $K\sim T$. The reverse bound $z\le5k+o(k)$ holds at coefficient $C+d$ with floor $5k+C+5$. Indeed the initial upper bound and all negative-input resets give $z\le4k+C$, and $s(y)\le5k+d-1$ for $0\le y<T$. The bound on negative $y$ when $t$ is at most a fixed multiple of $N$ remains $5k+O_C(1)$ by the same argument as in SixTail. A reset from $y<0$ has
$$
 v'=1-\epsilon-\lambda+F(-1-y)+s(t-1+\epsilon)-C.
$$
Choose $\beta<\gamma<1/2$ and floor $H=\lceil N^\gamma\rceil$. All fresh interior entries in these words and subsequent prefixes are below $H$. By Section 1 the late threshold $J=6^{2\lceil\log_6H\rceil+10}$ satisfies $kJ=o(N)$, and the late peak is $13H$.

Write $E=C+d-5\ge0$. Take $M+1$ least with digit sum $E+1$. As in SixTail, $s(M)=E$ and $s(w)\le E$ for $0\le w\le M$. Take the two words
$$
 t=(6M+11)N-i,\qquad t=(6M+6)N-i,\qquad 0\le i<dN .
$$
Each satisfies $s(t-1)=5k+C+d-s(i)$. For $i=lN+r$ with $0\le l<d$, the high prefixes of $t-1$ are $6(M+1)+4-l$ and $6M+5-l$, of equal weight $C+d-l$. For $0\le v<T$ the complement identity is $s(y)=5k+d-1-s(v)$. Thus the interior rule is
$$
 v'=F(v)+1-s(i),\qquad 2^{-i}(v-i)\equiv-\chi\in A .
$$
For $z\ge0$ one has $z'=F(z)-5k+s(i)$. At the end of either word $y\ge-1$ by the final positive-branch cost and the return from below.

### The first word

An interior segment still present at the end has strict lag $v_i<i$ on every input. Otherwise [SixExit](SixExit.md) would force an exit through $T$. At $i=N$ such a segment, if present, has $v_N\le 8N/9$. Indeed if it entered during the preceding $N/6$ steps the late bound applies. Otherwise subtract $5N/6$ from position and clock over these steps. The translated excess begins negative and has entries at most $5(k-1)$, independently of the larger floor for resets. Its phase, coefficient and strict lag are unchanged. Section 3 of SixForward gives $v_N\le5N/6+N/18$.

For $i=lN+r$ with $1\le l<d$, the excess over $N$ has coefficient $2-l$ and the same phase on clock $r$. The gap just obtained delays the first crossing on $l=1$ past $J$ since the increments are at most $5k+d$. The same holds for an interior segment that begins after $N$, since its first value is at most $H$. Injections into the excess are at most $5k+1$. Section 1 gives the late bound on $l=1$, then the bounded cases on $l\ge2$. Consequently the first word ends with $y=-1$, with $z\ge0$, or with $v\le N+O_C(H)$ in the interior.

### The gap and the second word

On one prefix $t=(l+1)N-i$, $0\le i<N$, the general interior coefficient is
$$
 c_l=s(l)-C-d+1,\qquad
 2^{-i}(v-i+c_l-1)\equiv-\chi .
$$
Between the two words there are $5-d$ such prefixes, from $6M+10-d$ down to $6M+6$. Their weights are at most $C$, so $c_l\le1-d$. The excess over $N$ now has coefficient at most $2-d\le0$. Section 1 therefore propagates the bound $v\le N+O_C(H)$ across the gap. An initial $y=-1$ simply resets in one step and all fresh interior entries have size at most $H$. Since $d\ge2$, the bound is separated from $T$ by at least $N/2$ for large $k$.

Thus an interior input of the second word forces a late upper exit by SixExit. For $z\ge0$, the bound $5k+o(k)$ gives a checkpoint within two steps. More explicitly a surviving first excess is $o(k)$, so entry at $i=2$ has $v=5k+o(k)$. Entry at $i=1$ cannot have $v=0$ by the phase. These upper exits are late as well.

An initial $y=-1$ at the second word is possible only for $d=5$, with an empty gap. Then $\lambda$ is a multiple of 5. The first output has $v'=5k+6-\lambda$ at $\epsilon=0$, or $v'=1-\lambda$ at $\epsilon=1$. In the first case it is a small checkpoint relative to $N$. In the second it is either a checkpoint or gives $z'=\lambda-2\le4k$. In the latter case the next step gives $v\ge k-O(\log k)$ and is a checkpoint. Again all the resulting exits are late. At the end there is $y=-1$, $z\ge0$, or an interior value $v\le13H$.

### Remaining prefixes

All remaining prefixes have weight at most $C+d=E+5$. Equality requires $l=6w+5$ with $s(w)=E$. In this case group the $d$ prefixes $6w+5,\ldots,6w+6-d$. This is another word of the second kind above. Between successive groups there is at least one prefix, as $d\le5$. Every ungrouped prefix has $c_l\le0$ and takes an interior bound $O_C(H)$ to another such bound by Section 1, including a possible initial reset. Consequently a grouped word begins with $z\ge0$ or an interior value $O_C(H)$, and its conclusion is the same as for the second word. The number of blocks is fixed for fixed $C,d$. On the last block $t=N-i$ we have $|z|=O_C(H)$ after its first step.

## 3. Removing the added constant at an earlier clock

Put $K'=5k-1$, $U'=U(K')$, and choose a fixed $m$ with $s(m)=C+d$. Throughout the last block after its first step $|z|<N$, so $y>0$. For $z<0$ use $s(T+z)=5k+d-1-s(-1-z)$ and for $z\ge0$ use $s(T+z)=d+s(z)$. Thus $z$ has the exact signed rule with data $(K',0,C+d)$ and the old phase since $T\equiv d\bmod5$. In particular this rule contains no $\lambda$ or $\epsilon$.

We check the entry at $t=(m+1)U'$. In the preceding $U'$ steps the clock sum is at most $5k/2+O_C(1)$. While $z<0$ its gain is at least
$$
 (5/2-5\gamma)k-O_C(1)
$$
since $s(-1-z)\le5\gamma k+O_C(1)$. This disposes of any negative run already present at the beginning, as $H=o(U')$. Each new negative entry has size $O_C(k)$. The positive bound was $5k+o(k)$. Hence at entry $|z|\le W(K')$. The same estimate holds at $U'$ by taking $m=0$ in this size argument. In the final $U'$ steps the gain estimate for negative $z$ still applies. During the final $k^2$ steps fresh negative entries have size $O_C(\log k)$ and end immediately, while a nonnegative last input gives a nonnegative output. This proves the first conclusion.

On $t=mU'+u$, $1\le u\le U'$, we have $s(t-1)=C+d+s(u-1)$. This gives exactly the uncharged signed rule with data $(K',0,0)$ on the clock $u$. Its phase equals the old one since $4\mid U'$, $U'\equiv1\bmod5$ and $m\equiv C+d\bmod5$. By $S_0(K')$ all such paths agree within each phase at $t=mU'$. The subsequent rule on $z$ is common to all choices with the same $C+d$, using the same $m$ for them. This proves (2). $\square$

## 4. Choosing a string of leading digits

For $d=5,C=0$ the theorem proves both $S_0(5h-1)$ and $S_1(5h)$ whenever $-N^\beta\le5(h-N)\le4k$ and $S_0(5k-1)$ holds at sufficiently large $k$. We next explain why smaller $d$ are useful even though the theorem then needs a positive constant.

**Corollary.** Fix $r\ge1$, $d_1,\ldots,d_r\in\{2,3,4,5\}$, $0<\beta<1/2$ and $a\in\{1,\ldots,5\}$. Choose $h_r$ arbitrarily large with $S_0(5h_r-1)$, and in decreasing order of $j$ choose integers $h_{j-1}$ with
$$
 -6^{\beta h_j}\le5h_{j-1}-d_j6^{h_j}\le4h_j.
$$
Such choices exist by rounding down. At $h=h_0$ the movable carry theorem of [SixCarry](SixCarry.md) holds with
$$
 B=\sum_{j=1}^r d_j6^{h_j},\qquad
 u_a=B+b_1(h_r,8-a+\textstyle\sum_jd_j),\qquad
 v_a=B+b_4(h_r,8-a+\textstyle\sum_jd_j). \tag{3}
$$
The two final offsets after subtracting $B$ are independent of the intermediate exponents and of the order of the chosen digits.

**Proof.** Apply [SixReduction](SixReduction.md) at $h_0$. Up to its last signed interval, this reduction works for all sufficiently large exponents. There is no need for synchronization at coefficient zero here. At $t=U(5h_0)$ the input magnitudes are polynomial in $h_0$ and the phases belong to $A$. The remainder of this interval ends at a nonnegative coordinate at most $5h_0+o(h_0)$, with unchanged phase. In fact the positive bound holds on the whole interval by SixReduction, and the negative coordinates are polynomially bounded there. The terminal argument in Section 2 of SixCarry applies, using $c=0$. The same statements apply to the two artificial starts.

Continue through the remaining intervals of SixCarry, Section 2. Every path is still in $A$ at their boundaries. The last coefficient is $a-8$, hence on its descending clock the constant is $C=8-a\ge3$ and the data are $(5h_0,1,C)$. All entries at $U(5h_0)$ have the required bound by the estimates in SixCarry. The theorem applies with $d=d_1$ since $C+d_1\ge5$. Apply its first conclusion successively, adding each digit to $C$ and subtracting the corresponding term of $B$. At the last step apply its second conclusion. This proves agreement separately in each phase for all paths, and gives (3) for the two artificial ones. All subsequent uses of the movable carry are unchanged. $\square$

In particular put $S=\sum_jd_j$. If there are three classes for a fixed external shift $e$, the same two numbers
$$
 b_1(h_r,8-a+S),\qquad b_4(h_r,8-a+S)
$$
must resist every local shift $d'$ with
$$
 e+1+S\le d'\le D-a+1+S,\qquad d'\equiv S-a\pmod5
$$
up to the suffix width $6^{h_r}$, where $D=6^{h_0}-5h_0-2$. This follows because $s(B)=S$ and $6^{h_r}\mid B$. The sizes of both numbers are at most $5h_r+o(h_r)$. Here $r$ and $S$ are fixed while $h_r$ increases. The result supplies different placements of the pair, leaving the need to identify its two phases.
