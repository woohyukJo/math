# Two sufficient ranges at clock 2Q in the fifth octal block

Use [EightFourth](EightFourth.md) for the physical cycle $(1,2,4)$. Put
$$
 H=7h,\quad P=8^h,\quad Q=P/8,\quad R=Q/8,\quad L=R/8,\quad K_R=7(h-2).
$$
In the block with prefix $M-3$ and local drift $P-H-5$ start at any nonnegative offset at most $P+H+o(H)$ on this label. As in [EightCycle](EightCycle.md), write the local position as $(i+1)P-1-w$ and use the first arrival at each input index before a possible repetition there.

**Proposition.** The orbit reaches the common point of the terminal construction if
$$
 w_{2Q}\le 4L+o(P)\qquad\text{or}\qquad w_{2Q}\ge 6L-5K_R . \tag{1}
$$
In particular it suffices to exclude the intervening band, or to handle its paths by a further argument. The conditions are on a comparison at an intermediate clock. They are not a density estimate for the original integers.

The proof uses the [fifth-block tests](verify_eight_fifth.py) and the earlier octal comparisons. It applies for all sufficiently large levels in the chosen placement.

## 1. The final six clock intervals

Write $s=s_8$, $F(x)=x+s(x)$. At $i=2Q+t$ with $0\le t<6Q$ the positive rule before a repetition is
$$
 x'=F(x)+3-s(t),\qquad x=w_i,\qquad x-t+2\bmod7\in\{3,5,6\}. \tag{2}
$$
The coefficient is 3 since $s(2Q+t)=2+s(t)$. Call a tentative hit of $P$ a repetition as before. Every reset and every new nonnegative entry has height $O(H)$. A negative portion satisfies $-1-w\le H+o(H)$ by the reverse bound in EightCycle, valid also on the earlier part with coefficient 5.

We first extend the conclusion of EightFourth to offsets $[0,H+o(H)]$ in its own block. From such an offset $Z$ the initial comparison height is $P-1-Z$. Its first tentative output is $P+H+3-F(Z)$. Either there is an immediate repetition or the height is $P-o(H)$ from below, giving a repetition on the next input by the complement formula. The reset now begins at clock 0 or 1, of size $O(H)$. Sections 1 and 2 of EightFourth force the next repetition at an index strictly above $R$ and at most $Q+1$, just as for the first repetition there. The rest of Section 4 of that note applies verbatim.

Consequently a repetition anywhere in (2) suffices. Indeed after the last such reset every nonnegative portion has height at most $6Q+o(P)$ through clock $P$ by the unit upper speed of EightFourth, Section 3, applied to an entry of size $o(P)$ at an arbitrary local clock. If the first arrival at the new physical boundary is already at $P-1$, its offset is small as just covered. Otherwise the bound $w_P\le6Q+R+o(P)$ suffices since the arrival offset is $P-1-w_P$ and its upper bound is $P+H+o(H)$. The same reasoning applies to any fresh nonnegative portion starting inside (2). Thus when proving a sufficient condition we can stop at a hit or a negative state.

## 2. The smaller input range

Suppose $x_0\le4L+o(P)$. The first attainment of $R=8L$ is later than $L/4+\delta L$ for some fixed $\delta>0$. Use the weight calculation in EightFourth, Section 2, with $r=13/14$, $S=\sum_{i=0}^7r^i$ and adjusted factor $\gamma$ there. The same local paths at coefficient 3 have all prices multiplied by $1/r$ at fixed effective coefficient. The skipped-cell bound also holds with the old larger allowance, so the normalized factor is at least $\gamma/r$. In fact if the old skipped-cell factor is $\zeta$, the new one is $r\zeta$, and the factor in the denominator is unchanged. The exact calculation gives $\gamma>0.88$. With normalization making the first $L/8$ clocks cost 1, traversal from $4L$ to $8L$ costs at least
$$
 (\gamma/r)(r^4+r^5+r^6+r^7)-o(1)>1+r .
$$
This exceeds the budget through $2L/8$ with a fixed margin. Continuity of digit mass proves the delay, including the small initial allowance.

Through clock $L$ the excess over $R$ thus remains polynomial in $h$. On the blocks of length $L/8$ with leading digits $2,\ldots,7$ its coefficient is at most 2, with the first possible entry delayed by a positive fraction of $L$ in the block of coefficient 2. Use the small-floor estimates of [EightExit](EightExit.md), Section 2, as in [EightGate](EightGate.md). Until a crossing is made the excess is absent. On $L\le t<R$ this excess has coefficient at most 3 after subtracting $L$ from the clock. For a precise use of the exact unit speed estimate, use equality until the excess first reaches $7R$, since $s(R+z)=1+s(z)$ for $z<7R$. Entries are polynomially bounded, so the peak is at most $7L+o(P)$ and that threshold is not reached.

On $R\le t<8R$ consider the same excess on clock $t-R$. Its nonnegative rule is again (2) until reaching $7R$. Section 3 of EightFourth applied at scale $Q=8R$ gives the bound $(177/512+o(1))Q$ on this excess through local clock $R+8^{-6}Q$. This follows from the last passage bound at $177/512$ proved there, including on fresh portions. Thus the original position has not reached $Q$ by $2R+8^{-6}Q$. On the rest of $[2R,Q)$ any excess over $Q$ is polynomially bounded, by the same delayed coefficient-two argument now on blocks of length $R$. Hence $x_Q\le Q+o(P)$. Finally on $Q\le t\le6Q$ subtract $Q$ from position and clock on nonnegative excesses. The exact coefficient is 3 up to $P$, so the unit upper speed gives $x_{6Q}\le6Q+o(P)$, as needed.

## 3. Bounds used in the lower comparison

Use the reverse peaks of EightExit. For $K=7m$, $m\ge4$, we use
$$
 V=R_{-4}(K-4)<8^m,\qquad R_{-2}(K)\le5K .
$$
For the first inequality we require in addition that from any deficit $0\le r\le V$ the upper rule $r'=F(r)-K-3+s(j)$ at $j=0,1$ gives a negative value within two steps. For the second we only need $m\ge5$, and use that $F(r)-K-1+s(j)$ from $r\le5K$ returns below zero within nine steps. Up through $m=73$ the verifier checks all four statements by the length-4096 reverse words and unrestricted maxima, as in [EightEarly](EightEarly.md), Section 1.

For $K\ge518$ let $b=8^p\le K<8b$. Then $R_0(7(p+1))\le0.32b$ by EightExit. Also $R_1(7(p+1))\le b$. For $p\le72$ this follows from the verifier at floors 64 and 512, with ceilings 484 for $p\le8$ and 1178 thereafter. For $p\ge73$ set $k=\lceil\log_8(7(p+1))\rceil$. The argument in EightExit gives $R_0(7(p+1))<8^{4k+3}$. The one-coefficient raise of [FiniteExit](../../all_bases/notes/common/FiniteExit.md), Section 1, with $\ell=4k+3$, $n=6k+6$, gives the desired bound since $12k+12<p$ in this range.

For coefficient $-4$ round $K$ up to a pivot in the following list, beginning with the first one at least $K$:
$$
 b,\quad 9b/8,\quad 10b/8,\quad 11b/8,\quad 2b,\quad 3b,\quad 4b,\quad5b,\quad8b .
$$
The excess floor is at most $7(p+1)$ and its coefficient at most zero except at $5b$, where it is at most 1. Thus $V\le1.82K$ by the two preceding peak bounds. The digit sums are at most $7(p+1)+1$ and $2(K+3-7(p+1)-1)-1>1.82K$, giving the two-step test. For coefficient $-2$ use just $b,2b,8b$, with excess coefficient at most zero. This gives the second bound. The same digit ceiling applies up to $5K$ with an extra 7 allowed, and nine steps suffice by $9(K+1-7(p+2)-1)-29>5K$.

## 4. An accelerating comparison

For $T=8^n$, $D=T/8$, $E=D/8$, $n\ge5$, consider (2) from clock 0. We claim
$$
 x_0\ge6D-5\cdot7n\quad\Longrightarrow\quad
 \text{attainment of }2T\text{ by }3D . \tag{3}
$$
There is no negative output before attainment. At $n=5$ the verifier starts at the lower bound and at each step minimizes $F$ over the required residue above it. The three lower trajectories reach $2T$ at clock 10753.

For induction first reach $6D$ within nine clocks. Below it the deficit $6D-1-x$ follows the second recovery rule of Section 3 with $K=7n$. Above it the coefficient is 9 in the excess. Section 1 of EightGate gives the remaining $2D$ by clock $2E$. The speed proof there works for targets $8C$ with $C$ a single nonzero digit times a power at least $8^3$. The same highest differing digit argument fits because the next aligned interval before the target does not extend past $C$.

At clock $2E$ transfer to the excess over $T$. We spell out the transfer conventions for this and later uses. At a pair $I,J$ reached at or above $J$ by clock $I$, a fall below $J$ gives a deficit $r=J-1-x$ with entry at most $s(I-1)-4-s(J)$, provided $s(i)=s(I-1)-s(I-1-i)$ since the hit. The falling input lies within $O(n)$ of $J$ and its digit sum is at least $s(J)$. The continuing rules before and after $I$ are
$$
 r'=F(r)-(3+s(J-1)-s(I-1))-s(I-1-i),\qquad
 r'=F(r)-(3+s(J-1)-s(I))+s(j)
$$
at $i<I$ and $i=I+j$, respectively. These hold while the deficit stays below the lowest nonzero place of $J$. In the table let $K=7(n-1)$. The columns give the reverse subtraction, post-boundary subtraction and effective coefficient once above $J$.

| $I,J$ | Before | After | Coefficient |
|---|---:|---:|---:|
|$2E,T$|16|$K+8$|2|
|$D,T+6E$|2| | |
|$2D,T+2D$|4|$K+3$|4|

In the first and third rows the entry is at most $K-4$, so Section 3 recovers by local clock 2. In the second the entry is at most $K$, leaving deficit at most $5K$. These ceilings fit within the respective digit blocks. Each interval since the hit lies within the low clock suffix used in the complementary subtraction. The full position and clock prefixes cancel on the following excess except for the tabulated change of coefficient. Phase membership is invariant under this translation.

The first row now gives coefficient 2 with target $6E$ in the remaining time to $D$. This is a multiple of 4096 for the induction step. Apply EightExit, Section 1. The only possible short local negative output from clock 2 is repaired by the post-boundary rule, whose subtraction is at least the one there. Thus $T+6E$ is attained by $D$. The second row gives $x_D\ge T+6E-5K$ with the strict estimate on the deficit. More precisely the test for $R_{-2}(K)$ is needed with $1+R_{-2}(K)\le5K$ here. The strict bound is verified below $K=518$ and follows from the pivot estimate above it.

Subtract $T$ and $D$ from position and clock. The new coefficient is 3 and the induction hypothesis reaches $T+2D$ by clock $D+3E$. Transfer by the third row. The coefficient-four estimate of EightFourth attains the remaining $6D$ by local clock $6D/8+2<D$. This proves (3). If a target is already attained at the relevant comparison start, use that input as the hit.

## 5. The larger range in (1)

From $x_0\ge6L-5K_R$ use (3) with $T=R$ to reach $2R$ by $3L$. At $I=3L,J=2R$ the reverse subtraction is 9, the post-boundary subtraction is $K_R+1$, and the entry ceiling is $K_R-11$. Using Section 3 at $K_R-7$ gives recovery by local clock 2. Coefficient 2 in the excess gives attainment of $2R+5L$ by $R$ with the same short repair as above. The reverse subtraction there is 2, so $x_R\ge2R$ by the $5K_R$ bound for sufficiently large $h$.

At $R$ the excess over $2R$ has coefficient 4. Thus $Q$ is attained by $2R$. At $2R,Q$ use the first transfer row with $T=Q$ to reach $Q+6R$ by $Q$. The second row gives $x_Q\ge Q+6R-5\cdot7(h-1)$. Apply (3) at scale $Q$ to the excess above $Q$ on the clock starting at $Q$. This gives attainment of $3Q$ by $Q+3R$. Transfer at $2Q,3Q$ by the third row, now with $T=P$. The last coefficient-four comparison covers $5Q$ by local clock $5Q/8+2<Q$. Thus there is a repetition before the end of the six intervals, which suffices by Section 1. $\square$
