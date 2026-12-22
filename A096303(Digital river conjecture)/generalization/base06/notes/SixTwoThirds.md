# Crossing from two thirds of a block in base six

Use $s=s_6$ and $F(x)=x+s(x)$. We will need the following lower bound in the branch of [SixLaunch](SixLaunch.md) starting with comparison value 7.

**Lemma.** Let $T=6^k$, $k\ge3$. Consider
$$
 x'=F(x)+2-s(i),\qquad x-i+1\equiv2^i\pmod5 . \tag{1}
$$
From any input $x\ge 2T/3$ at a clock $0\le i\le12$, the path reaches at least $2T$ by clock $T$ without an intervening negative input.

**Proof.** We use induction on $k$. At $T=216$, the position stays at least 144 through clock 12 unless it has already attained the target. On $[144,216)$ its digit sum is at least 4, and the costs through clock 11 are at most 6. From 216 or higher the same lower bound 144 follows on a single step. Starting at 144 at clock 12, the scalar lower comparison of Section 1 of [SixHalf](SixHalf.md), now at coefficient 2, has successive six-step bounds
$$
 186,\ 219,\ 218,\ 211,\ 235,\ 258,\ 277,\ 295,\ 299,\ 312,\ 341,\ 374,\ 408 .
$$
The next four lower bounds, capped at 432, are $413,422,429,432$. These give the base case.

Put $R=T/6$, $U=R/6$, $G=5(k-2)$ for the induction step. We can stop on reaching $12R$. The following table implements the transitions of [SixLevels](SixLevels.md) with coefficient 2 in the original coordinates. If $X$ has been attained by clock $I$, on a later portion below it put $r=X-1-x$. The third column is the upper coefficient $s(I-1)-s(X-1)-2$ through the step before $I$, with decreasing cost $s(I-1-i)$. The fourth column bounds entry by $s(I-1)-3-s(X)$. At $I+j$ the displacement satisfies $r'\le F(r)-B+s(j)$ while nonnegative and $0\le j<U$, where $B=s(X-1)+2-s(I)$.

| Clock $I$ | Level $X$ | Coefficient | Entry ceiling | $B$ |
|---|---|---:|---:|---:|
|$R/3$|$6R$|$-11$|$G-3$|$G+10$|
|$R$|$40U$|$-1$|$G-3$|$G+5$|
|$2R$|$8R$|$-3$|$G$|$G+7$|
|$3R$|$57U$|$-1$|$G-3$|$G+5$|
|$4R$|$69U$|$-2$|$G-4$|$G+6$|

The entries follow by the same complement argument: $I$ is a single digit times a power, and $U$ divides $X$. As in SixLevels, $X-2$ by $I+2$ suffices in the first row. In that row the displacement bounds and the first checkpoint test are identical to those of its first row. The target distance here is $4U$, with $s(2U+j)=2+s(j)$ for $0\le j<4U$. The second and fourth rows use exactly its clock-$R$ bounds and give re-entry by local clock 12. The last row gives $x_{4R}\ge 11R$ by the $3U$ bound of its clock-$2R$ case. These estimates preserve nonnegativity, including if a level was reached earlier than the stated deadline.

For the third row use (4) of SixLevels with $H=G+5$. Since $B=H+2$ and $H\ge15$, the estimates in its Section 2 give re-entry by local clock 10. Above $8R$ the local coefficient is 3 and the phase is 1. Unless the next target is already attained, an input at local clock 12 is available. To check this last detail, the scalar lower bounds at 12 from arbitrary eligible nonnegative entries at $j=0,1,\ldots,10$ are
$$
 71,\ 41,\ 41,\ 36,\ 36,\ *,\ 26,\ 11,\ 6,\ 6,\ 1 .
$$
At $j=5$ the least eligible entry is zero, leading to $-2$. In the original coordinates the next local value is $B-2-s(1)-s(6)=G+3$, so it qualifies at 7. All positive entries at 5 are at least 5 and give a nonnegative input at 6.

We now apply these transitions in order. Prefix subtraction preserves the phase since the clock prefixes used for resetting are multiples of four and the digit-sum changes are included in the coefficient.

1. Initially subtract $4R$ from the state, giving coefficient 6 until reaching $6R$ or clock $R$. Use the auxiliary fact of SixHalf at $C=R/3$ to reach $6R-2$ by $R/3+2$. For the smallest case $C=72$ the clock-74 estimate 468 in that proof directly suffices. At $I=R/3$, the first row above now gives a coefficient-one checkpoint and [SixExit](SixExit.md) brings the path to $6R+4U=40U$ by $R$.
2. At $R+j$, $0\le j\le12$, subtract $6R$ from the position and $R$ from the clock. The coefficient is 2 and the state is at least $4U=2R/3$. The induction hypothesis at $R$ gives $8R$ by $2R$.
3. At $2R$ use the third row, subtracting $8R$ and clock prefix $2R$. Assertion A of SixHalf at scale $R$ gives the level $8R+3R/2=57U$ by $3R$.
4. The fourth row gives an input at $3R+j$, $0\le j\le12$, of size at least $R/2$ above $9R$. Here $2+s(9)-s(3)=3$. Assertion B of SixHalf at scale $R$ gives $9R+5R/2=69U$ by $4R$.
5. At $4R$ we have at least $11R$. Subtract $11R$ and clock prefix $4R$. The local coefficient is $2+s(11)-s(4)=4$. Up to the next level $12R$ the suffix is shorter than $R$. The speed-six estimate of [SixFast](SixFast.md) with $C=R/6=U$ gives $12R$ by $4R+R/6+2<T$.

In each translated portion the state and clock have room up to the specified local target and deadline without a carry into the digits removed. This completes the induction. $\square$
