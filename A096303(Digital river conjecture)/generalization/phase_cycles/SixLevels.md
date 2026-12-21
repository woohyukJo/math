# Retaining levels between the base-six comparisons

Here $s=s_6$, $F(x)=x+s(x)$. We give the transition estimates used by [SixHalf](SixHalf.md). The main comparison is
$$
 x'=F(x)+3-s(i),\qquad x-i+2\equiv2^i\pmod5. \tag{1}
$$
Let $k\ge4$, $U=6^{k-2}$, $R=6U$, $T=6R$, $G=5(k-2)$. At a clock $I$ we will use a position $X$ that has already been attained, possibly much earlier. The table gives what may be assumed at the indicated time or a little later. An attainment means an input or output at least at that level.

| $I$ | Level $X$ | Conclusion |
|---|---|---|
| $R/2$ | $6R$ | The comparison above $X$ gets a coefficient-one checkpoint in time to reach $X+R/2$ by $R$. Here attainment of $X-2$ by $I+2$ suffices. |
| $R$ | $3R/2$ or $13R/2$ | Some position at clock $I+j$, $0\le j\le12$, is at least $X$. |
| $2R$ | $7R/2$ or $17R/2$ | At $I$ the position is at least $X-R/2$. |
| $3R$ | $6R$ or $12R$ | The comparison above $X$ gets a checkpoint in time to reach $X+3R$ by $6R$, at coefficient one or two respectively. |

In all but the first row the hypothesis is attainment of $X$ by $I$. The conclusions include nonnegativity throughout the transitions, and we may stop whenever the desired next target is already attained.

## 1. Displacement at the clock boundary

Put $r=X-1-x$. Before $I$, on a portion below $X$,
$$
 r'\le F(r)+s(I-1)-s(X-1)-3-s(I-1-i). \tag{2}
$$
Indeed $s(X-1-r)\ge s(X-1)-s(r)$ by subadditivity, and $s(i)=s(I-1)-s(I-1-i)$ because $I$ is a single digit times a power. Every fresh entry from above has
$$
 r'\le s(I-1)-4-s(X).
$$
For $x=X+z$ this follows from $s(X+z)=s(X)+s(z)$ for $0\le z<U$. For larger $z$ use $z\ge U>s(X)$ in the update for $r'$. In the first row a starting value with $0\le r\le1$ is also allowed.

Here is the arithmetic in (2), with the two choices of the final row separated. The last column gives $B=s(X-1)+3-s(I)$, so that at $i=I+j$ a remaining $r\ge0$ satisfies
$$
 r'\le F(r)-B+s(j) \tag{3}
$$
for $0\le j<U$.

| $I$ | $X$ | Coefficient in (2) | Entry ceiling | $B$ |
|---|---|---:|---:|---:|
|$R/2$|$6R$|$-11$|$G-3$|$G+10$|
|$R$|$3R/2,13R/2$|$-1$|$G-3$|$G+5$|
|$2R$|$7R/2,17R/2$|$-2$|$G-4$|$G+6$|
|$3R$|$6R$|$-6$|$G+2$|$G+10$|
|$3R$|$12R$|$-7$|$G+1$|$G+11$|

For example in the second row $X$ is $9U$ or $39U$. Both have digit sum 4, the digit sum of $X-1$ is $G+3$ and that of $I-1$ is $G+5$.

We use the unrestricted reverse peak $R_c(H)$ of [SixExit](SixExit.md). For $H\ge10$ a multiple of 5 we have
$$
 R_{-1}(H-3)\le
 \begin{cases}
 63,&10\le H\le35,\\
 215,&40\le H\le70,\\
 395,&75\le H<216,\\
 8Q_0,&216\le H,\quad Q_0=6^p\le H<6^{p+1}.
 \end{cases} \tag{4}
$$
Use its Section 1 for the first line. For the other three lines take the respective pivots $36,216,6Q_0$ and bound the excess by $R_0(36)$ in the first two cases and $R_0(5(p+1))$ in the last. In the line with pivot 36 the initial excess is at most 31. In all three cases the entry from below is at most five times the exponent of the pivot.

Apply (4) with $H=G$ in the first three rows, $H=G+5$ in the last two. The bounds are smaller than the relevant $X-1$, so a first crossing argument ensures nonnegativity. In the third row the bound is also smaller than $R/2=3U$. For $G=10$ this uses $63<108$, and for $G\ge15$ the inequality follows at once from the displayed ranges. This proves the assertion at $2R$.

## 2. The first twelve local clocks

We record explicit times for (3) to leave the nonnegative displacements. Start with the ceiling in (4) and iterate
$$
 v'=\max_{0\le u\le v} F(u)-B+s(j)
$$
until negative. For $H=10$ only the clock $R$ needs this small case, with $B=15$. The first row has $B=20$. At $B=15$ the ceilings are
$$
 56,48,41,35,34,33,27,21,15,9,3,-3 .
$$
For $40\le H\le70$ use $B\ge41$ and start at 215. At 41 the ceilings are $189,158,127,97,68,40,5,-29$. For $75\le H<216$ start at 395 with $B\ge76$: the individual decrease is at least $76-16-6=54$ during the first ten steps. For $H\ge216$ take $S=5(p+2)$ as digit ceiling on the last range in (4). Then $10(H+1-S)-25>8Q_0$, using $\sum_{j=0}^9 s(j)=25$ and $H\ge Q_0$. This gives entry at $0\le j\le12$ at clock $R$, as required.

In all rows requiring a checkpoint, and also at clock $R$ for $H\ge15$, one has $B\ge20$. At $H\le35$ use 63 as the initial ceiling. The ceilings at 20 are $51,38,27,17,8,-4$. Thus entry is by 6. At $H\ge40$ entry is by 10. In the first row, if $X-2$ is first attained at $I+1$ or $I+2$, a displacement still nonnegative is at most one, and the next step gives an excess above $X$ of at least 3 by (3).

## 3. Recovering a checkpoint

On entering the upper side of $X$ in the first, fourth and fifth rows put $v=x-X$. Up to the stated next target the rule is
$$
 v'=F(v)+c-s(j),\qquad v-j+c-1\equiv2^j\bmod5,
$$
with $c=1,1,2$ respectively. The position and clock prefixes add without carry. A checkpoint is $v\ge j$ at coefficient one and $v\ge j-1$ at coefficient two. From a checkpoint apply [SixExit](SixExit.md) or [SixShiftExit](SixShiftExit.md) to the target difference $R/2$ or $3R$.

Here are the small lagging inputs, including all entries through index 10. A listed path stops at a checkpoint or at a negative output. The input itself is included and suffixes of rows are allowed.

| $c$ | First $j$ | Values |
|---:|---:|---|
|1|2|$1,1,0,-3$|
|1|5|$2,0,0,-1$|
|1|6|$5,10$|
|1|7|$5,9$|
|1|8|$4,6,4,4,3,5,8,8,7,4,2,2,1,-2$|
|1|9|$1,-1$|
|1|10|$9,9,8,10,13,13,12,9,7,7,6,3,1,-4$|
|2|2|$0,0,-1$|
|2|5|$1,-1$|
|2|6|$4,9$|
|2|7|$4,8$|
|2|8|$3,5,8,8,7,9,12,12,11,13,11,16,20$|
|2|9|$0,-2$|
|2|10|$3,3,2,4,7,7,6,3,1,1,0,-3$|

For a local value $-d$ at $j$ the next local value is exactly $B-d-s(d-1)-s(j)$ with the $B$ of (3), since $d\le4<U$. At $c=1$ with $B\ge20$ the rows starting through 6 recover immediately. All later rows needed at $c=1$ have $B\ge45$, so the same substitution gives a checkpoint. At $c=2$, entries through 6 have $B\ge21$, and any later entry needs only $B\ge46$ by Section 2. The same substitution again gives an immediate checkpoint. All indices fit below $U$ and the original state stays positive. The two exit results now finish the proof. $\square$
