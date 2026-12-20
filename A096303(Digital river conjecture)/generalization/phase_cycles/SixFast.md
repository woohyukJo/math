# A speed-six lower estimate in base six

Let $s=s_6$, $F(x)=x+s(x)$. The ordinary increasing comparison has another useful speed besides the one in [SixExit](SixExit.md).

**Theorem.** Consider the recurrence
$$
 w_{i+1}=F(w_i)+4-s(i),\qquad w_i-i+3\equiv 2^i p\pmod5,\qquad p\ne0.
$$
Start at clock 0, 1 or 2 with a nonnegative value. For every positive multiple $Q$ of 36 the state reaches at least $6Q$ by clock $Q+2$, with no earlier negative state. If it has stayed below $6Q$ through clock $Q$, then
$$
 w_Q\ge6Q-24 .
$$
In particular for $P=6^h$, $h\ge9$, it reaches $P$ by $P/6+1$.

## 1. A block ending just below a carry

Work with a target $6C$ where $C$ is a positive multiple of 36. Put $n=\nu_6(C)$, $H=5n$, and $r=6C-1-w$. In the block just below the target, $0\le r<6^{n+1}$, one has $s(w)=s(C)+H+4-s(r)$. Thus at $i=C-u$ with $1\le u\le6^n$ the update is
$$
 r'=F(r)-9-s(u-1), \tag{1}
$$
and at $i=C+j$ with $j=0,1$ it is
$$
 r'=F(r)-H-8+s(j). \tag{2}
$$

Suppose at clock $C-34$ we are at or above $6(C-36)$ and below $6C$. While we remain below $6C$, start (1) at $r\le215$ and use the prescribed input residue
$$
 r\equiv l+3-2^{-1-l}p\pmod5,\qquad l=u-1.
$$
On $l=33,\ldots,0$ this gives the following upper bounds after $4,10,16,22,28,34$ updates. At each step take the greatest $F$ on the given residue up to the current ceiling, then subtract $9+s(l)$. Only the last three arguments on that residue can matter since $s(r)\le15$ up to 215.

| $p$ | Consecutive bounds | Peak among outputs |
|---:|---|---:|
|1|198, 165, 131, 93, 59, 21|207|
|2|199, 164, 127, 92, 55, 20|209|
|3|200, 163, 128, 91, 56, 19|211|
|4|201, 167, 129, 95, 57, 23|213|

This proves $r_C\le23$ on such a portion and justifies the adjacent block used in (1). For any $r_C\le23$ still nonnegative, use (2) with $H\ge10$. Since $G(23)=31$ and $G(13)=17$ for $G(x)=\max_{0\le j\le x}F(j)$, the next two upper bounds are 13 and 0 while still below the target. At $C+2$ equality $r=0$ is impossible: it would give $w-i+3=5C$. Thus the target is attained by $C+2$.

## 2. A fall after a higher digit changes

A difficulty is a trajectory which crosses the target early, then falls back below it. The fall can come from a much higher digit. We allow the target to move forward in this event.

Suppose the current target is $6C$, the current input has $w\ge6C$, and $w'<6C$. We only need clocks $C-6^n\le i\le C+1$. For $i<C$ the highest differing digit of $6i,w$ is at position at least $n+1$. For $i=C,C+1$ a fall requires $w\ge6C+216$ because $s(6C+x)=s(C)+s(x)$ for $0\le x<216$ and $s(i)\le s(C)+1$. In this case the highest differing position is at least 3.

Denote that position by $a+1$ and let $D$ be the next multiple of $6^a$ after $i$. Then $a\ge2$, $\nu_6(D)=a$, and
$$
 i<D,\qquad C\le D,\qquad 6D\le w .
$$
For $i<C$ this follows because the next multiple of $6^n$ is $C$ and $a\ge n$ in that case. Write $w=6D+x$. The common higher digits give $s(w)=s(D)+s(x)$, even if $x$ spans several blocks of length $6^{a+1}$. Thus with $J=5a$ the new displacement satisfies
$$
 0\le6D-1-w'=J-6-F(x)-s(D-i-1)\le J-6. \tag{3}
$$
Adopt $6D$ as the current target at the next clock. Equations (1) and (2) apply with $D,a,J$ in place of $C,n,H$ as long as the state stays below that target. In particular the displacement through clock $D$ is bounded by $R_{-9}(J-6)$ in the unrestricted reverse notation of SixExit.

### An explicit bound allowing two further steps

For $10\le J\le40$ the floor $J-6$ is preserved, since digit sums through 34 are at most 9. For $45\le J<216$ take the least multiple $T$ of 36 at least $J-6$. The bound $R_{-9}(J-6)\le T+5$ follows directly: $G(T-1)=T-1+s(T-1)\le T+14$, while $s(T+j)\le10$ for $0\le j\le5$. To use the latter bound at $j=5$ when $s(T)=5$, use $T=180$ and the smaller invariant ceiling $T+4$ instead, since $G(T-1)=T+13$ there. Thus $J+34$ suffices throughout. At $J=45$ the sharper ceiling 77 is available.

For $J\ge216$ put $Q_0=6^l\le J<6Q_0$ and take the smallest multiple $T$ of $Q_0/2$ at least $J$. Its digit sum is at most 8. A crossing from below into the excess over $T$ injects at most $5(l+1)$, and the excess has coefficient at most $-1$. Thus
$$
 R_{-9}(J-6)\le T+R_{-1}(5(l+1)).
$$
For $l=3$ the second term is at most 63 by SixExit. For $l\ge4$, one may instead use the sharper floor $5l$ since $G(T-1)-T-9\le 5l$. Indeed the leading digit of a number below $6Q_0$ is at most 5. Equation (2) of SixExit then gives $R_{-1}(5l)\le2\cdot6^{l-1}=Q_0/3$. We obtain a ceiling of $3J/2+63$ at $l=3$ and $11J/6$ thereafter.

Each ceiling $V$ is below $6^{a+1}$. At $J\ge45$ two consecutive steps of (2), if both start with nonnegative displacement, decrease it by at least $2J+15-2S$, where $S$ bounds the digit sum up to $V$. This exceeds $V$: take $S=11$ at 45, $S=15$ at $50\le J<216$, $S=20$ at $l=3$ and $S=5(l+2)$ thereafter. For $J\le40$ a single step suffices by $V=J-6$ and $S=9$. Consequently a portion beginning with (3) and remaining below the new target must reach it by $D+2$.

## 3. Advancing the targets

Begin at clock 2 with $w_2\ge0$, which holds also for earlier starts by their first updates. Set the first target to $6\cdot36$. At a target $6C$ reached in the schedule of Section 1, we have $w_{C-34}\ge6(C-36)$. If the current value is already at least $6C$, continue on or above that level. Otherwise use (1) and then (2) until crossing it. If there is a fall below the current target before or on arrival at clock $C+2$, apply Section 2 on the falling step. The new target is at least as high, the current clock is now at most its boundary $D$, and (3) supplies a new starting bound. Continue in the same way, applying Section 2 again to any later fall. If we reach $C+2$ on or above the current target, move to $6(C+36)$, exactly the hypothesis for the next ordinary block.

Stop immediately on any value at least $6Q$. Before stopping, every target obtained from a fall is strictly below $6Q$ because its defining input is at least the new target. An ordinary target advances by 36 in the boundary variable, so it cannot jump over $Q$. Each update advances the clock, which cannot exceed $Q+2$ before success. The bounds in Sections 1 and 2 keep all original states nonnegative: the displacement is always below the width of the adjacent block. In particular this proves the exit assertion.

If the target $6Q$ has not been reached through clock $Q$, then the final portion ending there is necessarily an ordinary block without a crossing. Hence $w_Q\ge6Q-24$. At $6Q=P=6^h$ this gives $w_{Q+1}\ge P+5h+3-G(23)$ by the digit complement below $P$ and $s(Q)=1$, which suffices at $h\ge9$. $\square$

For the physical interpretation use a row of width $P$ with drift $P-5h-4$ in the coordinates of [SixReduction](SixReduction.md). From a nonnegative offset at most $5h+o(h)$ in row zero and a nonzero shifted residue, the negative chart is entered at clock 0 or 1. Its phase is nonzero, so the first row repetition is forced by row $P/6+1$. This gives a common upper time bound and leaves open the difference between the two repetition counts needed in [SixSigned](SixSigned.md).
