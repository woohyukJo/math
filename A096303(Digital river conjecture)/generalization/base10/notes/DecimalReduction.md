# Putting the decimal residues 3 and 6 on the same clock

**Continuation.** [DecimalThree](DecimalThree.md) uses the estimates of Sections 2–6 on the last physical interval with its coefficient $-1$. Together with [DecimalSeed](DecimalSeed.md) this proves the meeting theorem without needing the particular uncharged test stated in Section 1.

Let $F(x)=x+s(x)$ in base ten and let $T_e=F+e$, $e\ge0$. This note reduces the whole nonzero cycle of length two to a **single phase** of a signed recurrence. The reduction is unconditional. The last synchronization statement is a separate problem.

## 1. What suffices

Put $A=10^h$, $Q=A/10$, $K=9h$, $U=10^{\lfloor h/2\rfloor}$ and $W=10^{\lfloor h/5\rfloor}$. Read the clock $u=U,\ldots,1$ and update
$$
 y'=\begin{cases}
 F(y)-s(u-1),&y\ge0,\\
 y+K-s(-1-y)-s(u),&y<0 .
 \end{cases} \tag{1}
$$
Both branches preserve the condition
$$
 (-1)^u(y-u+2)\equiv3\pmod9. \tag{2}
$$

**Reduction theorem.** Suppose for arbitrarily large $h$ all $|y|\le W$ satisfying (2) at $u=U$ have the same output at $u=0$. Then for every shift $e\ge0$ the permitted $T_e$-starts with $x+e\equiv3,6\pmod9$ form exactly one meeting class.

More precisely, at each sufficiently large $h$ one may bound the number of classes represented on a growing initial range by the number of distinct outputs in this single test. The actual inputs to (1) have absolute value at most a fixed polynomial in $h$. A test on that smaller range is sufficient as well. The congruence in (2) is the same for both original residues. This is why the equal-time comparison has no modular obstruction left on this cycle.

Throughout, “small” means bounded in absolute value by a fixed polynomial in $h$. Only finitely many estimates are composed, independently of the number of updates. In particular a small bound is $o(Q)$. Use the following ingredients.

1. The [uniform reverse estimate](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), Section 2, gives $R_c(X)=X+o(X)$ for fixed $c$.
2. The [decimal forward bounds](DecimalForward.md) give polynomial peaks for small entries with coefficient at most $-1$ for either phase, or coefficient 0 in phase 3. The same holds for **late** entries with coefficient 1 in phase 3. Here an entry is late if its clock is at least $10^L$ in that result for the relevant entry ceiling. For entries at most $K+20$ this threshold is polynomial in $h$.
3. The exit theorems at [coefficient zero](DecimalExit.md) and [coefficient one](DecimalDiagonal.md), and the [lag bound](DecimalLag.md), are used in the indicated phases below.

## 2. Four consecutive prefixes

Choose the local drift $d=A-K-2$. Follow $T_d$ across the four intervals $[JA^2,(J+1)A^2)$ for $J=9,10,11,12$. Their respective costs $c=2-s(J)$ are
$$
 -7,\qquad 1,\qquad 0,\qquad -1.
$$
Represent a point as $X=JA^2+qA+y$. For an input with $0\le y<A$ use $0\le q<A$. For $-A\le y<0$ use $1\le q\le A$. Advancing the assigned row $q$ by 1 gives the tentative coordinate
$$
 y'=\begin{cases}
 F(y)+s(q)-K-c, & y\ge0,\\
 y+s(q-1)-s(-1-y)-c,&y<0 .
 \end{cases} \tag{3}
$$

For starts on the indicated cycle define the physical phase $\chi=(-1)^q(X+d)\pmod9$. It is either 3 or 6, and is preserved whenever the assigned row advances by 1 since $T_d(X)+d\equiv2(X+d)$. On changing the assigned row by one more or one less, its sign reverses. The reset of the row index between intervals has even length $A$, so it leaves the phase unchanged.

Since $X+d\equiv q+y+1-c$, (3) has the following two charts. Both read $v'=F(v)+c-s(i)$ until the sign or row changes.

| Input | Value | Local clock | Phase $(-1)^i(v-i+c-1)$ |
|---|---|---|---|
| $y\ge0$ | $A-1-y$ | $q$ | $-\chi$ |
| $y<0$ | $-1-y$ | $q-1$ | $\chi$ |

If a positive-chart value becomes negative, the tentative $y'$ is at least $A$. Subtract $A$ and advance one extra row. The new nonnegative coordinate is at most $K+7$. If a negative-chart value becomes at least $A$, write $v'=A+w$ and use
$$
 (q+1)A-1-v'=qA-1-w.
$$
This repeats the row and leaves $y=-1-w$, $0\le w\le K+1$. Either adjustment reverses $\chi$. A mere change of sign without a row adjustment leaves it unchanged.

**Size estimates.** On a nonnegative portion that starts at most at $K+20$ the first update of (3) is $F(y)-c-s(A-1-q)$. By the reverse estimate, throughout all such portions $y\le K+o(h)$. We may use one common bound $R_7(K+20)$. Any new negative entry from a positive input has $-1-y\le K+1$, and any return from a negative input has $y\le K+7$. Hence the estimate allows arbitrarily many sign changes. It rules out an extra row skip on such a portion. At an interval boundary the same argument applies from any nonnegative input at most $K+o(h)$ by the same asymptotic estimate. On negative portions apply the forward bounds only when their coefficient, phase and entry clock allow it.

## 3. The first interval gives the required separation

Start anywhere in $[0,9A^2]$ on the given cycle. The first overshoot at $9A^2$ is at most $d+9(2h+1)=A+K+7$. The initial representation is therefore row zero or row one, and row one has $0\le y\le K+7$.

At cost $-7$ all negative portions from small entries are small, in either phase. Thus after the first exit from the positive chart, or from a small start, all coordinates are small with nonnegative ones at most $K+o(h)$. A negative input in row $A$ still uses the first interval. Its output either has a small nonnegative coordinate in row one of the next interval, or it gives row zero there with $y\ge A-1-\text{a small bound}$. A skip over row $A$ also gives a small coordinate in row one.

The only remaining case is a positive-chart path $0\le v_i<A$ from row zero through row $A$. We need to control this case only when $\chi=3$. Put $x_i=v_i-7Q$. While $0\le x_i<3Q$,
$$
 x_{i+1}=F(x_i)-s(i),\qquad x_i-i-1\equiv6(-1)^i .
$$
This uses $s(7Q+x)=7+s(x)$ in the indicated range. At any $i\equiv1\bmod10$, $0\le i<Q$, a checkpoint $x_i\ge i+1$ would force exit through $3Q$ by clock $3Q$, by the extended starting-clock result in [DecimalDiagonal.md](DecimalDiagonal.md). This contradicts confinement. Entries from below $7Q$ have size at most $K$.

Set $j=i+1$ and use $s(i+1)\le s(i)+1$. The nonnegative portions of $x$ satisfy the inequality and phase of the lag bound, with $x_i<j$ at every $j\equiv2\bmod10$. In the case of an initial $x_0\ge0$, the phase forces $x_0\ge7$ and the coefficient-zero theorem would already give exit. Thus the only entries are small. At $j=Q$ we get $x_{Q-1}\le Q/5$ if present. Whether or not it is present, $v_Q\le7Q+Q/5+K$.

The gap to $8Q$ delays the first crossing after $Q$ by at least $(4Q/5-K)/(K+1)$ clocks. On $i=lQ+t$, $1\le l\le9$, the excess $v-8Q$ obeys the update with coefficient $1-l$ in phase 6 and clock $t$, with entries at most $K$. In the first block use late entry at coefficient 0. On the remaining blocks the coefficient is negative. Thus $v_A\le8Q+\text{a small bound}$, giving $y_A\ge Q$ for large $h$.

Consequently the interval of cost 1 receives exactly the following types of bounds, where “arbitrary” allows any nonnegative coordinate below $A$.

| Row | $\chi=3$ | $\chi=6$ |
|---|---|---|
|0| $y\le K+o(h)$ or $y\ge Q$ | arbitrary |
|1| $y\le K+7$ | $y\le K+7$ |

## 4. The interval of cost 1

In row zero, either phase of the positive chart forces upper exit by clock $A$ by the coefficient-one theorem. The negative chart then starts at size at most $K+1$. For $\chi=3$ and $y\ge Q$ this entry is late, since a step increases the positive-chart value by at most $K+1$. All further negative entries before any repeat are then late as well, so the phase-3 bound keeps them small.

For a row-zero start at $y\le K+o(h)$ or a row-one start at $y\le K+7$, the negative chart is entered at clock $i\le2$. Indeed a first nonnegative output is $o(h)$ by (3) and the digit bound on $y$, so a second output must be negative. If $\chi=3$, each such negative-chart entry is a checkpoint: at $i=0,1,2$ the least possible nonnegative values are respectively $3,7,5$. Hence it reaches the upper exit $A$ and repeats a row, now with $\chi=6$.

We need no early bound for a phase-6 negative portion. A repeat from this phase puts $\chi=3$ and gives a small entry. This is necessarily late. Every repeat requires growth from at most $K+1$ to $A$ in increments at most $K+1$, even when taking the last negative portion after a sign change. Since the repeated row is the same as the input row, the new clock is still late. The phase-3 late bound then prevents any further repeat. These arguments give at most two repeats in total and show that a negative input remaining in phase 3 at the end has small chart value. If the upper exit would occur precisely at the last update, the row is repeated there and the input in that row still belongs to this interval.

For the last negative input in assigned row $A$ let $w$ be its output chart value. When $w\ge A$ repeat as above. When $w<0$ the next interval receives a small nonnegative coordinate in row one. For $0\le w<A$ it receives row zero at $y=A-1-w$, and the new physical phase is the opposite of that at the input. Thus if the old phase was 6, the new phase is 3 with an arbitrary coordinate. If it was 3, $w$ is small. In this latter case simply keep the negative representation, namely row one at $y=-1-w$ in phase 3. This is the same point. A nonnegative arrival in assigned row $A$ gives row zero of the next interval with $y\le K+o(h)$.

## 5. Cost zero puts both phases on one clock

The possibilities just obtained are as follows.

* In phase 3, arbitrary $0\le y<A$ in row zero gives the positive chart in phase 6. Its initial value is at least 7 by the congruence, so the coefficient-zero theorem forces exit. A small nonnegative start in row one enters the negative chart within two steps. A negative start in row one already has small chart value. The phase-3 forward bound at cost zero now keeps every negative portion small. No row is repeated.
* In phase 6, the only starts are nonnegative at most $K+o(h)$ in row zero or at most $K+7$ in row one. As above the first negative entry is at $i=0,1$ or 2. At the first two clocks its phase-6 chart value is at least 7 or 5 respectively. At clock 2, the preceding $y_2$ was $o(h)$, so the entering value is $K-3-F(y_2)\ge3$ for large $h$. This last check is needed because the residue alone would permit 0. The coefficient-zero theorem forces upper exit and the row repeats. This changes the physical phase to 3 with a small negative-chart value. From then on the preceding phase-3 bound applies.

In both cases a point of the form $12A^2+y_0$ is reached with a small signed coordinate and $\chi=3$. In particular $y_0\le K+o(h)$. If the coordinate is negative, the point is still in the preceding interval. Its assigned row there is $A$, and the next step has no repeat. This convention also covers a repeat from the very last input in the cost-zero interval.

## 6. The common word and the outer prefix

Use assigned rows $q=0,1,\ldots$ relative to $12A^2$. From the point just obtained the first output is
$$
 y_1=\begin{cases}F(y_0)+1-K,&y_0\ge0,\\
 y_0+K-s(-1-y_0),&y_0<0 .
 \end{cases}
$$
The second line uses the cost-zero interval. Thus $y_1$ is small with $y_1\le K+o(h)$. In rows $1\le q<A$ the cost is $-1$. The negative chart has coefficient $-1$ and therefore a small peak, and the positive chart has the reverse bound. There are no further row changes except the assigned unit advances.

Take $A-q=Q+u$, $U\ge u\ge1$. Then
$$
 s(A-1-q)=1+s(u-1),\qquad s(A-q)=1+s(u).
$$
Substitution in (3) gives exactly (1). As $A-Q$ is even and divisible by 9, $\chi=3$ gives (2). The entry at $u=U$ is polynomially bounded and hence has $|y|\le W$. This proves the claimed single-phase reduction for the local drift.

Finally let $e\ge0$ be fixed. For large $h$ take $R$ with $d-e$ decimal digits all equal to 1, $B=10^{2h+2}$, and $N=RB$. Every permitted start at most $N$ reaches $N+x$ with
$$
 0\le x\le9(d-e+2h+2)+e<9A^2.
$$
This follows by counting digits at the crossing. Within the suffix of length $B$ the shifted orbit is exactly the translate of $T_d$, and $N+e\equiv d\bmod9$. The whole construction fits since $13A^2<B$. This puts every such start in the stated cycle through the same test. As $N$ tends to infinity, one output for an unbounded sequence of $h$ would imply one meeting class. The modular invariant excludes all other starts. $\square$

**Scope.** Even after this reduction one must prove the single-output property of (1) for a suitable unbounded sequence of parameters, or otherwise show that its relevant outputs meet. The length-six cycle of units modulo 9 is a separate question.
