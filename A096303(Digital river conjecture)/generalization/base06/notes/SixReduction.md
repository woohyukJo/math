# Four nonzero residues on two clocks in base six

Use base six, $s=s_6$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ with $e\ge0$. Write $A=\{1,4\}$ and $B=\{2,3\}$ modulo 5. The two sets form one doubling cycle together. The estimates used here are [the two exit lemmas](SixExit.md), [the forward bounds](SixForward.md) and the fixed-coefficient reverse asymptotic of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex).

**Reduction theorem.** Let $h$ run through all sufficiently large integers, $P=6^h$, $K=5h$, $U=6^{\lfloor h/2\rfloor}$, $W=6^{\lfloor h/5\rfloor}$. For each fixed $e$ there are unbounded initial ranges of permitted $T_e$-starts on which all the starts with $x+e\not\equiv0\bmod5$ pass through a common signed interval at the same assigned clock. At that clock their coordinates satisfy
$$
 t=U,\qquad |y|\le W,\qquad 2^t(y-t+2)\bmod5\in A . \tag{1}
$$
In fact the entry magnitudes are polynomial in $h$. From there down to $t=0$ the updates are
$$
 y'=\begin{cases}
 F(y)-s(t-1),&y\ge0,\\
 y+K-s(-1-y)-s(t),&y<0.
 \end{cases} \tag{2}
$$
Thus synchronization on each of the two individual phases in (1), on an unbounded sequence of scales, would give at most two nonzero meeting classes. A further identification between them is still needed. A time difference between the two phases at a common future point must be $2\bmod4$, since $2^2\equiv-1\bmod5$.

## 1. Local coordinates

Put $Q=P/6$ and take local drift $d=P-K-3$. Work at positions $X$ with $X+d$ nonzero modulo 5. Use four prefixes $J=5,6,7,8$, each on an interval of width $P^2$. Then $c=3-s(J)$ takes the successive values $-2,2,1,0$. Write $X=JP^2+qP+y$. An input with $0\le y<P$ uses $0\le q<P$, and $-P\le y<0$ uses $1\le q\le P$. Tentatively advance the assigned row $q$ by one. The two updates are
$$
 y'=\begin{cases}
 F(y)+s(q)-K-c,&y\ge0,\\
 y+s(q-1)-s(-1-y)-c,&y<0 .
 \end{cases} \tag{3}
$$

The physical phase $\chi=2^{-q}(X+d)\bmod5$ is unchanged by a unit advance, as $T_d(X)+d\equiv2(X+d)$. Repeating an assigned row doubles $\chi$ and skipping one divides it by 2. Either change interchanges $A$ and $B$. Resetting $P$ rows at a prefix does nothing since $4\mid P$.

In the positive chart $v=P-1-y$, $i=q$, and the negative chart $v=-1-y$, $i=q-1$, the rule in both cases is
$$
 v'=F(v)+c-s(i).
$$
Since $X+d\equiv q+y+1-c\bmod5$, the local phase $2^{-i}(v-i+c-1)$ is $-\chi$ and $-2\chi$ respectively. The positive chart therefore has the same phase set as $\chi$, the negative chart the other one.

If the positive chart falls below zero, subtract $P$ from the tentative $y'$ and advance an extra row. This gives a nonnegative input at most $K+2$. If the negative chart gives $v'\ge P$, write
$$
 (q+1)P-1-v'=qP-1-(v'-P).
$$
The row repeats with a new negative-chart value at most $K+2$. A sign change alone has no effect on $\chi$.

Call a bound small if it is at most a fixed polynomial in $h$. A fresh negative-chart entry from the positive side is at most $K+2$. A return to the positive side has $y\le K+2$. On positive portions starting at most at $K+O(1)$ or $K+o(h)$ the first rule of (3) is the descending comparison $F(y)-c-s(P-1-q)$. By the reverse estimate it stays at most at $K+o(h)$, allowing arbitrary restarts. Such portions cannot skip rows. Late below means after a polynomial number of local clocks sufficient for Section 2 of SixForward with all the indicated small entries. Every positive fixed fraction of $P/(K+3)$ exceeds this threshold.

## 2. Prefix 5 prepares the phase set $A$

Begin anywhere in $[0,5P^2]$ on the appointed cycle. On first crossing $5P^2$ the overshoot is at most $d+5(2h+1)=P+K+2$. Thus row one already has a small nonnegative input. All negative portions are small at $c=-2$. After any exit from the original positive chart the size estimates in Section 1 apply. At row $P$ a still negative input uses the old interval once more, so it gives either row one with $0\le y\le K+2$ or row zero with $y\ge P-1-\text{a small bound}$.

Suppose the original positive chart stayed inside $[0,P)$ through row $P$ and $\chi\in A$. Use $z=v-3Q$ on its nonnegative portions. Its rule is $z'=F(z)+1-s(i)$ and the phase set is still $A$. The initial $z$ cannot be nonnegative since a checkpoint would force exit through $3Q$. At every present clock below $3Q$ the same exit lemma requires $z<i$. Entries from below are at most $5(h-1)$ by the digit sum at $3Q-1$. Thus the lag bound gives $z_Q\le Q/3$ if present.

The first crossing of $4Q$ after $Q$ is now late by the gap $2Q/3$. On $i=lQ+t$, $1\le l\le5$, the excess over $4Q$ has coefficient $2-l$ and phase set $A$. The coefficient-one late bound followed by the nonpositive comparisons gives $v_P\le4Q+\text{a small bound}$. Thus $y_P\ge Q$ for large $h$.

Consequently at prefix 6 the row-zero inputs in $A$ satisfy $y\le K+o(h)$ or $y\ge Q$. Inputs in $B$ there are unrestricted. All row-one inputs have $0\le y\le K+2$. An extra advance on the last step of the previous interval gives precisely the latter bound.

## 3. Prefix 6 prepares the phase set $B$

Here $c=2$. A positive-chart input of phase set $B$ in row zero must exit through $P$ by the coefficient-two theorem. For set $A$ in row zero with $y\ge Q$, the positive chart can stay interior until the end. An exit through the lower side skips a row and gives a small nonnegative input. An exit through the upper side enters the negative chart and must be late, since the initial gap to $P$ is at least $Q$ and each increment is at most $K+2$. In this last case the negative chart is in $B$ and the entry is late, hence it stays small until the next sign change.

From any of the small nonnegative starts in row zero or row one, a negative input occurs at local clock $i\le2$. In fact the first surviving nonnegative output is $o(h)$, and then the next step makes it negative. If $\chi\in A$, the negative chart is in $B$. Its early entry satisfies $v\ge i-1$. At $i=2$ the preceding small output gives $v=K+1-F(y_{\rm prev})-2\ge1$ for large $h$. Thus a repeat occurs by the coefficient-two exit theorem, changing $\chi$ to $B$.

While $\chi\in B$ there is no need to bound the negative chart before its first repeat. Any such repeat changes $\chi$ to $A$, leaving the negative chart in $B$. It is late, since the last negative portion started at most at $K+2$ and had to gain almost $P$ in increments at most $K+2$. Therefore the new negative value is small by the late estimate, with all later entries also late. There are at most two repeats. The arguments show in particular that a remaining negative chart with $\chi\in A$ is small at the end of the interval.

A nonnegative arrival at row $P$ is small or is the unrestricted interior case with $\chi\in A$. For a negative input at row $P$, use the old interval until an output $v'<P$ is obtained. If $v'<0$ this gives the next row one with $0\le y\le K+2$. Otherwise the next row zero has $y=P-1-v'$ and the physical phase is doubled relative to the old input. Thus an old phase in $B$ gives a new phase in $A$ with arbitrary coordinate. An old phase in $A$ gives small $v'$ and we can instead keep its assigned representation, row one at $y=-1-v'$ with phase set $A$.

## 4. Prefix 7 selects $A$

At coefficient one an arbitrary nonnegative row-zero input with $\chi\in A$ has a positive chart in $A$, hence an upper exit by the first theorem of SixExit. The negative chart is in $B$ and is bounded even at early entries. This includes the signed row-one representation just described. A small positive row-one entry gives a negative input within two steps and has the same bound. There is no repeat for these paths.

The only inputs with $\chi\in B$ are small nonnegative ones in row zero or one. Their first negative chart is in $A$ and occurs at $i\le2$. At $i=0$ it is a checkpoint. At $i=1$ its residue is 3 or 4, and at $i=2$ its magnitude is at least 2 by the small preceding positive output. Hence the negative chart exits through $P$, repeating one row and putting $\chi$ in $A$. The next negative chart is in $B$ and stays small. All paths therefore reach a position
$$
 8P^2+y_0,\qquad |y_0|\ \text{small},\quad y_0\le K+o(h),\quad\chi\in A .
$$
A negative $y_0$ still uses the previous prefix on its first update, including when the last row was just repeated.

## 5. Prefix 8 and the outer shift

The first output in assigned row one is $F(y_0)-K$ if $y_0\ge0$ and $y_0+K-1-s(-1-y_0)$ otherwise. Thereafter use (3) at coefficient zero. Both charts have the required small-entry bounds, using the descending comparison for the nonnegative side. Thus there are no further repeats or skips. At $t=P-q$ we obtain exactly (2) and $2^t(y-t+2)\equiv\chi$, proving (1).

For any $e\ge0$ choose $h$ large enough that $d>e$. Take $R$ with $d-e$ base-six digits all equal to one, $B_0=6^{2h+2}$, $N=RB_0$. For starts at most $N$, first passage to $N$ has overshoot at most $5(d-e+2h+2)+e<5P^2$. Within this suffix $T_e(N+x)=N+T_d(x)$ and $N+e\equiv d$. All the indicated paths fit in the suffix since $9P^2+P<B_0$. Sending $h$ to infinity proves the reduction. $\square$
