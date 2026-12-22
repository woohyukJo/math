# Six representatives for the remaining decimal cycle

> **Historical note.** The six representatives gave an upper bound of eight classes. [DecimalMeeting](../../base10/notes/DecimalMeeting.md) proves there are three.

**Continuation.** [DecimalPairs](DecimalPairs.md) uses this reduction to prove three explicit pairings. Its improved upper bound is $R_{10}(e)\le5$.

Let $s=s_{10}$ and $T_e(x)=x+s(x)+e$ with a fixed integer $e\ge0$ and nonnegative starts satisfying $x+e>0$. A meeting allows different iteration counts. Put $\mathcal U=\{1,2,4,5,7,8\}$ modulo 9.

**Theorem.** The permitted starts with $x+e\bmod9\in\mathcal U$ lie in at most six meeting classes. At each of an unbounded sequence of scales the six representatives can be taken at $X+j$ for $j=1,2,4,5,7,8$, with $9\mid X+e$. The covered initial range tends to infinity.

Consequently the total number of decimal meeting classes satisfies
$$
 3\le R_{10}(e)\le8 .
$$
Indeed the doubling cycles are $\{0\}$, $\{3,6\}$ and $\mathcal U$. Each of the first two gives one whole class by [the zero-cycle theorem](../../zero_cycle/notes/AlignedZero.md) and [the decimal length-two theorem](../../base10/notes/DecimalThree.md). The proof below does not assert that all six representatives in the last cycle meet.

## 1. Rows and phases

Take $h=k_j$ from [UnitSigned](UnitSigned.md) with $j\ge3$ sufficiently large. Put
$$
 P=10^h,\qquad Q=P/10,\qquad K=9h,\qquad d=P-K-3.
$$
Work first with local drift $d$, on three intervals of width $P^2$ with prefixes $J=9,10,11$. Their coefficients $c=3-s(J)$ are $-6,2,1$. In coordinates $Z=JP^2+qP+y$ advance the assigned row $q$ by one, tentatively using
$$
 y'=\begin{cases}
 F(y)+s(q)-K-c,&y\ge0,\\
 y+s(q-1)-s(-1-y)-c,&y<0 ,
 \end{cases}\qquad F(x)=x+s(x).
$$
Use $0\le q<P$ when $0\le y<P$, and $1\le q\le P$ when $-P\le y<0$. On either chart we have
$$
 v'=F(v)+c-s(i).
$$
The positive chart uses $v=P-1-y$, $i=q$. The negative chart uses $v=-1-y$, $i=q-1$. Since $Z+d\equiv q+y+1-c\bmod9$, the chart phases $2^{-i}(v-i+c-1)$ are $-\chi$ and $-2\chi$ respectively, for $\chi=2^{-q}(Z+d)$. Both are units. Unit row advances preserve $\chi$. Repeating a row doubles $\chi$, skipping one divides it by 2, and restarting the index after $P$ rows multiplies it by $2^P\equiv7$. Each operation preserves membership in $\mathcal U$.

A negative output of the positive chart skips a row, leaving a nonnegative $y$ of at most $K+6$. An output $v'\ge P$ of the negative chart repeats a row since
$$
 (q+1)P-1-v'=qP-1-(v'-P).
$$
Its new negative chart value is at most $K+2$. Fresh negative entries from the positive side have the same bound, and positive returns have $y\le K+6$.

Call a magnitude small if it is bounded by a fixed polynomial in $h$. On nonnegative portions starting at most at $K+o(h)$, write the update as $F(y)-c-s(P-1-q)$. The reverse estimate of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex) bounds the peak by $K+o(h)$ including restarts. Thus these portions cannot skip rows. For negative portions we use [UnitForward](../../base10/notes/UnitForward.md), including its late-entry estimate. With small entries its peak and sufficient late clock are polynomial in $h$ in the stated cases.

## 2. The interval of coefficient $-6$

Start anywhere in $[0,9P^2]$ with $Z+d\bmod9\in\mathcal U$. The first overshoot at $9P^2$ is at most $d+9(2h+1)=P+K+6$. This gives row zero with an arbitrary nonnegative coordinate below $P$, or row one with $0\le y\le K+6$.

Every negative portion has small size. Once the original positive chart exits, the preceding bounds apply. A negative input in row $P$ still uses this old interval once more, giving either row one of the next interval with $0\le y\le K+6$, or row zero there with $y\ge P-1-\text{a small bound}$. A skip over row $P$ likewise gives a small row-one input.

Suppose the original row-zero positive chart survives through row $P$. Put $z=v-8Q$ while nonnegative. Then $z'=F(z)+2-s(i)$ in a unit phase, since $s(8Q+z)=8+s(z)$ for $0\le z<2Q$. By [UnitExit](../../base10/notes/UnitExit.md) there can be no checkpoint $z\ge i$ before clock $2Q$, since that would force exit through $2Q$. In particular the initial excess is absent. The unit condition excludes $z=i-1$, hence there is strict lag. Crossings of $8Q$ give at most $9(h-1)$, since $F(8Q-1)=8Q+9(h-1)+6$. Therefore UnitForward gives $v_Q\le8Q+Q/4$.

On $i=lQ+t$, $1\le l\le9$, the excess over $9Q$ has coefficient $3-l$ in a unit phase. The gap $3Q/4$ delays the first crossing on $l=1$ beyond the late threshold, since increments and entry sizes are at most $K+2$. The subsequent coefficients are at most one. Hence $v_P\le9Q+\text{a small bound}$ and $y_P\ge Q/2$.

The interval of coefficient 2 thus receives nonnegative starts of the following kinds. Row zero has $y\le K+o(h)$ or $y\ge Q/2$. Row one has $y\le K+6$.

## 3. The interval of coefficient 2

Every row-zero positive chart forces an upper exit by UnitExit with target $P$. When $y\ge Q/2$ this takes at least $Q/(2(K+2))$ steps. Thus the new negative portion is late and stays small. Any later negative entries are also late.

From the small inputs in rows zero and one the negative chart starts at local clock $i\le2$. Indeed any surviving first nonnegative output is $o(h)$ and the following step must be negative. At $i=0$ we have a checkpoint. At $i=1$ the unit condition excludes zero. At $i=2$ the preceding $o(h)$ output gives a chart entry of size $K-o(h)$, in particular at least 2. Hence the negative chart forces an upper exit, and a row repeats. The new entry is late since the old chart had to grow from at most $K+2$ to $P$ in increments at most $K+2$. Every subsequent negative portion stays small.

In all cases the path reaches $11P^2+y_0$ with small $|y_0|$ and $y_0\le K+o(h)$. A negative $y_0$ still uses the preceding interval on its next step. This convention includes a repetition on the last input row of the old interval.

## 4. Agreement within phases

At prefix 11 the first positive update gives $F(y_0)-K-1$. For negative $y_0$ the update from the preceding interval instead gives $y_0+K-2-s(-1-y_0)$. Both give small signed coordinates, bounded above by $K+o(h)$. Thereafter the coefficient is 1. No skips or repeats occur, by the reverse estimate and UnitForward.

At $t=P-q$ the rule is exactly (1) in UnitSeed at $K=9h$, $\epsilon=1$. Its phase $2^t(y-t+1)$ equals $2^P\chi$ in the current rows. The entry at $t=U(K)$ is small and hence within $W(K)$. By UnitSigned the output at zero is determined by one unit phase.

The six artificial starts $11P^2+j$, $j\in\mathcal U$, have local shifted residues $j$ at row zero and use the same last interval. Their phases are distinct, so their six outputs exhaust the possibilities. Distinctness at equal times follows from invertibility of 2 modulo 9.

## 5. Lifting to any fixed shift

Choose $d>e$ and let $R$ be the decimal repunit of $d-e$ ones. Set $N=R10^{2h+2}$, $X=N+11P^2$. Every start at most $N$ reaches $N+x$ with overshoot $x\le9(d-e+2h+2)+e<9P^2$. On the suffix $[0,10^{2h+2})$ we have $T_e(N+x)=N+T_d(x)$ and $N+e\equiv d\bmod9$. The preceding work fits since $12P^2+P<10^{2h+2}$. Thus every unit-label start on this range meets one of the six indicated representatives.

The cutoffs tend to infinity, so seven distinct unit classes are impossible. If the six representatives meet for arbitrarily large such scales, the lower bound of three classes is attained. Conversely that lower bound forces them all to meet. Any meeting of two of them requires the ratio of their residues to equal a power of 2 corresponding to the difference of their iteration counts. $\square$
