# A fixed upper bound for a long lag in base six

Write $s=s_6$, $F(x)=x+s(x)$, $P=6^5$. Here is the one intermediate estimate needed to start [the signed induction](SixSigned.md).

**Lemma.** Consider a nonnegative run
$$
 v_{i+1}=F(v_i)+1-s(i),\qquad v_i-i\equiv 2^i p\pmod5,\qquad p=1,4,
$$
starting at an arbitrary clock with value at most 3885. Suppose that all inputs strictly lag their clocks. At every clock $6^j$ with $j\ge5$ reached by the run we have $v\le P-501$.

The elementary comparisons in the proof use the six-step arithmetic of [SixForward.md](SixForward.md). In that note the return of its type 1 calculation to at most 110 holds at **every** power $6^j$, $j\ge5$, for coefficient zero. Indeed the last prefix of a length-36 block has weight $5(j-2)$ and the line for cost 9 plus a translation of one gives at most 101.

## 1. Initial and later entries

At clock $P$ subtract $5\cdot6^4$ from clock and value over the last $6^4$ updates. The initial excess is negative by strict lag and every new starting value is below that pivot. Each crossing from below gives excess at most 20. On its nonnegative portions this excess obeys the same strict comparison. The third small-entry bound in SixForward gives
$$
 v_P\le 5\cdot6^4+110<P-501.
$$

Suppose the gap holds at $N=6^j$, $j\ge5$. On $i=N+t$ put $y=P-1-v$. Until $P$ is crossed, $y'=F(y)-25+s(t)$ and $y\equiv-1-t-2^tp$. The first 39 steps from lower bound 500 keep $y$ positive. Here are the lower bounds at successive groups of six steps, then at the last clock.

| $p$ | 6 | 12 | 18 | 24 | 30 | 36 | 39 |
|---|---:|---:|---:|---:|---:|---:|---:|
|1|424|361|282|204|150|87|42|
|4|417|348|270|191|138|79|28|

Round the input bound up to the specified residue and use the least $F$ on that residue at or above it. Only the first six candidates can matter, since $s(y)\le25$ for $0\le y<P$. A new start during this part has the even larger initial gap $P-1-3885$.

Every crossing of $P$ into $z=v-P\ge0$ injects at most 25. In the first block $i=N+t$ the excess has coefficient 1, but every entry has $t\ge40$. We record the two short upper comparisons used from there. In the first comparison use coefficient zero on local clocks $4,\ldots,35$ after removing the clock prefix 36, with entry and restart ceiling 25. In the second use coefficient $-1$ on $0,\ldots,35$ with entry and restart ceiling 40. The entries are ceilings after local clocks $5,11,17,23,29,35$.

| $p$ | First comparison | Second comparison |
|---|---|---|
|1|26, 39, 38, 31, 25, 18|37, 30, 29, 32, 31, 34|
|4|23, 37, 30, 29, 32, 26|39, 38, 31, 30, 33, 32|

For the remaining length-36 blocks through clock 216 the coefficient is at most $-1$, so the second comparison with the usual translation returns to 40. The peaks in these two columns are at most 44 before translation. From clock 216 use the type 1 calculation of SixForward on the intervals $[6^a,6^{a+1})$. This gives peak 264 and endpoint at most 110. On all further blocks $i=dN+t$, $2\le d\le5$, the excess has coefficient $2-d\le0$ and the same phase set. Use type 1 at floor 110 and the return noted above, translating by at most four for the more negative coefficients. Thus $v\le P+264$ holds up to the next power.

## 2. Restoring the gap

For the last 150 steps before $6N$ write $i=6N-1-u$ and again let $y=P-1-v$. We have $y\ge-265$ and $y\equiv u-2^{-1-u}p\bmod5$. With the coefficient at its smallest value, namely $j=5$, we have
$$
 y'\ge
 \begin{cases}
 F(y)+4-s(u),&y\ge0,\\
 y+28-s(-1-y)-s(u),&y<0 .
 \end{cases}
$$
For each step round the incoming lower bound up to the input residue and use the least right side over that residue. For the nonnegative branch only the first six eligible arguments can matter, and for the negative branch only the first four can matter since $s(-1-y)\le15$. If the lower bound is negative, check both signs. These are the resulting lower bounds, read in order after every six updates.

| $p$ | First 30 steps | Through 60 | Through 90 | Through 120 | Through 150 |
|---|---|---|---|---|---|
|1|$-183,-127,-60$, 6, 3|9, 26, 27, 39, 45|62, 83, 120, 131, 163|209, 236, 277, 319, 355|392, 443, 480, 531, 593|
|4|$-176,-119,-53$, 4, 10|27, 48, 40, 46, 63|84, 116, 167, 199, 225|242, 263, 300, 351, 388|429, 451, 497, 559, 625|

If the run starts during these final steps, then until reaching $P$ its increment is at most $26-15=11$ since $s(i)\ge30-15$. The bound $3885+150\cdot11<P-501$ suffices. This restores the gap in every case. $\square$
