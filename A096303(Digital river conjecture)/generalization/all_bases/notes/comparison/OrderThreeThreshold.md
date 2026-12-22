# A period-three phase separation in infinitely many radices

The [critical-window test](CriticalWindow.md) gives symbolic families without enumerating the individual radices. This example also illustrates the limit of a two-digit test.

For any integer $h\ge1$ put
$$
 m=36h+2,\qquad b=7m+1=252h+15,\qquad
 D=b-1,\quad M=b^2,\qquad \delta=34h+3.
$$
Consider
$$
 x'=x+s_b(x)+1-\delta-s_b(i),\qquad
 x_0=\delta+pm,\qquad p\in\{1,2,4\}.
$$
The phases are rotations of $(1,2,4)$ modulo 7. Their common limiting threshold is $17/126$, and $\delta=\lfloor17b/126\rfloor+1$.

**Proposition.** Exactly the start with $p=2$ reaches $M$ before a negative value. Its first such event has
$$
 i=(b-37h-3)b+111h+7,\qquad x_i=M+1 .
$$
The start with $p=1$ becomes negative by clock $b$ and the one with $p=4$ does so by $3b$. For sufficiently large $h$ even the $p=2$ start never reaches $b^3$ while nonnegative.

**Proof.** Use the coordinates in Section 1 of the critical-window note. Every units block starts at the original phase since $3\mid b$. The scalar increments follow from its equation (2).

| Current $Z$ | Phase 1 | Phase 2 | Phase 4 |
|---|---:|---:|---:|
| $0,\ldots,3m$ |1|1|0|
| $3m+1,\ldots,5m$ |1|1|1|
| $5m+1,\ldots,6m$ |1|2|1|
| $6m+1,\ldots,10m+1$ |2|2|1|

For starting scalar $z$ write $G_p(z)=Z_b-b$. The next table lists the lengths of the four parts in order, and the excess of the next scalar over $\delta$.

| Phase | $z-\delta$ | First | Second | Third | Fourth | $G_p(z)-\delta$ |
|---:|---:|---:|---:|---:|---:|---:|
|1|0|$111h+5$|$72h+4$|$27h+2$|$42h+4$|2|
|2|0|$111h+6$|$72h+4$|$27h+2$|$42h+3$|0|
|4|0|$111h+6$|$72h+4$|$27h+2$|$42h+3$|1|
|4|1|$111h+5$|$72h+4$|$27h+2$|$42h+4$|2|
|4|2|$111h+3$|$72h+4$|$27h+2$|$42h+6$|6|

For instance $3m+1-\delta=2(37h+2)$. The first part consists of triples with total 2, with the final zero omitted at phase 1. The third part has triples of total 4 over a distance $m=4(9h)+2$. It starts at phase 1 on lines 1, 3 and 5, and phase 4 on lines 2 and 4. Thus it overshoots by one on lines 1, 3 and 5. The remaining triples have total 5. All scalar inputs are in the displayed ranges when $h\ge1$.

For phase 1, the proposed count $n$ starts at zero and ends at $-2$, giving $x_b=-182h-8$. For phase 4, the last three lines have count zero at the beginning of each block, and the third endpoint has count $-4$, giving $x_{3b}=-578h-28$. In these blocks the count rises by at most $37h+2$ in the first part, stays fixed in the second, and never rises in the last two. Thus no value can reach $M$ first, by $x=t+\delta+q+d_i+Dn$ and $q\le2$.

In phase 2 the scalar returns to $\delta$ at every ordinary seam. Each proposed block translates its predecessor by $b$ in $x$. In the first block the count increases from zero to $R=37h+2$ and then returns to zero, so all values are nonnegative. Write $x=bn+Z+d_i$. The quantity $Z+d_i$ is always below $2b$ since $Z\le b+\delta$, $d_i\le4m$. In particular no hit can occur in a block with $q<b-R-1$.

At $q=b-R-1$ a first hit requires the maximal count $R$ of the untranslated block and $Z+d_i\ge b$. The count first attains $R$ at $t=111h+5$, with $Z=3m$ and phase 1. At $t=111h+6$ we have $Z=3m+1$ and phase 2. On the next input the phase is 4, $Z=3m+2$ and $Z+d_i=b+1$. The claimed first hit follows. The last assertion is the boundedness result of [ThresholdReturn.md](ThresholdReturn.md), since the displacement from the limiting threshold times $b$ is bounded. $\square$

Thus a phase can be selected by the first two-digit passage even for a cycle of length three. This example does not select a phase for unbounded passage.
