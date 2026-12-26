# Separating two drift partitions at all spacings divisible by $b-1$

Put $D=b-1$, let $m$ be its odd part and let $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$. A label is the cycle of $x+e$ modulo $m$ under doubling. All drift parameters are nonnegative integers. We exclude the start $0$ at drift zero.

**Theorem.** For every base, a function invariant under both $T_e$ and $T_{e+p}$, for any positive multiple $p$ of $D$, is constant on each label of $T_e$. The second invariance is only needed for sufficiently large inputs. For $b\ge11$ the following finite version holds.

Let $P=b^r$ be sufficiently large in terms of $b$, and let $e,p\le P/64$, with $p>0$. Assume either $D\mid p$ or $m\mid p$ and $p\ge6D$. On $[0,b^{4P})$ suppose a coloring is preserved by both updates whenever the input and output lie in this interval. Then all permitted starts up to $P^2$ on any one label have the same color. It suffices to impose the rules only on that label at drift $e$.

For the infinite assertion in bases through ten one can simply use the classification of [ThroughTen](../../lean/Classification/ThroughTen.lean). For larger bases the finite assertion suffices: every pair is eventually included, and in the proof the second rule is invoked only at positions tending to infinity.

The two drifts are used as **choices** at individual steps. This hypothesis is essential to the argument. Section 5 gives an unconditional restriction on any coloring separating two actual rivers at one drift.

## 1. The short spacings

If $0<p<6D$ and $D\mid p$, use [Brackets](Brackets.md) at $g=D$, including its single-spacing case. For $M=P^2$, the quantity $H=2+e+D\lceil\log_b(M+2)\rceil$ is $O_b(P)$. All tests and their updates lie below $b^{4P}$ for large $P$. The proof uses only the two rules in this range. There are just five possible spacings here, so the threshold is uniform.

## 2. Placing two blocks

For the rest assume $m\mid p$ and $p\ge 6D$. We shall specify a local drift $A$ between $3P/4$ and $2P$ and a first width $Q$ which is a power of $b$ between $P^{3/2}$ and $b^5 P^2$.

With $J=\lfloor P/4\rfloor$, choose $J\le d_*<2J$, $d_*\equiv A+1\bmod D$, by [SingleDrift](SingleDrift.md). For all large $P$ it merges equal residues modulo $m$ in $[0,X]$, $X=\lfloor P^{19/20}\rfloor$, in a common time at most $P$. Indeed the initial width there is $J^{1-o(1)}$. Put
$$
 \tau=(A+1-d_*)/D,\qquad
 V=(b^{d_*-e}-1)/D,\qquad U=Vb^\tau-1,\quad Y=UQ .
$$
The lengths are positive, $\tau\gg_b P$, and $s(U)+e=A$, $s(U+1)+e=d_*$. The blocks starting at $Y$ and $Y+Q$ have widths $Q$ and $b^\tau Q$ respectively. Both lie in the claimed range, since $d_*-e+\tau+\log_b Q+1<4P$.

Every permitted start up to $P^2$ enters the first block at a local coordinate $x$ with $0\le x\le A+O_b(r)$. Indeed every earlier jump is $O_b(P)<Q$ by the digit length, and the final jump starts in the preceding block where the drift is $A-1$ since the last digit of $U$ is maximal. In the first block we may take local steps with drift $A$ or $A+p$ if they preserve the given color. Under the hypothesis both choices preserve it and the shifted phase doubles in both cases. Fix one target residue in the label, of period $l\le m$. It suffices to reach the second block at an offset in $[0,X]$ with this target phase. Its shifted residue is the offset plus $d_*$ modulo $m$. The final $P$ ordinary steps with local drift $d_*$ fit by the width of this second block.

## 3. Spacings from $6D$ to $P^{3/4}$

Take
$$
 N=b^{r+5},\qquad Q=NP,\qquad a=5D,\qquad A=P-Dr-a .
$$
Use the first crossing in [SparseControl, Section 1](SparseControl.md). We check the margins for this smaller $a$. From $x<2P$ the ordinary path $x_t$ with local drift $A$ has $w_t=(t+2)P-1-x_t$. Until hitting $jP$ for a chosen $2\le j\le l+1$, write $w_t=qP+v$, $0\le v<P$. As long as $w_t\ge0$ we have $0\le q\le\min(l,t+1)$ and
$$
 w_{t+1}=F(w_t)+a-s(q)-s(t+1-q).
$$
For $t<l$ the two costs sum to at most $t+1$. Thereafter they sum to at most $s(t-l)+l+1$, by subadditivity. Hence the lower margin $3D$ of [ShortMargins](../comparison/ShortMargins.md) applies from clock $t=l$ if needed. All states are nonnegative until the hit, which occurs by $t=l+2jP$ since otherwise $w_t\ge2jP-O_b(r)$ at that time. These positions lie below $Q$ by $b^5>2(l+1)+1$.

The overshoot above $jP$ is less than $Dr+a$ by the last step. At the hit assign row $i=t+2-j$ and offset $y$ by $x_t=iP+y$. Then $1\le i<N$, $-Dr-a\le y<0$. Advance the row by one at each further step. On nonnegative offsets take the lower drift, giving
$$
 y'=F(y)-s(N-1-i).
$$
On negative offsets, with depth $v=-1-y$, take the upper drift before the last row, giving
$$
 v'=F(v)+a-p-s(i-1).
$$
Since $a-p\le-D$, the upper margin of ShortMargins gives negative depth $O_b(r)$ from every entry of that size. Entries from the nonnegative rule have depth at most $D(r+5)$. New nonnegative entries have size at most $p+D(r+5)$, so the reverse estimate of [AnyStride](../comparison/AnyStride.md) at coefficient zero gives height $O_b(p+r)=o(X)$. Thus both signed formulas remain valid by first crossing.

Over the final $r^2$ rows a negative signed input gains at least $Dr-O_b(\log r)$ even at the lower drift, by complementation of $i-1$. Every new negative entry is $O_b(\log r)$ in depth and returns in one step. The last update at $i=N-1$ can always use the lower drift, giving a nonnegative final offset. Hence the first crossing of $Q$ occurs at step $N+j-2$. Choose $j$ to give the prescribed target from the shifted entry phase. Section 2 finishes the proof in this range.

## 4. Larger spacings

Suppose $P^{3/4}\le p\le P/64$. Direct control to error $O(p)$, as in [TwoLocalDrifts](TwoLocalDrifts.md), could exceed the allowed width. Instead take
$$
 K=\lfloor P^{1/8}\rfloor,\quad Q=b^{\lceil3r/2\rceil},\qquad
 A=p\lceil P/p\rceil+\lceil p/(lK)\rceil.
$$
Thus $P\le A<2P$. Let $x$ be the local entry. With $Z=Q+X/2-x$, consider the real interval
$$
 \frac{Z}{A+2p/3}\le n\le\frac{Z}{A+p/3}.
$$
It has length $\gg_b Qp/P^2\gg P^{1/4}$, so it contains $K+1$ consecutive members of the progression of integers modulo $l$ giving the target phase. The values of $Z-nA$ at these choices move modulo $p$ by the negative of
$$
 \Delta=l\lceil p/(lK)\rceil,\qquad p/K\le\Delta\le p/K+l .
$$
Since $K\Delta\ge p$, one of them lies within $\Delta$ of a multiple $kp$. This is just crossing a multiple by a decreasing arithmetic progression on the line after removing the integral multiples of $p$ in each step. The defining interval gives $n/3\le(Z-nA)/p\le2n/3$, so $0\le k<n$ for large $P$.

Take $k$ upper steps and $n-k$ lower steps, saving a lower step for the last. Their displacement excluding digit sums is $nA+kp$, placing the nominal endpoint within $\Delta$ of $Q+X/2$. We have $\Delta=O_b(P^{7/8})=o(X)$ and the total digit sums up to the crossing are $O_b(nr)=O_b(P^{1/2}r)=o(X)$. All inputs before the last step stay below $Q$, by the same estimates at a first attempted crossing and the remaining nominal step of size at least $P$. The final position is therefore in $Q+[0,X]$ and has the target phase. This proves the finite assertion and hence the theorem. $\square$

## 5. A linear number of different partitions

Let $e$ now be fixed and let $c$ be invariant at drift $e$ only. For $b^{h-1}\le u<b^h$ write
$$
 M_h(u,v)=c(ub^h+v),\qquad 0\le v<b^h .
$$
Suppose $c$ separates two fixed starts of one label. For **every** sufficiently large $h$ there are $\gg_b h$ rows whose partitions into equal colors are pairwise distinct. Moreover this holds on each of $b^{\Omega_b(h)}$ disjoint aligned subintervals of the columns, with the same rows throughout.

Indeed bases through ten are excluded by the classification. For larger bases choose $P=b^{\lfloor\log_b(h/5)\rfloor}$, so $h/(5b)<P\le h/5$. Take one $h$-digit prefix per weight
$$
 1\le s(u)\le P/256,\qquad s(u)\equiv1\pmod D .
$$
For example use the leading digit one and add maximal digits from the right. Take $a=\lfloor P/(256D)\rfloor$ and fix any column prefix $0\le w<b^a$, including leading zeros. In the corresponding interval of width $b^{h-a}$ each chosen row realizes the local drift $d_u=e+s(u)+s(w)\le P/64$. The two original orbits reach this block at offsets at most $e+2Dh<P^2$. Those offsets give two different colors on one label at $d_u$.

If two row partitions agree on the interval, take the coloring of the row of lower weight. It is invariant under both local updates as long as their inputs and outputs stay inside the interval, since the other update preserves the second coloring and the partitions agree. The spacing is a positive multiple of $D$. As $h-a\ge4P$, the finite theorem contradicts the two different colors. This argument is independent of $w$.

For a field-valued invariant with $r_h$ distinct values in the table this gives
$$
 \operatorname{rank} M_h\cdot\log r_h\ \ge\ \log h-O_b(1).
$$
Indeed restriction to a column basis distinguishes all distinct rows. In particular the indicator of a separating meeting class has rank at least $\log_2 h-O_b(1)$ over any field. This improves the coefficient of the logarithm in [TwoLocalDrifts](TwoLocalDrifts.md), while using wider subintervals. The number of required states in any deterministic computation reading the prefix first is at least a constant times $h$. The result is a necessary condition on a counterexample, not an upper bound for actual invariant ranks.
