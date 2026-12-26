# Different upper thresholds on one cycle

Use $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Fix a nonzero physical cycle $\mathcal R$. Partition $-\mathcal R$ into sets $\mathcal P_r$ as in [RepeatedPassages](../common/RepeatedPassages.md), so $2\mathcal P_r=\mathcal P_{r+1}$ with indices modulo $g$ and $g$ divides a power of $b$. Let $a_r$ be the upper threshold for the unit clock on $\mathcal P_r$ modulo $m$. Assume the **exit hypothesis** of that note at $a_r$ on each set. Write
$$
 A=\max_r a_r,\qquad \Delta=A-\min_r a_r.
$$

We give a two-part terminal reduction. The distinction between the two parts is important. The first is covered by [PhaseBridge](PhaseBridge.md), the second consists of offsets just **above** the final cut.

**Theorem.** Suppose $b$ is sufficiently large. Then
$$
                \Delta+5\le J_b \tag{1}
$$
for the allowance of [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md), by Section 6 there. Thus no separate restriction on the spread of the thresholds is required. At every sufficiently large $h$ put $P=b^h$, $H=Dh$, $Q=P/b$ and $R=Q/b$. Take a multiple $Y$ of $P^2$ such that the four blocks of width $P^2$ immediately before it have effective drifts $P-H-A-j$ for $j=3,2,1,0$ in that order. Start at an entrance into block $3$ with offset at most $P+H+o(h)$ and with shifted phase on the given cycle, already stable modulo $D$.

There are fixed constants $T,W,C$ independent of $h,Y$ and the entrances, such that every such path visits at least one of the following points,
$$
 \begin{array}{ll}
 \text{I.}& Y-\tau P-1-w,\qquad 1\le\tau\le T,\quad 0\le w\le W,\\
 \text{II.}& Y+z,\qquad 0\le z\le C .
 \end{array} \tag{2}
$$
Part II is needed here only when the active comparison in the final block has phase in a set with $a_r<A$. When all thresholds coincide, only part I is needed, giving the conclusion of [PhaseBridgePowers, Section 6](PhaseBridgePowers.md). The proof does not identify arbitrary part II points with part I.

## 1. Uniform comparison facts

Each $a_r$ is also the upper threshold on the corresponding stable lifts modulo $D$, by projection and the large exact input at clock zero, as in [PhaseBridgeEntry](PhaseBridgeEntry.md). The same estimates there and in [PhaseBridgeDelay, Section 1](PhaseBridgeDelay.md) give $|1-a_r|\le b/5+O(1)$, uniformly in the set. For each such threshold the following bounds hold on its own lifted set:

* At $a_r+D$ with any nonnegative multiples of $D$ added, the comparison from clocks zero, one or two hits $q b^k$ by clock $q b^{k-1}$ for every $1\le q\le D$, provided $k$ is large. This is [SpeedB, part 2](../comparison/SpeedB.md).
* At any of $A,A+1,A+2,A+3$, inputs of size at most $Q+o(P)$ cannot hit $P$ by clock $(\Delta+5)Q$. Use [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md) with $M=1$, $N=\Delta+5$, and coefficient increments at most $\Delta+3$. We will also use this assertion on smaller spatial powers.

## 2. Bounded first passages at the maximum coefficient

We need the following extension of [CriticalPassages, Section 1](../comparison/CriticalPassages.md). For the exact comparison on any $\mathcal P_r$ at coefficient $A$, consider entries at arbitrary clocks and heights at most $h^k$ for one fixed $k\ge2$. Stop at a negative output or on reaching $P$. All hits by clock $P$ have bounded lead and overshoot, with constants independent of $h$. They have **positive** lead by [PhaseBridgeEntry, Section 2](PhaseBridgeEntry.md), since $A\le 1+b/5+O(1)$.

To prove boundedness divide $[0,P]$ into $b$ intervals of length $Q$. In the interval beginning at $iQ$ use the excess above $iQ$ and clock relative to $iQ$. Any nonnegative portion of this excess satisfies the ordered upper comparison at $A$, and the updates are exact while the excess is below $Q$. Suppose the initial excess is $O_b(h^k)$ when present. New crossings from below have height $O_b(h)$. By Section 1 at spatial scale $Q$, no such portion reaches $Q$ by local clock $(\Delta+5)R$. This includes entries beginning later than that clock.

For the rest of that interval split the clock into cells $aR+[0,R)$ with $a\ge\Delta+5$. Any nonnegative excess above the **next** pivot $(i+1)Q$ now has upper coefficient at most
$$
                  A+s(i+1)-s(i)-a\le A+1-a<a_r .
$$
Every crossing from below has height $O_b(h)$ by the digit bound up to the first hit of $P$. The subcritical linear peak gives excess $O_b(h)$ throughout, by induction on the finitely many cells. Thus at the next interval the initial excess is at most $O_b(h)$. This proves the induction including paths first entering later. The estimates apply until the first hit. For the final interval one need only use the first-step overshoot bound.

No hit of $P$ can occur before the last interval. On its last nonnegative portion over $(b-1)Q$ ending with the hit, subtract $(b-1)Q$ from both coordinates. The resulting path is exact, with the same lead and overshoot, and has initial height $O_b(h)\le(h-1)^k$. It is in the same phase set. Therefore the set of hit pairs at height $h$ is contained in the one at height $h-1$ for all sufficiently large $h$. The asserted boundedness follows.

## 3. An integer multiple of the clock shift

Consider a unit comparison with coefficient $a_r+c$, where $1\le c\le\Delta+2$, on a portion of one of our physical blocks with fixed normalized comparison phase in $\mathcal P_r$. We use this only **between repetitions**. In particular the choice of $r$ may change at a repetition. Suppose the full clock $i$ can be read from $i=cR$ until its end, which is $P$ or $P-Q$, with no repetition in that part. We allow a reset at $i=cR$ as the initial value. The signed negative rule used here is that of [PhaseBridgeDelay, (3)](PhaseBridgeDelay.md) at this coefficient, with the same $H$. In the shortened clock it is obtained by subtracting $Q$ from the original block clock. At the last negative arrival one need not take any extra step.

We claim that by the last input $i=P-1$ (or $P-Q-1$) the depth is **positive**, and at the endpoint, writing $E=P$ or $P-Q$,
$$
 w_E\ge
 \begin{cases}
 P-O_b(1),&E=P,\\
 P-Q-H-o(h),&E=P-Q .
 \end{cases} \tag{3}
$$
Constants may depend on $c$ and the fixed data. All negative inputs have magnitude at most $H+o(h)$ by the reverse bound of PhaseBridgeDelay.

For a current scale $U$, a power of $b$ starting at $R$, subtract the shift $cU$ from $i$. On $t=i-cU\ge0$ and $w\ge0$ the comparison becomes
$$
 w'=F(w)+a_r-s(t)+D p,\qquad
 p=\frac{s(\lfloor t/U\rfloor)+c-s(\lfloor t/U\rfloor+c)}{D}\ge0. \tag{4}
$$
Here $c<b$. On every aligned interval $[B,B+U)$ the boost is constant. The phase set is unchanged since $g\mid U$ and $cU\equiv c\bmod D$. For an excess over $B$, the two prefixes $B$ removed from the already shifted clock and from the state also preserve the phase set. Thus the launch and waiting argument in Section 3 of PhaseBridgeDelay applies with $a_r$ in place of $A$. When $p=0$ it uses the exit hypothesis, and when $p>0$ it uses SpeedB at $a_r+D$ with an additional $D(p-1)$. At $t=0$, $p=0$ because $c<b$. If the physical depth is negative there, the first two steps or a short loss are handled exactly as in that argument since $s(cU+j)=c+s(j)$ for fixed small $j$.

To shorten the shift use $U_j=R/b^j$ and $I_j=b(U_0+\cdots+U_j)$ until only a large fixed power $S$ remains. Write $I=I_j$ and $U=U_j$. At physical clock $I$, the current shifted clock is $B=I-cU$. Its order is $\nu_b(U)$ since $1\le c<b$. As in Section 4 of PhaseBridgeDelay the waiting estimate gives $w\ge B$ or a deficit at most $5D\nu_b(B)/4$ there. Indeed every possible watched level strictly between $B$ and $I$ has order $\nu_b(U)$, the level $I$ has order $\nu_b(U)+1$, and a level above $I$ has the digit gap used in that note. The boost at $B$ in (4) has $p=1$, since $I/U$ ends in digits $10$.

On the excess over $B$ we need the target $cU$. The clock prefix in (4) may change after $U$ steps, but SpeedB gives the target within $cU/b<U$ steps. Until the hit the digit sum of the state prefix adds exactly: $B/U$ ends in $b-c$ and the excess has quotient at most $c-1$ in units of $U$. The usual one- or two-step recovery from a small deficit applies before using SpeedB. Thus a state at least $I$ is reached at a physical index in $[I,I+cU/b]$. On changing the shift to $cU/b$ the new clock is then in $[I-cU/b,I]$, which fits the waiting argument at $I$. At $I+cU/b$ the next stage can start there. The indices are ordered since $b>c$.

All reductions fit before $P-Q$. With the final shift $cS$ the target on the shifted clock is $E-cS$. For $E=P$, all possible watched levels there are $P-aS$, $1\le a\le c$, of order $\nu_b(S)$. For $E=P-Q$, these same $c$ distances below $E$ work, and a level equal to $E$ gives deficit at most $H+o(h)$ while one above gives $w_E\ge E$, as in [PhaseBridgeBlocks, Section 2](PhaseBridgeBlocks.md). This proves (3). The propagation after the first launch uses positive physical depths throughout. In particular the possible small arrival at the last input with $w<0$ cannot interrupt the argument. One can also see this by applying the waiting estimate at the preceding aligned clock and using the launch or waiting bounds on that last interval.

## 4. Processing the four blocks

Use $w=(i+1)P-1-X$ for the position $X$ local to each block. A repetition at index $i$ holds $i$ fixed and replaces the tentative depth by its excess over $P$. The phase for the next uninterrupted comparison is thereby doubled. A nonnegative output at an ordinary step preserves the normalized phase, and signed steps without a repetition preserve it too. The sign changes and resets give inputs $O_b(h)$.

Two facts hold uniformly on blocks $1,2,3$. After any repetition there is no further repetition by clock $(\Delta+5)Q$, by Section 1 from the fresh polynomial entries. A repetition at or after $(\Delta+4)Q$ leaves only $O_b(h)$ nonnegative depths thereafter, since removing the clock prefix in each remaining cell of length $Q$ gives coefficient at most $A+3-(\Delta+4)<\min_r a_r$. The resulting arrival in the next block is either at most $H+o(h)$ or in $[P-O_b(h),P+H+o(h)]$, as in PhaseBridgeBlocks.

**Block 3.** Consider the first repetition, if any. If one occurs, take $r$ to be the phase index after it. A second repetition gives the late conclusion just stated, so assume none. With no first repetition take $r$ to be the original index. Put $q=3+A-a_r$. If there is no repetition, or the reset occurs at or before $qQ$, start at $qQ$ with the current value. The remaining coefficient is exactly $a_r$ on the translated clock. The exit and retention argument of Section 4 of PhaseBridgeBlocks gives an offset at most $qQ+H+o(h)$.

If the reset occurs later than $qQ$, take the last nonnegative portion before the endpoint, stopping at a small negative-side arrival or large offset if appropriate. At local clock above $h^3$ its entry from the reset or a change of sign is late for $a_r$, hence gives only $O_b(h)$ heights. At a local clock at most $h^3$ apply [PhaseBridgePowers](PhaseBridgePowers.md) with $E=P-qQ$, where $b-q\ge2$. It gives a hit of $E$ with the same retention estimate, or a final depth at most $Q+O_b(h)$. Thus block $2$ receives
$$
 [0,(\Delta+3)Q+H+o(h)]\quad\text{or}\quad[P-Q-O_b(h),P+H+o(h)] .
$$

**Block 2.** In the left range Section 3 of PhaseBridgeBlocks with $q=\Delta+3$ applies, since (1) and $|1-A|\le b/5+O(1)$ ensure $b+A+2-q\ge\lceil b/2\rceil+8$. Its first repetition occurs before $Q$. In the right range Section 1 excludes an early repetition altogether. A late repetition gives an allowed entry to block $1$. Otherwise after $Q$ the translated coefficient is $A+1$, and (3) at $c=A+1-a_r$ applies on that shortened clock with the current phase index $r$. The offset in block $1$ is at most $Q+H+o(h)$.

**Block 1.** The offsets just obtained, and those after a late repetition, are covered by the two ends of PhaseBridgeDelay: from the left the first repetition occurs by $R$ by SpeedB at $A+D+1$, and from the right Section 1 excludes an early repetition. A late repetition again gives either of the two terminal entry ranges. Otherwise apply (3) directly to the full clock with $c=A+1-a_r$, since $cR\ge R$. This gives a bounded offset. In all cases block $0$ receives an offset at most $2H$ or in $[P-O_b(h),P+H+o(h)]$.

**Block 0.** As in [PhaseBridgeEntry, Section 4](PhaseBridgeEntry.md), the left range gives a repetition at index zero, one or two. Use its reset. From the right range use the initial signed input. The resulting nonnegative portion starts with polynomial height at an early clock. When its index $r$ has $a_r=A$, the original exit hypothesis, with the short-loss recovery, gives a hit by clock $P$. It yields part I of (2) by Section 2 above.

If $c=A-a_r>0$, a hit on any nonnegative portion before the next repetition gives part I by Section 2, since every fresh entry from below also has polynomial height. With no such hit, the comparison can reach the shift $cR$ and then (3) applies. Its positive depth at the last input and bounded deficit at the endpoint give a first arrival in part II. This proves (2). $\square$

The calculation does not require the normalized phase at the end to be prescribed in advance. Each use of a clock shift is an estimate on a portion of an already specified physical path. The drift and the location of the four blocks do not vary with the phase.
