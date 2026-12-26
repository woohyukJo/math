# Signed arrivals throughout the open interval above the speed-$b$ threshold

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and use a nonzero stable cycle $d_i$ modulo $D$ in doubling order. Write $\Xi=\Xi(\mu_b)$ for [the limiting step](RotationStep.md) at the distribution of $d_i/D$. Fix $0<\epsilon<1/20$. Throughout take $b$ sufficiently large in terms of $\epsilon$, then $n$ sufficiently large at the given base. Set
$$
       S=b^n,\quad P=bS,\quad H=D(n+1),\qquad
                   \Xi+\epsilon\le a/b\le1+\Xi-\epsilon .             \tag{1}
$$
On clocks $0\le i<S$ consider
$$
 x'=\begin{cases}
       F(x)+a-s(i),&0\le x<P,\\
       x+H-1-s(-1-x)+a-s(i)+D p_i,&-P\le x<0 .
     \end{cases}                                                     \tag{2}
$$
Allow $Dp_i=0$ or $1+s(i)-s(i+1)$ at a negative input. The phase $x-i+a-1$ runs on the specified cycle. Stop at the first hit of $P$ or at clock $S$. We count the lead and overshoot of a hit, including lead zero, or the deficit $P-1-x(S)$ of a miss. The deadline tag is the phase at $S$ extended by doubling even if stopped earlier.

**Theorem.** There is $\gamma_b>0$ such that from
$$
                     0\le i_0\le\gamma_b S,\qquad
                     -\gamma_b P\le x(i_0)<P                         \tag{3}
$$
there is no exit through the lower edge before stopping, and every miss has bounded deficit at this base. When $x(i_0)\le\gamma_b P$, all hits also have bounded leads and overshoots. Write $l,r$ for the last low and first high phase representatives of [TwoStates](TwoStates.md). The following more precise conclusions hold with $B_*=\lceil b^{9/10}\rceil$, for the smaller entry range.

1. At $a\le l-B_*$ **every record is a miss**. There is one fixed deficit per tag for all sufficiently large $n$.
2. At $l+B_*\le a\le r-B_*$ the only records are those of the two-state test. Two possibilities require the all-$01$ condition there.
3. At $a\ge r+B_*$ every record is an early hit with one fixed pair per tag.

No classification within distance $B_*$ of $l$ or $r$ is needed to use the bounds on all records. We give the proof since the interval (1) extends on both sides of the earlier interval, and the first case permits coefficients below the lower barrier of TwoStates.

## 1. The upper cell estimate

Use normalized time $i/S$ and height $x/P$ for a nonnegative portion at coefficient $a$. With any initial height at most $\theta P$ for $\theta=\epsilon/100$, its peak is at most $(1+\theta)P$. Indeed, by [SpeedBCeiling, (7)](SpeedBCeiling.md) the normalized peak is at most $\theta+t+O(b^{-1/12})+o_n(1)$ by normalized time $t$. On reaching $P$ the time prefix in units $S/b$ is therefore at least $b(1-2\theta)-1$. On a portion above $P$ use the pivot $P$ and subtract the clock prefix at the crossing, of weight $j\ge b(1-2\theta)-1$. The remaining clock digits add exactly before $S$, and the excess has upper coefficient $a+1-j$ by subadditivity. The entry height is $O_b(n)$ and the adjusted normalized coefficient is below $\Xi-\epsilon/2$. By [SpeedFront](SpeedFront.md) the peak of this excess is below $\theta P$ through the remaining clocks. This proves the cap also for repeated crossings.

Apply this cap as in [SpeedBRecords, Section 2](SpeedBRecords.md) at fine clock width $S/b^3$ and spatial width $P/b^3$. A fresh nonnegative portion enters at height $O_b(n)$, and an original positive entry can be taken below $\theta P/b^3$. At each
$$
              I_j=jS/b,\qquad Y_j=bI_j=jS,\qquad 1\le j\le b ,
$$
any hit by its deadline is in the last $S/b^3$ clocks. The two maximal clock digits bound the coefficient of the excess by $a+1-2D\le-\lceil D/2\rceil-3$, since $\Xi\le1/2$. In particular excesses at these deadlines are $O_b(n)$. Projecting a hit onto the final cell gives a nested finite list with bounded leads and overshoots as in SpeedBRecords. This proves the upper assertions. Only nonnegative portions were used in the upper argument.

## 2. A signed lower estimate on an aligned clock

For an integer exponent $p$ and constants $B=b^p$, $T=B/b$ use the finite lower comparison in [SpeedFront, Sections 1–2](SpeedFront.md) at margin $\epsilon/2$. We will use it at $a$ and $a-1$, allowing any nonnegative extra multiples of $D$ in lower bounds. At a clock from zero through six a nonnegative start at the origin is now enough, because on $[-B,0)$ the signed digit of order $n+1$ only adds $D(n+1-p)$ to the digit of order $p$. Thus the first finite interval works just as at a positive spatial pivot. A deficit at most $2H$ below zero at the origin can first be recovered in at most three steps, since (2) increases a negative state there by $H-O_b(\log n)$ or more. The same applies from clock one or two. While the start is negative we only use it within the two indicated bounds.

The following consequence records the estimate **during** the waiting procedure. Until the first hit of $P$,
$$
                       x(i)\ge bi-O_b(n+1).                          \tag{4}
$$
Indeed in an ordinary interval at height pivot $uB$ the deviation below the line is at most $2B$. When waiting at a higher aligned level $Y$ of order $k$, either the position is already above the level or the deficit is at most $3Dk+1$ until its deadline and during the recovery of at most six extra steps. This gives (4) since $k\le n+1$. It also shows the following alternative at any observed clock $i$: the deficit relative to the line is bounded by $2B$, or the path is within such a wait with $Y\ge bi-6b$ and this level has already been attained. All waits and restarts below the final target have enough room since the target is a multiple of $B$. The estimate may also start at a matched positive pivot $uB$ at local clock zero through six with nonnegative excess, by starting the same procedure there. Taking the finite lower comparison at the final cut shows that the deficit on a miss is bounded by $B$ when starting at the origin.

## 3. Removing an initial delay

Here we detail why (4) is available on the last half of the interval from the general start (3). Use [BoostedShift, Sections 1–2](BoostedShift.md), with a fixed boost order $m_0$ large enough for its stride-$b^3$ step. Put $U_0=S/b^{m_0+3}$ and $V=U_0/b$, and decrease $\gamma_b$ to ensure $i_0\le V$ and $x(i_0)\ge-V/10$.

For a negative portion before $V$ the deficit $-1-x$ obeys the reversed upper comparison with coefficient at most $1-a-D(n+1-\log_b V)$ and decreasing clock $V-1-i$. [AnyStride](AnyStride.md) bounds it by $V/2$ there for large $n$. On $[V,U_0)$ the sum with $V$ of a still negative state satisfies the speed-$b$ lower rule at coefficient at least $a+D(n+1-\log_b V)-1$ and local clock $i-V$. Thus the return to nonnegative states occurs by $V+V/b+1$ by [SpeedB](SpeedB.md). Every new fall to the negative side enters with deficit at most $D\log_b U_0+O_b(1)$. The same reverse bound before $U_0$ gives recovery at $U_0$ or within two steps. If there was an earlier final hit the procedure stops instead.

At a shifted clock $t=i-U$ with $U$ a power of $b$, subadditivity gives the lower rule at coefficient $a-1$ including the signed branch, with the same phase order because $U\equiv1\bmod D$. Begin (4) at this shifted origin with $U=U_0$. At each successive change set
$$
        U_j=U_0/b^j,\qquad I_j=b^{m_0}(U_0+\cdots+U_j)
$$
and stop reducing at the least power at least $C_b(n+1)$, with $C_b$ large enough. At $I=I_j$, $U=U_j$, (4) at shift $U$ gives $x(I)\ge b(I-2U)$. The exact boost argument of BoostedShift above this pivot has coefficient $a+Dm_0-2$ up to $bI$. This gives attainment of $bI$ by $I+U/b$, if not already attained at $I$. Its size is below $P$ on these changes. The waiting argument (5) there bounds every fresh deficit below $bI$ by $D\log_b U+o_b(\log_b U)$ through $I+U/b$, and recovers a nonnegative excess within two more clocks. Its coefficient on the reverse interval is $1-a-D(m_0+2)$, so it does not require $a\ge b/2$.

At the new shift $U/b$ this is a restart at the matched clock $I$ and pivot $bI$ of Section 2. They are multiples of $T,B$ respectively for large $n$, since even the smallest shift tends to infinity at fixed base. This is the change from the line barrier in BoostedShift. All changes finish before $S/2$. The last shift is $O_b(n)$, giving (4) on the last half. The estimates also exclude failure of the signed chart.

At $I=I_{b-2}$ the deficit below $bI$ is $O_b(n)$. If present it recovers in a bounded number of clocks, by the complementary equation at $I+i$ with decrease $Dn-O_b(1+\log n)$ at each bounded $i$. For the rest of this paragraph write $W$ for a fixed power of $b$ larger than this recovery time and divisible by $T$ for the comparison at $a-1$. By $I+W$ or within two further clocks we have a nonnegative excess. Indeed every fresh fall at a bounded local clock has bounded deficit and uses the same recovery. Start the shifted comparison at shift $W$ from the matched pivot $bI$.

At $I'=I_{b-1}$ the deficit below $bI'$ is bounded if the level has never been attained. To see this apply the alternative of Section 2 at shifted clock $I'-W$. Any watched level must be strictly below $bI'$ and within $bW+6b$ of it, hence of bounded order. If $bI'$ was reached and lost, the deficit is at most $3Dn$ by the complementary bound of SpeedFront. Indeed its fresh value is at most $Dn$ by the clock cost, and the continued formula before $I'$ uses coefficient $-D-a$ and clock $I'-1-i$. This identity is valid also for an early attainment since $I'$ is a single-digit multiple of a power. Consequently by local clock six we have nonnegative excess over $bI'$, unless $P$ has already been reached. Apply Section 2 at unshifted coefficient $a$ in this last cell to obtain the bounded deficit at the final deadline. This proves the lower assertion in (3).

If also $x(i_0)\le\gamma_b P$, Section 1 bounds the excess at $I'$ or its recovery by $O_b(n)$. Through the last cell the global position is positive by (4), so the translated ordinary comparison is exact once the nonnegative local excess is launched, as long as it stays nonnegative. At $a\ge l+30$ and $a\le 4b/5$ the barrier of TwoStates keeps it nonnegative. Above $4b/5$ use SpeedB. Thus cases 2 and 3 are the two-state calculation and the positive-lead result of [LinearRows, Section 1](../rivers/LinearRows.md), respectively. For case 3 the required occurrences in $[D/2,a-12)$ follow from repetitions of the smallest high phase when $\ell<b^{3/4}$. For longer labels the discrepancy estimate of LinearRows applies to the interval of length at least $b^{-1/10}/2$ just above $1/2$. The count in a half-block is $\gg b^{9/10}$. For clarity, when $a/b$ exceeds the earlier upper cutoff in LinearRows, use Section 1 here for the cap and projection. The positive-lead argument there only uses the occurrence condition, the line barrier and $a\le3b/2$. Its permutation and collision argument in SpeedBRecords then uses the same signed orders, now with the cap just proved.

## 4. Excluding all hits on the low side

Suppose $a\le l-B_*$. We first exclude a first hit of $bS$ by $S$ on **any nonnegative portion** from the entry allowance of Section 1. The finite upper argument of [FiniteSpeedB, Sections 1–2](FiniteSpeedB.md) applies with any sufficiently large fixed $Z$. Only its upper part is used. Indeed $0<a<b/2$ gives the required margins. Project any proposed hit down to height $n_0-1$ of TwoStates, with nonnegative entry at most $D(n_0+1)+a$ at an arbitrary clock, by the small-entry upper projection in Section 3 there.

On this bounded height write
$$
        x_i=bi+b-a+d_i+D m_i,\qquad
                k_i=\lfloor(b-a+d_i-m_i)/b\rfloor .
$$
Use the upper version of (5) in TwoStates. We have $m_i\le 2n_0+20$ at every step up to a proposed first hit. Indeed the entry has this bound. When the count is nonnegative up to this bound, $k_i\ge\epsilon_i$ since $a\le l-B_*<D/2-B_*$. The floor differences in that formula are nonnegative, so the count does not increase. From a negative count the possible increase in the count is at most $n_0+5$ by the bound on a single positive step, even if $b-a+d_i-m_i$ is large.

Let $S_0=b^{n_0-1}$. A proposed hit is at or after $S_0-2n_0-25$ by this bound. On the final $\lfloor b/2\rfloor$ inputs, whenever $m_i\ge-b/4$, the floor differences in (5) are nonnegative. In fact both $i$ and $i+m_i+k_i$ are at least $S_0-b$ and the former is below $S_0$. Thus $m_i$ is nonincreasing there and decreases by at least one whenever $\epsilon_i=0$ and $d_i\ge a+2n_0+20$. Once below $-b/4$ it can never exceed $-b/4+n_0+5$ in these inputs, by the bound on a single increase. A late initial entry during or after this half-block already has count below $-b/4$.

The number of required low phases in this half-block tends to infinity uniformly. If $\ell<b^{3/4}$, use the repeated occurrences of $l$. Otherwise use the interval just below $1/2$ of length $b^{-1/10}/3$ as in the discrepancy argument of Section 3. Omitting $2n_0+25$ last inputs changes neither conclusion. Thus the count at the proposed hitting clock is at most $-3$ for sufficiently large $b$. This contradicts attainment by the deadline. The argument excludes a hit in (2) too, since every fresh nonnegative portion starts at $O_b(n)$.

## 5. Only one missed value per tag

In case 1 first consider (2) from clocks zero through two and heights in $[-2H,n^{12}]$, allowing both choices on the negative side. Section 2 gives a bounded miss even at each interior cut $Y_j$ if there is no hit there. At the last two interior cuts a hit is impossible by Section 4 applied after translating from the preceding cut. A nonnegative excess starts at $O_b(n)$ there by Section 1 or a fresh crossing. The translated portion obeys the ordinary rule until the proposed hit. Thus these two cuts and the terminal cut give bounded misses.

At the last two interior cuts remove $I_j$ from time and $Y_j$ from height. The negative local state now has signed order $n$, since $Y_j=j b^n$ with $j<b$. Both input prefixes add exactly on nonnegative local positions. There is no extra boost in the local negative rule since the global position is positive by (4). Thus each consecutive miss projects to a member of the smaller list. The possible deficits are bounded and these lists stabilize by inclusion. Every tag occurs, by taking a fixed appropriate nonnegative initial height. The same projections give a predecessor at the penultimate cut for each terminal member. The deterministic signed transfer is therefore a permutation of this finite list at every sufficiently large order.

If two distinct misses $[e],[e']$ have the same tag, then $e-e'$ is divisible by $D$, since the tag is $a-2-e\bmod D$. At the next signed order $p$ the first ordinary input after clock zero is
$$
                              Dp+a-2-F(e)
$$
or its counterpart for $e'$. Equal values already give a collision. Otherwise let their distance be $z>0$, a multiple of $D$. For arbitrarily large $p$ one can arrange that the smaller is $X=V b^{k+1}+b^k-z$ with
$$
                           k=(z+1+s(z-1))/D .
$$
Indeed $k$ is integral, $b^k>z$ for $b\ge4$, and $V$ can have any required residue modulo $D$. Then $F(X)=F(X+z)$ by complementation at the $k$-digit boundary. This contradicts the permutation, so the stabilized table has one deficit per tag.

For the general smaller entry of the theorem Section 3 gives a nonnegative excess at the last interior cut or by local clock six, of size $O_b(n)$. Equivalently one can use the signed state at the cut itself. At that cut a first hit is excluded as above and the deficit is bounded by Section 3 if never attained. Thus this signed state fits the smaller list at clock zero. This proves case 1. $\square$

See [FrontRows](../rivers/FrontRows.md) for the application. The [integer checks](verify_signed_front.py) test the floor signs, signed orders, and the collision for equal tags.
