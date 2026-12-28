# Resolving hits at the deadline by successive speed-$b$ cells

**Status.** Hand proof candidate. At lower coefficients the fastest usable table can have hits with zero lead. We allow these hits and also bounded misses. The phases that can have several records in one cell impose a restriction on the preceding cell. This yields a common merger after a short run of cells, with no distribution assumption on the phases.

Throughout $b\ge128$, $D=b-1=2^\alpha m$, $m$ odd and $F(x)=x+s_b(x)$, with $s=s_b$. On a nonzero stable cycle modulo $D$ write $\sigma$ for doubling and use its representatives $0<d_t<D$. Write
$$
 a_-=\lfloor b/2\rfloor+3,\qquad a_+=\lfloor39b/50\rfloor+1 .
$$
For $a_-\le a\le a_+$ consider
$$
          x(t+1)=F(x(t))+a-s(t),\qquad
                    x(t)-t+a-1\equiv d_t\pmod D .                   \tag{1}
$$

## 1. An arithmetic test

A speed-$b$ cell of order $n$ has length $S=b^n$ and target $Y=bS$. Its tag is the phase $d_S$ at the deadline, advanced by the prescribed clock even in case of an earlier hit. Its preceding phase is $d=\sigma^{-1}d_S$. Call this preceding phase **decisive at $a$** if at least one of these tests holds:

1. $d\ge a$ and $2d<D+a-1$.
2. Of the $b-5$ phases immediately before $d$ on the cycle, counted with repetitions, at least four have representatives $f$ satisfying
$$
                          2f>D,\qquad f+3<a .                       \tag{2}
$$

For a list of decreasing coefficients $a_p=A-p$ with $0\le p<L$, require $a_-\le A-L+1\le A\le a_+$ and $L<b$. Partition the chosen cycle of length $\ell$ into orbits of $\sigma^G$, where $G\mid b^\infty$ and $\ell/G$ is prime to $b$. Use the test
$$
 \boxed{\quad
     \text{For every orbit }O\text{ there is a }p<L
      \text{ such that }\sigma^p O\text{ contains a decisive phase at }a_p .
 \quad}                                                            \tag{3}
$$

In a physical river $T_\delta=F+\delta$ put $P=b^h$, $Q=P/b$, $H=Dh$ and $\delta=P-H-A$. Take the **negative stable lift** of a nonzero label of $x+\delta\bmod m$ for the chosen cycle.

**Theorem.** Under (3), there is a fixed $\epsilon_b>0$ such that for all large $h$ on the pairs of nonnegative integers
$$
                         i\le\epsilon_b P,\qquad |x-iP|\le\epsilon_b P
$$
of that label we have, with $M=L(Q+1)+1$,
$$
      T_\delta^{M-i}(x)=T_\delta^{M-i'}(x')
         \quad\Longleftrightarrow\quad
                       2^{-i}(x+\delta)\equiv2^{-i'}(x'+\delta)
                                                          \pmod m .  \tag{4}
$$
The same test applies to the last $L$ cells of a longer run, with their actual coefficients, if at their first local clock the signed depth has size $O_b(h)$ and is at least $-H-o_b(h)$. Number the cells from the start of the whole run and keep the total number below $b$.

For an analytic choice put $r=\lceil\log_2 b\rceil$. For $b\ge256$,
$$
                       L=8r+11                                     \tag{5}
$$
always passes (3) on every cycle whenever the coefficient range fits. A shorter list can be checked directly. [HalfRows](HalfRows.md) uses this freedom.

## 2. The lower estimate with a possible miss

For targets $Y=q b^k$, $1\le q\le b$, with $k$ sufficiently large write $T=Y/b$. From any nonnegative entry at clock zero, one or two below the target, (1) attains $Y$ by clock $T$ without losing sign, or has $x(T)\ge Y-3D$. In the latter case the next update attains $Y$ since the digit sum immediately below $Y$ tends to infinity uniformly over these bounded deficits. The proof is also valid with extra nonnegative multiples of $D$ added.

We detail the extension of [FastBand, Section 4](../comparison/FastBand.md) to the lower endpoint. Use the counts
$$
 x(t)=bt+b-a+d_t+D m_t,\quad
      k_t=\lfloor(b-a+d_t-m_t)/b\rfloor,\quad
                 \lfloor x(t)/b\rfloor=t+m_t+k_t .
$$
As in [ShortBand, Section 3](../comparison/ShortBand.md) use the bound $m_t\ge-3$, and also $m_t\ge-2$ from an entry satisfying it at coefficient $a-1$. In each case, for $x(t)<bt$ the count does not decrease, since $k_t\le\lfloor2d_t/D\rfloor$ and the quotient is at most $t$. Here a low $d_t$ is at most $\lfloor b/2\rfloor-1$. At $x(t)\ge bt$ with quotient $t$ the next output is at least $bt+a$ at the actual coefficient $a$, and the same calculation with $a-1$ still restores the bound $-2$. From clock zero through two the initial count at $a$ is at least $-3$.

For a higher quotient use the watched level $V$ of FastBand and order $l=\nu_b(V)$, $K=Dl$. At either coefficient $a'\ge a_--1$ a fall from above it enters with deficit $V-1-x$ at most $K-D-a'-2$. This requires $l\ge2$. The upper coefficient on the reverse clock to $V/b$ is $-D-a'$. For $l\le b/2$ the deficit cannot increase since $s(z)\le D+\lfloor b/2\rfloor$ up to $K$. For any deficit $z$ left at $V/b$ the next excess is at least
$$
               K+a'-2-F(z)\ge2a'-\lfloor b/2\rfloor>0 .
$$

For $l>b/2$ we justify the same $1.65K$ peak bound as in FastBand. Put $j=\lceil\log_b K\rceil$, $W=b^{j-1}$, and choose $Z$ with $K\le Z\le1.5K$ and $s(Z)\le D-20$. For $K\le1.4W$ take $\lceil1.4b\rceil W/b$, and for $1.4W<K\le2W$ take $2W$. For $K>2W$ round up to a multiple of $W$ if its multiplier is at most $D-20$, and otherwise use $bW$. These choices work since $b\ge128$. Above $Z$ the coefficient is at most $-a'-20$ and fresh entries are at most $D(j+1)$. For $j\le6$ the ceiling $8b+\lfloor b/2\rfloor$ follows as in FastBand since below $8b$ one has $F(z)\le8b-1+D+7$ and in the rest of the ceiling $s(z)\le8+\lfloor b/2\rfloor$. This ceiling is below $0.15K$. For $j\ge7$ the bound $3bD(j+1)<0.15K$ follows from [SpeedB, Section 1](../comparison/SpeedB.md) and $l>b^{j-2}$. The two recovery updates of FastBand now apply, since $s(z)\le0.08K$ on the larger floor. At $V/b+1$ the excess is nonnegative or the next excess is at least $2b$. The former restores even $m\ge-2$, and the latter returns to the line. These estimates keep the state positive and give the shifted line bound $x(t)\ge bt-O_b(1+\log Y)$ before the target, including partial recoveries. The initial steps with small clocks are positive directly.

No watched recovery can remain in progress on the last $b-3$ inputs before $T$, as $T-V/b\ge b^{l-1}$ for $V<Y$. Hence if there is no hit through $T$, the count at $T$ gives the stated deficit bound. For the last input use $\lfloor x(T-1)/b\rfloor\le T-1$ and the same count transition, so this step preserves the bound as well.

## 3. Multiplicity at a single cell

From clocks zero through two and heights at most $n^{12}$ list the first hits $(\tau,w)$ of $bS$ by $S$, with lead $\tau\ge0$ and overshoot $w\ge0$, and **all** misses $[e]$ with $x(S)=bS-1-e$. These lists stabilize and their transfers permute them. The number of records per tag is constant on each orbit in (3).

In detail the upper estimate of FastBand, Section 3, holds at every $a\le a_+$ and bounds the lead and overshoot. At successive $I_j=jS/b$ with pivots $jS$, a path has attained the pivot by that clock or is at bounded deficit by Section 2. If it has attained it but then fallen, its deficit at the clock is at most $D(n-1)+o_b(n)$ by the reverse estimate in FastBand, Section 5. A start on the nonnegative excess over this pivot therefore occurs at clock zero, one or two, with excess $O_b(n)$ by the upper cap and the recovery steps. Subtract the two prefixes and use Section 2 up to the next pivot. The previous caps exclude any earlier hit of that next pivot. This gives the induction also for a bounded miss. The first clock at which these local digits are needed after a miss is still strictly within the next cell.

Thus both the last record and its predecessor project to lists one order lower, with identical leads and overshoots or identical miss parameters. The lists are nested and finite. The signed transfer of [SupportedRecords, (8)](../comparison/SupportedRecords.md) with relative order one is deterministic between the preceding record and the final one, with the same chart bounds as in FastBand. A missing predecessor would decrease the size, so after stabilization the transfer is a permutation. It advances tags by $\sigma^S$ at order $n$. Every tag is available from a bounded representative, and the powers $\sigma^S$ generate the rotations specified in (3) at every large $n$. By the two collisions in SupportedRecords, Section 5, at most **one** record of any given tag can be a miss or have positive lead. This conclusion allows records with lead zero.

Now suppose an orbit has multiplicity greater than one. At each tag in it there must be a zero-lead hit. For its preceding phase $d$, the last input $bS-1-v$ obeys
$$
          v\equiv a-1-d\bmod D,\qquad F(v)\le D+a-1 .
$$
If $d\ge a$ the least possible argument is $D+a-1-d$, below $D$. Twice this argument is the minimum of $F$ in the progression. Thus test 1 precludes that hit.

For test 2 put $T=S$. Unless there was an earlier hit, on $T-b+4\le t\le T-2$ the two quotients $t,\lfloor x(t)/b\rfloor$ are in the same final digit block by the bound $m_t\ge-3$. Consequently
$$
           m_{t+1}=m_t+\lfloor2d_t/D\rfloor-k_t\ge m_t .
$$
Each occurrence of (2) increases this count. Four such occurrences give $m_{T-1}\ge1$ and $x(T-1)\ge bT-a+d_{T-1}+D\ge bT$, a contradiction. Thus either test forces multiplicity one on the whole orbit of tags **following** that decisive phase.

The multiplicity problem is genuine. In base $130$ take $a=68$ and $d_t=86$ on even $t$, $43$ on odd $t$. Both
$$
               x(t)=130t+62+d_t,\qquad x(t)=130t-67+d_t
$$
satisfy (1) from clock zero. The first quotient by $130$ is $t+1$ at even clocks and $t$ at odd clocks. The second is $t$ at even clocks and $t-1$ at odd clocks. Each change by one is carry-free at the required input since $130$ is even. At $T=130^n$ both paths give hits of lead zero, with different overshoots $148$ and $19$ at the same tag. This example concerns the ordinary comparison.

## 4. The successive physical cells

Use the actual signed rule of [BandRows, (5)](BandRows.md). At global clock $pQ+t$, $0\le t<Q$, the position is $(pQ+t+1)P-1-v$. The local coefficient is $a=A-p$. A tentative depth at least $P$ holds the clock for one physical step and is reduced by $P$. Before such a hold the two rules for $v\ge0$ and $v<0$ are
$$
         F(v)+a-s(t),\qquad v+H+a-s(t+1)-s(-1-v).
$$

A cell from the small signed and clock allowances of BandRows, Section 2, has a record from Section 3. Its first hold is by input clock $Q$, including the input **at** $Q$ if the record is a miss. Indeed the shifted lower argument there uses the line estimate at $a-1$ with nonnegative multiples of $D$ added, supplied by Section 2 here. The initial recovery and the changes of shift work with the same sufficiently large fixed boost exponent, as detailed in ShortBand, Section 5. Hence at $(b-1)Q/b$ there is a launch over the penultimate pivot at local clock zero, one or two. Its size is $O_b(h)$ by FastBand, Section 3, taking the initial positive allowance below $\theta P/b^3$ there. The last interval supplies the required stabilized record including a possible miss. The same lower argument gives a hold by input $Q$ from **any** greater positive entry below $P$, without the table assertion. In that case it uses the lower argument up to the penultimate pivot only if there has not already been a hit. The negative allowance in the theorem for subsequent cells is also covered. For a bounded miss, the actual step at the boundary has coefficient $a-1$, exactly the continuation since $s(Q)=1$.

For the small entries a hit holds at input $Q-\tau-1$. There are only boundedly many further clocks with fresh depths $O_b(h)$, so there is just one hold before the next cell starts. The same holds for a miss with the convention of counting its boundary hold in the earlier cell. In all cases the new signed entry has size $O_b(h)$ and lower bound $-H-o_b(h)$ by [AnyStride](../comparison/AnyStride.md) on a negative run. A full cell thus costs exactly $Q+1$ physical updates. The equality across a cell boundary refers to the time after any boundary hold.

The preceding phase of a tag is at clock $Q-1$ in the formal comparison, whether the real hold occurred earlier or later. It advances from cell to cell by $\sigma^{Q+1}$. Indeed through a hold the normalized physical phase doubles once more than on the unheld clock. Thus its orbit advances just by $\sigma$, since $G\mid Q$. At some cell (3) gives a unique record for the common tag. Two paths reaching that record with the same tag agree at equal local clocks, also for a common miss.

For the original inputs of (4) use clock $i-1$ when $i\ge1$, and take a first physical step to clock zero when $i=0$. This step gives $v=H+A-1-F(x)$. Allow $\alpha$ further steps to stabilize if needed and shrink $\epsilon_b$ to fit the signed and clock allowances. The preceding phase on the first cell, reduced modulo $m$, is $-2^{Q-i}(x+\delta)$, giving identical preceding phases on equal corrected inputs. The total number of updates to the end of the run is $M-i$. Necessity in (4) follows by doubling the residue.

Finally take (5). Put $R=2r+2$. Every $R$ consecutive phases have an occurrence in $[D/2,3D/4)$, by the word $10$ argument of [SpeedB, Section 3](../comparison/SpeedB.md). If (3) fails from a phase $d$, take $f_p=\sigma^p d$, $3\le p<L$. At least four of these belong to that interval. Failure of test 1 implies $f_p<a_p$, since $a_p>D/2+1$. Thus all four satisfy (2) for the **initial** coefficient $A$. Let $B$ be the least multiple of $\ell$ at least $L$. We have $B\le b-2$ since either $B=\ell$ or $B<2L\le b-2$. The four indices $p-B$ now belong to $[-(b-5),-1]$, giving test 2 at the initial phase. This proves the analytic assertion. $\square$

The [checks](verify_zero_lead_rows.py) test both decisive-phase conditions, the order of the preceding phases, and the signed step count with the boundary hold. They include an example with two persistent zero leads in one cell.
