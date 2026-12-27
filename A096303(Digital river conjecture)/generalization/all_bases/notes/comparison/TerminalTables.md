# A terminating test for signed record tables above the first coefficient range

Use $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ at a sufficiently large base $b$ and a nonzero negative stable cycle of period $\ell$. Write $r$ for one minimal rotation orbit $\mathcal P_r$ as in [FiniteUnitBracket](FiniteUnitBracket.md). Let $c_r$ be its first exact unit-speed coefficient and $d_r$ the finite lower bound in that note. The following procedure requires neither $c_r$ nor numerical data for the limiting rotation. The cutoff on the base is still asymptotic.

Put
$$
 L_2=\lfloor\log_2 b\rfloor,\qquad
 k=\lfloor b/\lceil\log_2 b\rceil^8\rfloor,\qquad
 U_b=\left\lfloor b/2^{\left\lfloor
          (L_2^2\lfloor\log_2 L_2\rfloor)^{1/3}/64\right\rfloor}\right\rfloor .
$$
These use only integer arithmetic. For each orbit try $a=d_r,d_r+1,d_r+2$ in this order. On trial $i=0,1,2$ test just order
$$
                         n_i=(3+i)k                                 \tag{1}
$$
by the ordered upper test (1)–(2) of FiniteUnitBracket. Stop at the first success. Write $p_r$ for its coefficient and $n$ for its order. Put $p_{\max}=\max_r p_r$.

**Theorem.** The trial always stops, and $d_r\le p_r\le c_r\le d_r+2$. For **every** integer $A$ in
$$
                  p_r+2\le A\le p_{\max}+2U_b                       \tag{2}
$$
the stabilized signed table at $A$ on $\mathcal P_r$ is computable by a terminating sequence of finite calculations. It has one record per deadline tag, which can be an early hit or a bounded miss. The tests of the new table begin at order $6k$ and work by nested inclusion. The time to reach the last deletion is not bounded here.

In particular the entire explicit interval
$$
               p_{\max}+U_b\le A\le p_{\max}+2U_b                    \tag{3}
$$
has computable early tables on the full cycle. These are among the simultaneous tables of [SimultaneousCoverage](../rivers/SimultaneousCoverage.md), so that its coverage estimate and tests apply. Notice the difference from the limiting procedure for $c_r$ itself in [UnitTrials](UnitTrials.md). The present stopping test relies on a two-unit margin.

## 1. Why all phases have a short witness at the successful order

Use the constants $c_-,C,V_0$ in FiniteUnitBracket for the proof. In that note the failure of an ordered test at a given coefficient and order propagates to all larger orders once the preceding coefficient has been excluded at the required smaller orders. More precisely its Section 3 proves, at a failed trial with coefficient $a>c_-$,
$$
       \max_{[0,bT]} x\le [2(a-c_-)+1]T
                 \quad(T=b^l,\ l\ge n_i)                             \tag{4}
$$
from every entry at most $kT/b$, on the indicated orbit. Indeed at the first trial the preceding assertion is available at all orders at least $2k$ if $a-1>c_-$. After each failure it is available at all orders from $n_{i-1}$ for the next trial. These bounds leave more than the 20 orders required in that proof. At $a-1=c_-$ use its separate floor argument. Each trial is at most $c_r$ by induction, since (4) excludes any fixed unit-speed path at $a$. By the original bracket the trial at $c_r$ cannot fail. This proves the first assertion.

At the successful trial write $p=p_r$, $l=n-1$, $S=b^l$, $j=l-4$, $W=b^j+b^2$. The successful path reaches $bS-\Gamma_n(p)$ by $bS$, with $\Gamma_n(p)=b^{n-8}+(p+\lfloor b/5\rfloor)b^4$. We claim that for **every** phase parameter $p'\in\mathcal P_r$ there is an ordered upper witness at $p$ with this parameter, reaching
$$
             S-S/b^6\quad\text{by clock }S,\quad
          \text{from }x\le D(l+1)+2b,\quad 0\le i_0<V_0 S/b.          \tag{5}
$$
Only one matched interval is needed for every phase.

First, every level $iS-S/b^6$, $1\le i<b$, is attained by $iS$. Otherwise a crossing above $iS$ after its clock requires a delay at least $S/(b^6 I)$ on that cell, where $I=D(n+1)+2b$ bounds every gain before first success. The excess enters at $O(I)$, in fact at most $I$. Let $T$ be the power at or immediately below this local entry time. For entries before the last output, $S/(b^7 I)\le T\le S/b$. Apply the proof of (4) at the preceding coefficient after removing $T$ in time on $[T,bT)$, then on successive power intervals. The order of $T$ is at least $n-20$ since $n\le5k<b$. The initial bound fits $kT/b$ and each following one fits since $C-c_-=o(k)$. If $p-1=c_-$ use the blocks of length $T$ and the floor in Section 3 of FiniteUnitBracket. The peak on every such excess is below $S/2$, including a possible entry on the final step. Thus the next clock still has a gap of at least $S/2$, and the same argument applies in all later cells. This contradicts the final near hit. A path starting later than a considered clock has the larger gap at its original start by the entry bound. If the path ended earlier at success, the claim is automatic for that level.

Now use $i=2,\ldots,b-1$. The upper cell bound of FiniteUnitBracket applies in each whole cell, at the first one since $H_n\le kS/b$. A level $iS-S/b^6$ cannot be reached before that cell. Remove $(i-1)S$ in time and position on the last nonnegative excess over this pivot up to the indicated near attainment. The inherited excess at the cell start is at most $2b$ or absent, and each fresh crossing has height at most $D(l+1)+2b$. The phase parameters after translation run through the entire orbit since $|\mathcal P_r|\le b-2$ and $2^S$ acts transitively. An entry at or after $V_0 S/b$ would have peak below $S/2$ by the prefix argument of [FiniteMesh, Section 3](FiniteMesh.md). This proves (5).

## 2. Uniform signed bounds

Let $A$ be as in (2). At each order $h\ge6k$ use $P=b^h$, $H=Dh$ and
$$
                 R(h)=10W+4bH .
$$
Define the list $\mathcal L_h(A)$ by exact unboosted signed comparisons
$$
   x'=x+\sigma_h(x)+A-s(t),\qquad
     \sigma_h(x)=s(x\bmod P)+\lfloor x/P\rfloor ,
                  \qquad x-t+A-1\equiv2^t p'\bmod D .               \tag{6}
$$
Start at $t=0$ with $-1-R(h)\le x\le h^{12}$. Stop at the first attainment of $P$ or at its deadline $P$. Retain every hit pair or actual deficit as in [LowerTerminal](LowerTerminal.md), with its deadline tag.

All the required constants fit this range of coefficients. With $\sigma=(\log\log b/\log b)^{1/3}/1000$ in SimultaneousCoverage, put $N=\lfloor b^{1-8\sigma}\rfloor$. Since
$$
        \log(b/U_b)=(1/64+o(1))(\log b)^{2/3}(\log\log b)^{1/3},
$$
we have $C-c_-=o(U_b)$ by FasterMargin and $U_b=o(N)$. Hence $c_-<A\le C+N/4$ and $|A|\le b/5$. Also every $A$ in (3) is at least $C$. The upper cell bound (5) of FiniteUnitBracket still holds here at orders at least $k$. To check it enlarge $V_0$ to $C-c_-+\lfloor N/4\rfloor+6$ in its proof and in FiniteMesh. This is below $b^{1-6\sigma}$, and the coefficient excess divided by $b$ stays $o(\sigma\omega)$. The maximum and descent of FiniteMesh, Section 1, already allow the full interval $|A|\le2b$ above the lower margin. The upper conclusion thus applies to every nonnegative portion in (6), including fresh entries at most $H+O_b(1)$ and the physical choice on negative inputs with entries at most $2H+O_b(1)$.

We claim for every simple target $Y=iP/b$, $1\le i\le b$, **a hit or a deficit at its deadline bounded by**
$$
                        10W+4bD\nu_b(Y).                           \tag{7}
$$
To verify this, apply [FiniteTracking](FiniteTracking.md) with the following exact changes.

* The mesh order $l$ is between $3k-1$ and $5k-1$. All the estimates in that proof use $l\gg(\log b)^{35}$, $C-c_-=o(l)$ and $l=o(b)$, unchanged here. Use (5) as its upper witness. Thus every group consists of **one** mesh cell. Its target is reached or approached within $W+S/b^6<2W$ by its own clock.
* At the initial pivot the deficit can be as large as $R(h)$, exactly the bound used in Section 3 there. Apply the comparison first at $p+2$. As there, adding $A-p-2$ to the position gives the lower comparison at $p+2$ with a nonnegative boost from (6). The argument works up to a near attainment of the desired target. The entry threshold $R(h)$ only becomes easier under this translation. A near attainment after restoring the position loses at most $A-p-2\le2b$. The true lower chart cannot fail first. During the initial recovery at $q=h>l$, the translated negative part is bounded by $R(h)+O_b(1)$ or $12b^j$ in the two cases there. In tracking or waiting at a positive pivot, the margins from zero are larger than $2b$. At zero use the tracked lower bound $-W$ after recovery.
* Continue groups until a matched start at the target or a hit. No final group of $b$ cells needs to be discarded since each new target is just one cell away. For a missed level, the reverse bound in FiniteTracking, Section 2, is valid from a floor of $3W$ as well as $2W$. In its first case the pivot $6b^j$ exceeds this enlarged floor, and in the second the larger floor $2Dq$ already suffices. Thus the near attainment at $Y$ within $2W+2b$ gives (7) via the decreasing-clock bound. If the translated comparison already reached its level, one can also start this last wait directly on the original trajectory. The spatial complement below $Y$ uses at least $h-1$ digits and the time complement is valid for all earlier clocks since $Y$ is a single digit times a power. The coefficient of the reversed rule is $-A$, no larger than $-(p+2)$, with the corresponding negative phase.

These bounds justify (7) in the entire induction. In particular at any matched interior level already hit, a fresh fall has deficit at most $Dh+O_b(1)$ and the same reverse bound applies. All arguments for (7) allow the physical nonnegative boost $1+s(t)-s(t+1)$ at negative inputs.

## 3. A stopping rule

For all $h\ge6k$,
$$
                \mathcal L_{h+1}(A)\subseteq\mathcal L_h(A).
                                                                         \tag{8}
$$
Indeed consider a path at order $h+1$ through cells of length $P=b^h$. At the penultimate and last interior cuts $iP$, $i=b-2,b-1$, its excess is at most $2b$ by the cell estimate, or negative. Its deficit is at most $R(h)$ by (7) for a miss or by the same reverse bound for a fall. No hit of the full target could have occurred before the last cell. Subtracting $iP$ in both coordinates yields (6) at order $h$ up to the next hit or deadline. In particular the actual state is positive in these final cells. While below the new pivot its deficit starts within $R(h)$ and the recovery estimate in Section 2 keeps it in the last $P$ digits. Thus no optional physical boost at the original zero appears in this projection. The argument proves (8) also for the original physical choice mapped to the unboosted smaller list. It gives a predecessor in the smaller list at the penultimate deadline.

The finite lists stabilize by inclusion. Each tag occurs at every order by taking a bounded clock-zero input in the appropriate progression. As in LowerTerminal, Section 2, the transfer from the predecessor is deterministic even for a hit before its own deadline. The orders of both signed coordinates in this transfer are $h$. The hit leads and overshoots, and the deficits at a miss, are bounded at the fixed base by (8). A lead zero is impossible by [PhaseBridgeEntry, Section 2](../rivers/PhaseBridgeEntry.md), since every last nonnegative portion has polynomial entry size and $A\le b/5$. Thus the stabilized transfer is a permutation for every sufficiently large integer order. The two collisions in [RecurringPassages, Section 3](../rivers/RecurringPassages.md) exclude two records of the same tag.

Compute lists from $h=6k$ until there is **one record per tag**. The computation terminates by the preceding argument. At the first such list no record can ever be deleted, by (8) and occurrence of every tag. Physical entrances give the same records at all sufficiently large orders by the projection. In the range (3) an ordinary start at zero of nonnegative count at $A$ has an early hit by FasterMargin and the deadline exclusion. This can be done for each tag. Hence the computed list is exactly the early table of [RankIntervals](../rivers/RankIntervals.md) used at this coefficient. $\square$

For example, for every sufficiently large base with a label of period two one can **compute** the two leads throughout (3). If a difference occurs the label has one class at every drift by [LeadGraph](../rivers/LeadGraph.md) and SimultaneousCoverage. This corollary has no guarantee of a difference. The conditions in [PhaseRouteInverse](../rivers/PhaseRouteInverse.md) apply to a tie.

## 4. Computing the signed list without enumerating all clocks

Direct enumeration already proves termination. One can evaluate each order in a number of bit operations polynomial in $h$ at fixed base. For detail let $U$ be the least power at least $b^{5k+2}+h^{14}$. Then $S\ll U<P$, $R(h)+S+2b<U$ and $U\mid P$. Use the strip $|x(t)-t|\le 3U$ up to first hit.

Indeed, for the upper bound on each cell of length $U$ use the cell estimate of Section 2 after equal prefixes are removed. Initial nonnegative excesses are bounded by $h^{12}$, by $2b$ from the preceding cell, or by $O_b(h)$ from a fresh crossing, all inside the allowance. A negative state at the original origin can simply be ignored until a nonnegative entry. For the lower bound the proof of (7) follows a group of length $S$ or waits at a level of order at most $h$. Before the next attainment the relative deficit is at most $R(h)+S+2b$, since $R(h)$ covers also the recovery estimates and the $2b$ covers the coefficient change. After a translated hit with the true path still below $P$ use its reverse bound through the deadline. These estimates also apply if a larger level is reached while waiting.

For (6) add $P$ to the initial clock and state. This gives the ordinary digit rule up to the new target $2P$ and deadline $2P$ since
$$
              s(P+x)=1+\sigma_h(x),\qquad s(P+t)=1+s(t)
$$
on the two input ranges. The strip is unchanged. The aligned words of [ExactLiftAlgorithm, Section 3](ExactLiftAlgorithm.md) in the second half of $[0,2P)$ work with these endpoints. All word lengths are powers of $b$ dividing $P$ and the end flags are identical in meaning. Thus polynomial work follows as in [UnitTrials](UnitTrials.md), with a single starting clock and the indicated signed interval.

The [implementation](verify_terminal_tables.py) includes the finite choice of the trial, the table at the doubled endpoint, and the stopping rule. Its short checks test those identities. They do not establish the large-base cutoff or predict how long the stopping test takes.
