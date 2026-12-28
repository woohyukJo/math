# A reduction to exceptional paths at speed $b$

Keep [NestedHolds](NestedHolds.md). In particular the base $b$ is sufficiently large, $D=b-1$, $P=b^r$, $Q=P/b$, $R=P/b^2$, and the long label has period $\ell=Gu$, $\gcd(u,b)=1$, $G\mid b^\infty$. On orbit $\mathcal P_i$ let $c_i$ and $g_i$ be the two first exact coefficients, for speed one and speed $b$, respectively. The first one is used on the orbit **after** the physical hold. The fast test will be on the orbit **before** it. Write $K=(\Xi+\Lambda)b/\log b$, $\Delta=C-a_0$ as there.

At each orbit take the original nonnegative loss $Z^f_{i,n}$ of [FastPulse, (6)](FastPulse.md), with upper mean at most $4u$. It uses only the regular high records of the comparison at $g_i+1$ with time cell $b^n$ and space cell $b^{n+1}$. Put
$$
                Z_n=\sum_{i\bmod G} Z^f_{i,n},\qquad
         \limsup_{N\to\infty}N^{-1}\sum_{n=1}^N Z_n\le4\ell .
$$
Mark a phase $p\in\mathcal P_i$ if the stabilized list at $g_i$ has **no miss of tag $p$**. This list exists by [FastRecords](../comparison/FastRecords.md). Write $B$ for the set of marked phases.

**Theorem (hand proof candidate).** There is an absolute $c_*>0$ such that if two admissible starts on the label fail to meet for any fixed drift $e\ge0$, then
$$
             |B|\ge c_*\min(\ell,K).                                \tag{1}
$$
Furthermore there are arbitrarily long intervals of consecutive positive integers $r$, with lower endpoints tending to infinity, on which **every** $r$ with $b^{r-1}\equiv1\bmod u$ satisfies
$$
        \boxed{\qquad
          Z_{r-2}\ \ge\ c_* b\,\frac{\min(\ell,K)}{1+\Delta}.
                    \qquad}                                        \tag{2}
$$
For $u=1$ the congruence is void. The intervals can be taken inside the nested intervals of NestedHolds, with the prescribed table meetings of Section 3 below. There is a separate lower bound $Z_{r-2}\gg b$ whenever a fast test occurs.

Only the long labels need the reduction by [CoefficientSweep](CoefficientSweep.md). For them the right side of (2) divided by $\ell$ tends uniformly to infinity: $\Delta=o_b(K)$ and $\ell\le b$. The elementary mean bound gives an upper density $O((1+\Delta)\max(1,\ell/K)/b)$ for the set satisfying (2), among **all** orders. This need not preclude the required intervals. In particular no recurrence of small losses on every sufficiently long interval is asserted here.

## 1. The two observations

In (2) of NestedHolds put $q=j+C-c_i$, where $i$ is the orbit after the hold. Let $p_j$ be the phase parameter of the depth after the hold, so that $p_{j-1}=\sigma^{P+1}p_j$ as in TwoSlopes. Extend the parameter through the relevant indices between the two tested intervals using the same relation. Before the hold the phase at clock $t$ is $\sigma^{t-1}p_j$.

At a tested index write $y$ for the depth strictly before the hold, including its input. The following comparisons on the portion from clock $U$ to the observation clock $V$ are ordinary, with coefficient $a$ after subtracting $U$ from the clock:
$$
\begin{array}{c|c|c|c|c}
 \text{window}& U & V & a &\text{width }m_0\\ \hline
 1&(q-3)Q&(q-2)Q& c_i+3&2\Delta+10\\
 2&(q-2)Q&(q-1)Q-R& c_i+2&4 .
\end{array}                                                        \tag{3}
$$
In both cases
$$
          P-m_0Q\le y(V)<P,\qquad \sigma^{U-1}p_j\in\mathcal P_{i-1}.
$$
Indeed in the first case from $V$ to the tentative hit use coefficient $c_i+2$. There are at most $(\Delta+3)R+1$ steps. [TightSpeed, (1)](../comparison/TightSpeed.md) at depth two gives the asserted width. In the second case there are at most $R+R/b+(r-1)^4+1$ steps. Use the clock relative to $U$ on the first $R$ of these, or until the tentative hit. The rest uses coefficient $c_i+1$ with the next clock prefix removed. The same estimate on the one or two portions gives width $4Q$. Complements and prefix removal here stop at the tentative hit, before the subtraction of $P$.

Thus window 2 satisfies [ShortFastPulse](ShortFastPulse.md) with $s_0=1$, and window 1 satisfies FastPulse with the varying width justified next. We conclude in either case that the starting phase in (3) is marked. Also, for a fixed $i$ and window, the number of distinct values of $y(V)$ is at most
$$
                      O((1+m_0)Z^f_{i-1,r-2}/b).                   \tag{4}
$$

## 2. Uniformity in the width

In FastPulse the fixed-width statement and its conclusion about a missing tag continue to hold for any $1\le m_0=o_b(b)$ on these long labels, with the count (4). We check where the restriction occurs. Write $g=g_{i-1}$, $J=g-a$ so $J/b=\beta+o_b(1)$ with $1/2<\beta\le2/3$.

After removing $JQ$ from position the terminal range is $[(b-J-m_0)Q,(b-J)Q)$. Both the small alternative and the continuing one at $g$ from height at most $Q/20$ are excluded as before, since the range stays a fixed fraction away from zero and $bQ$. For larger initial excess a missed tag would give an ordinary speed-$b$ continuation, contrary to the gap of at least $JQ$ at time $Q$. Thus the starting phase is marked. The lower bound at $g+1$ gives the same upper restriction on the initial position as in FastPulse.

The first low index of Section 3 there is at least $b-J-m_0-\rho_b b$ with $\rho_b=o_b(1)$, hence at least $b/4$. Each component ending at a last high record still costs $\lfloor b/100\rfloor$. In comparing two uses of one last record, the height above the shifted origin is at most $(2+m_0+\rho_b b)Q=o_b(bQ)$. The fixed groups in Section 4 of FastPulse therefore still have a coefficient a fixed distance below $\Xi$ in normalized units. With the same choice of group accuracy $1/8$ the difference $n_*$ of the first low indices obeys
$$
                  n_*\le m_0+1+n_*/4+o_r(1).
$$
This gives $O(1+m_0)$ possible indices with an absolute constant. Each fixes the output, proving (4).

## 3. Programming the heights and counting phases

Fix two nonmeeting starts on the label at drift $e$. Take any sufficiently large interval constructed in (3) of NestedHolds. Inside it there is an interval $\mathcal I$ of consecutive $r$ whose length tends to infinity, with a placement of the block list in which **all** the early pairs at $C$ merge at drift $e$, for every $r\in\mathcal I$.

Here are the details to ensure that no positive-density intersection is being assumed. Choose a fixed local drift $d_0>e$ with $d_0\equiv2-C\bmod D$. Write $M=b^h$, $k=\lceil0.30b\rceil$ as in NestedHolds. Take an integer cutoff
$$
               X=Dh+k+kM-\lfloor0.0087M\rfloor .
$$
Use [GrowingTargets, Section 5](GrowingTargets.md) with drift $d_0$, coefficient $C$, all the pairs $(\tau,w)\in E_C$ of TwoSlopes, and one common permitted target in that local label. The parameters obtained are in $[X,X+o(X)]$ and contain an interval in $D\mathbb Z$ of length tending to infinity. Since $X\asymp_b M$, dividing by $D$ yields the desired consecutive $r$ in (3) there. In particular we may impose the stated arithmetic progression without needing an estimate of its density as the base varies.

For each $r$ use the boundary
$$
             Y=\frac{b^{d_0-e}-1}{D}\,b^{(P+Dr-C+1-d_0)/D}.
$$
By [PhaseBridge, Section 4](PhaseBridge.md) the last block has drift $P-Dr-C$ and the resulting local computations give the stated meetings of the points $Y-\tau P-1-w$. They fit far inside the next interval by the position bound of GrowingTargets. The preceding blocks have consecutive coefficients through $C+j_*$ since $j_*+1<b$. Both starts are below them for sufficiently large $r$. Their first offsets there are admissible stable entrances by the preceding jump bound as in [RecordRuns, Section 2](RecordRuns.md). If both passed the early table at zero they would meet. Thus every such $r$ admits a failing entrance and the full conclusion of NestedHolds applies to its witness.

Restrict now to the required progression, so that $Q\equiv1\bmod u$. Each fixed window and fixed starting phase in (3) accounts for at most $1+O(K/\ell)$ indices in the tested intervals. Indeed the phase determines $i-1$ and hence $i$, so $q-j$ is fixed. Equality at two indices then requires
$$
                         (P+1-Q)(j-j')\equiv0\bmod\ell .
$$
The multiplier is $1\bmod G$ and $b\bmod u$, hence a unit modulo $\ell$. The combined span is $O(K)$. After omitting the $O(1)$ indices of NestedHolds there are still $\gg K$ indices in total. This forces $\gg\min(K,\ell)$ distinct phases in the two windows, proving (1).

For each fixed orbit and window the observation $y(V)$ determines the starting phase because the coefficient and duration are fixed there and doubling is invertible on the cycle. Summing (4) over the orbits and the two windows gives (2). $\square$

[The checks](verify_positive_wraps.py) include the two observation times and the rotation count. A sufficient next step would be a bound on the fast losses on the indicated intervals, or an exclusion of the required marked phases. This reduction does not require zero loss on every fast orbit.
