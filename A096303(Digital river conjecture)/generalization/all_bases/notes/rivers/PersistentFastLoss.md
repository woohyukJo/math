# A fast loss at each of many consecutive orders

Let $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$. Take $e,x\ge0$, $x+e>0$. On a nonzero label $\mathcal R$ of $x+e\bmod m$ let $\ell$ be the period of doubling. Write
$$
                   \ell=G u,\qquad G\mid b^\infty,\quad (u,b)=1 .
$$
Thus $u$ is the largest divisor of $\ell$ coprime to the base. We use the negative stable lift, its rotation orbits $\mathcal P_i$ of size $u$, and the first exact speed-$b$ coefficients $g_i$ as in [FullFastIntervals](FullFastIntervals.md).

**Theorem (hand proof candidate).** For some absolute constant $c_*>0$ and all sufficiently large integer bases, the following holds:
$$
          \boxed{\quad u\le c_* b
              \quad\Longrightarrow\quad N_e(\mathcal R)=1
                                 \quad\text{at every drift }e.\quad} \tag{1}
$$
Here $N_e$ counts meeting classes with independent step counts. In particular a large-base counterexample requires $\ell\gg b$ and $G=O(1)$ with absolute constants. This improves the period range $\ell\le c b/\log b$ of [CoefficientSweep](CoefficientSweep.md). Its quantitative count still applies. The coarse summation below allows $c_*=10^{-10}$ in (1), without a numerical starting base.

We can assume $\ell\ge b^{3/4}$ by CoefficientSweep. Write $K=(\Xi+\Lambda)b/\log b$ as in [NestedHolds](NestedHolds.md). The key is to use **one output on a smaller mesh** inside each failure, with a fixed fractional bound at both ends. At the specially chosen orders this yields an obstruction one digit lower, of the same type. The number of times this can be repeated is proportional to the order at a fixed base.

## 1. A descent at speed $b$

Fix one orbit and abbreviate $g=g_i$. At exponent $n$ put $B=b^n$, $T=B/b$. Suppose the following trigger is available:

* Every ordinary comparison at $g$ on this orbit attaining $B$ for the first time from below, without prior sign loss, at clock in $[0.62T,T-T/b]$ is successful at speed $b$.

This is [FullFastIntervals, (2)](FullFastIntervals.md). Use the nonnegative loss $Z^f_{i,n-1}$ of [FastPulse, Section 1](FastPulse.md) on time mesh $T$, space mesh $B$, with upper mean at most $4u$. All thresholds on $n$ are taken at the fixed base.

Consider a nonnegative ordinary portion at $g+1$ in $[0,bT]$ with parameter on this orbit. Allow entry at any clock with polynomial height at most $(n+1)^{12}$. Assume the portion is present through $bT$, stays below $bB$ and has endpoint
$$
                           0.30 bB\le X(bT)\le 0.70 bB.            \tag{2}
$$
Then
$$
        Z^f_{i,n-1}\ge\lfloor b/100\rfloor ,
        \qquad\text{and (2) has a witness at exponent }n-1.        \tag{3}
$$

To prove this, use the high cuts at clock $aT$ with position target $aB$, from index two on. A high cut is a hit by that cut or a position at least $(a-1+1/20)B$ there. A cut before entry is low. Let $l$ be the first low cut. It exists by (2) and retention up to $o_n(B)$ at the fixed base, by [AnyStride, (2)](../comparison/AnyStride.md) on the complement below $bB$. The same retention from cut $l-1$ gives $l\le0.70 b+3$ (automatic if $l=2$). After the low cut, on the last nonnegative excess over $(l-1)B$, remove $lT$ in time and use [FastPulse, (4)](FastPulse.md) at $g$. Its entry is at most $B/20$ or polynomial. The continuing case would give $(b-1)B+O_b(n)$, excluded by (2). Thus $l\ge0.30 b-o_b(b)$, also if the endpoint is already below $(l-1)B$. There is a terminating chain of high records from cut two to $l-1$. The component of the last one proves the loss in (3) by FastPulse, Section 3.

Use the value of this last high cut
$$
                           v=X((l-1)T)-(l-2)B .
$$
Remove $(l-2)B$ in space and $(l-1)T$ in time. The trajectory from $v$ has coefficient $g$ up to clock $dT$ with $d=b-l+1$. It stays positive: $v\ge B/20$ by the high cut and the bounded steps after a possible hit, and retention applies from this cut. Prefix addition is exact by $X<bB$. It cannot be a successful ordinary launch, since its endpoint at $dT$ is at most $(1+\rho_b b)B$ with $\rho_b\to0$ by the small bound just used. On extending it through $bT$, [TightSpeed, (1)](../comparison/TightSpeed.md) could give further gain of at most $(l-1+o_b(b))B$. This contradicts the lower bound $bB-B$ of [FastRecords](../comparison/FastRecords.md) for a successful launch already present at $bT$. The same argument applies one more cell on, if the value
$$
                         v'=X(lT)-(l-1)B<B/20
$$
is at least $3T$: the new launch at $g$ remains positive by retention and has a small endpoint after $b-l$ cells. A sign loss before the endpoint would also preclude success, but retention is used to justify the prefix translation on the original trajectory.

By the upper cell bound of [FastBracket, (5)](../comparison/FastBracket.md), $v\le B+2b$. If $v\ge B$, use [FastOneUnit](../comparison/FastOneUnit.md) when the table at $g$ has a hit, subtracting $B$ in space. At $g+1$ this forces attainment of another $B$ by $T+1$. Even a bounded miss or a first hit by $T$ gives $v'\ge B-o_n(B)$ by retention, contradicting the low choice. If the table has no hit, $v$ is already successful by FastRecords, another contradiction. We conclude $B/20\le v<B$.

Let $t$ be the first attainment of $B$ in the launch from $v$. Remove $2T$ in position to apply FastBracket at $g+2$ with signed order $n-1$ below the pivot. Thus $t\le(b-2)T/b+1\le T-T/b$. The trigger excludes $t\ge0.62T$. It also excludes $3T\le v'<B/20$, by the same lower test at $v'$ and the upper bound of TightSpeed, which puts its first attainment after $0.9T$. Therefore $v'<3T$.

We claim $t>0.40T$. If $t\le0.40T$, on the subsequent portion the excess above $B$ has coefficient $g+1$ with signed order $n$ until the next target. We force $v'\ge4T$ as follows. At the five clocks
$$
              t_j=\lfloor(0.41+0.008j)b\rfloor T/b,\qquad 0\le j\le4,
$$
use the successive pivots $B+jT$. Once attained, each pivot has a deficit of at most $Dn+o_n(n)$ to the end of this cell. Indeed the reversed deficit coefficient on an excursion below a pivot is fixed at the base after complementing the clock below $T$ and the position below the pivot. The deficit enters at $O_b(n)$ bounded by $D(n-1)+O_b(1)$, and AnyStride verifies the digit range by first crossing. The signed order at the first pivot is $n$ and at the other four is $n-1$.

After removing the time and position prefixes the coefficient is
$$
                  g+1+j-\lfloor(0.41+0.008j)b\rfloor
                                \ \in[0.04b,0.11b].
$$
A negative input recovers within two local steps by its signed digit. Apply [Interpolation, (3)](../comparison/Interpolation.md) with $\epsilon=\eta=0.001$, as in PositiveWraps, Section 2. The coefficient lies strictly within its endpoints and the target $T$ is attained within $0.004 T$ clocks. On the first step of this induction the larger signed order only adds a nonnegative multiple of $D$ to the lower rule on negative positions. If any target has already been reached use retention directly. Consequently $B+5T$ is attained and retention gives the contradiction.

Now TightSpeed up to $t<0.62T$ gives $v\ge(0.38-o_b(1))B$. If $v\ge0.62B$, subtract $\lfloor0.62b\rfloor T$ in position. FastBracket then forces the hit by $0.39T$, impossible. In particular
$$
                               0.37B\le v\le0.62B .                 \tag{4}
$$
Finally project this high cut onto the last cell of time $T$ before it, with the last nonnegative portion above $(l-2)B$. The order and phase are preserved after subtracting $(l-2)T$ in time and $(l-2)B$ in position, and the coefficient is $g+1$. The entry is at most $2b$ at the preceding cut or $O_b(n)$ at a fresh crossing, by FastBracket. An original late start cannot furnish this height without crossing the pivot. The position on the portion is below $B$ by (4) and retention. Thus it is precisely a witness at exponent $n-1$ with the stated polynomial allowance. This proves (3). $\square$

## 2. Forcing a whole interval of losses

In [FullFastIntervals](FullFastIntervals.md) call a pre-hold orbit retained if it has all three properties there at the chosen $h$. Use the notation $M=b^h$ and the exponents in its (1). For every digit $0.30b\le k\le0.31b$ let
$$
           I_k=\{n\in\mathbb Z:0.008M\le Dh+k+kM-Dn\le0.009M\}.
$$
For large $h$ the intervals are disjoint, contained in $[0.29M,0.32M]$ and have length $0.001M/D+O(1)$ each. There are at least $0.009b$ of them. On a retained orbit the trigger of Section 1 holds throughout each interval. In addition, at outer height $r$ in the same interval the proof of [NestedHolds, Sections 2–4](NestedHolds.md) applies to every tested physical hold whose preceding orbit is this one. In detail the first regularity required there is on this pre-hold orbit, and the large-digit interval is on its cyclic successor. They are precisely the first and third requirements of FullFastIntervals. That proof does not need regularity on any other orbit.

Suppose two permitted starts do not meet. In the upper quarter of **each** $I_k$ take one $r$ at which all listed early points of the terminal $C$ table merge. This is possible by [FastReduction, Section 3](FastReduction.md), using a cutoff in the interior of that quarter. At the fixed base the available length is a fixed fraction of $M$. We need no prescribed progression of $r$ here. The placement must admit a failure at that $r$.

For each tested block of this failure with a retained preceding orbit, take (3) of FastReduction, writing $P=b^r$, $Q=P/b$, $R=Q/b$. Subtract $(J+1)Q$ in position on the last nonnegative portion of the ordinary fast test; $J=g_i-a$ there on the pre-hold orbit. This portion has polynomial entry by [ShortFastPulse, (4)](ShortFastPulse.md) or the corresponding full-period estimate in FastReduction, Section 2. Its coefficient is $g_i+1$. Its endpoint at $Q$ or $Q-R$ is
$$
                    (b-J-1-o_b(b))Q,\qquad
                    J/b=\beta+o_b(1),\quad 1/2<\beta<0.584 ,
$$
where the subtracted error in the first formula lies between zero and $m_0=o_b(b)$. For $Q-R$ extend the ordinary trajectory by $R$ clocks. Retention and TightSpeed keep the added portion positive and below $P$ and change the final value by at most $O(Q)$. We have (2) with $n=r-1$, $B=Q$, $T=R$.

Consequently (3) applies at **each** successive $n=r-1,r-2,\ldots,\min I_k$ on this same orbit. In particular
$$
                     Z^f_{i,n-1}\ge\lfloor b/100\rfloor              \tag{5}
$$
on the whole lower half of $I_k$. The orbit can vary between physical tests. No prescribed digits of the smaller heights are needed once a single test is known. This distinguishes (5) from the lower bound only on the sparse programmed heights of FastReduction.

## 3. Summation and the period range

First suppose $G\le0.02K$. There is an eligible orbit by FullFastIntervals, Section 1. Choose this one orbit in part 1 of that theorem to obtain arbitrarily large $h$. The first physical interval $I_1$ of NestedHolds has at least $0.039K$ consecutive indices and the orbit before the hold advances by one. To avoid confusion with the intervals of exponents above, we use here the notation $[0.73K,0.77K]$ for that interval of block indices. It visits the chosen orbit on every failure.

It follows that (5) holds for this fixed orbit throughout the lower halves of **all** our exponent intervals. Their combined length is at least $10^{-6}M$ for large $h$. Hence
$$
                  \sum_{a\le M} Z^f_{i,a}\ \ge\
                           10^{-6} M\lfloor b/100\rfloor .
$$
The left side has upper mean at most $4u$. This forces $u\gg b$ with an absolute constant. For example $u\le10^{-10} b$ is excluded for sufficiently large bases.

Suppose instead $G>0.02K$. Use part 2 of FullFastIntervals. In the first physical interval of each failure take a string of at least $0.015 K$ consecutive indices, of length at most $G$. The pre-hold indices are consecutive and distinct. By Section 1 of that note at least a constant times $K/b^\gamma$ are eligible for an absolute $\gamma<1$. Only $O(\log b)$ are discarded. Thus there are at least $m_b$ distinct retained orbits for some $m_b\to\infty$ uniformly with $b$. For each $k$ and each order in the lower half of $I_k$ we have
$$
                     \sum_i Z^f_{i,n-1}\ge m_b\lfloor b/100\rfloor .
$$
This time the summed upper mean is at most $4\ell\le4b$. The same total length $10^{-6}M$ contradicts this for sufficiently large $b$. This proves (1). $\square$

The proof gives no uniform claim when both $G$ is bounded and $u$ is a positive fraction of $b$ above the bound. The [checks](verify_persistent_fast.py) cover the translated trajectories, the gain estimates at the two trigger edges, the projection and the size of the set of charged orders. The forward implication from meeting to a common label follows at every base by reduction modulo $m$. The zero label is treated separately in [AlignedZero](../../../zero_cycle/notes/AlignedZero.md).
