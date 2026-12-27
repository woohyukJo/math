# One two-sided digit comparison for the grid ranks

Digit sums with digits $-1,0,\ldots,b-2$ give a single recurrence, independent of the order, behind [GridTransport](../rivers/GridTransport.md). This lets us count **actual infinite trajectories** of a comparison in place of finite images on an increasing sequence of grids. Agreement here is at equal clocks. In the original digital river arbitrary step counts are allowed.

## 1. Statement

Use a sufficiently large $b$, $D=b-1$, and a nonzero stable cycle $\mathcal P$ modulo $D$. Give each integer $x$ its finite base-$b$ expansion in digits $-1,0,\ldots,b-2$, including negative integers, and write $\bar s(x)$ for the sum of these digits. For $b\ge3$ this expansion is unique up to leading zeros. Indeed with
$$
          B=b^n,\qquad a_n=(B-1)/D,\qquad T_n=B-a_n
$$
the interval of $n$ digits is exactly $[-a_n,T_n)$. Adding $a_n$ adds one to every digit and gives the ordinary representation in $[0,B)$. These intervals exhaust the integers. Thus $\bar s(x)=s_b(x+a_n)-n$ for all sufficiently large $n$.

Take $C,K,\mathcal D_{n,L},\mathcal V_{n,L},R_L,\sigma$ as in GridTransport. Take $L,L+1$ in its band $[1.05K,1.47K]$. Consider every solution from an arbitrary finite integer time and integer state of
$$
 X(t+1)=X(t)+\bar s(X(t))+C+L-\bar s(t),
 \qquad X(t)-t+C+L-1\equiv\sigma^t p\pmod D,\quad p\in\mathcal P.    \tag{1}
$$
There is no stop at zero. The congruence propagates because $\bar s(x)\equiv x\bmod D$. Negative powers are taken in the cycle. Let $N_L(p)$ denote the number of distinct tails, counting two trajectories as the same if they ever agree at a common clock. Put $N_L=\sum_p N_L(p)$.

**Theorem.** For every eventual residue $v$ of $b^n\bmod\ell$, where $\ell=|\mathcal P|$, the following bounds hold:
$$
 \boxed{\quad R_L(p)\le N_L(p)\le R_{L+1}(\sigma^v p),\qquad
                         R_L\le N_L\le R_{L+1} .\quad}              \tag{2}
$$
Here $R_L(p)$ uses the adjusted input phases of GridTransport, Section 3. In particular $N_L$ is finite and is nondecreasing with $L$ within the indicated range. When $R_L=R_{L+1}$ all the bounds in (2) are equalities. The $R_L$ distinct tails in the lower bound have representatives defined at **all** integer clocks.

For every fixed solution of (1), with $V=B/b$, write
$$
                    X(T_n)=2B-a_n+v_n .
$$
For each fixed $\delta>0$, all sufficiently large bases and then all sufficiently large orders give
$$
                \left|-v_n/V-(2K-L)\right|<\delta K .              \tag{3}
$$
The order cutoff for a given solution can depend on its initial time and value. We do not claim $X(t)/t$ converges.

## 2. Identifying successive orders on one trajectory

Use $S_n(y)=\lfloor y/B\rfloor+s_b(y\bmod B)$. Exactly
$$
           \bar s(y-a_n)=S_n(y)-n\qquad(-B\le y<(b-1)B).            \tag{4}
$$
Indeed the digit in place $n$ can be any integer from $-1$ through $b-2$ and the lower digits come from the ordinary remainder as before. Thus in the chart
$$
                     y(i)=a_n+X(i-a_n),\qquad 0\le i\le B ,
$$
equation (1) is the comparison of GridTransport with coefficient $C+L$ as long as each input is in (4). The grid computations of that note meet this requirement. Before the first release the state is above $-B$ by the estimates of [GridDescent](../rivers/GridDescent.md). On the entire interval one can also add $B$ to the state and use the two-removal estimate in GridTransport, Section 2. In that chart the initial remainder is at least $B/2$, the negative excursions after a removal are $O_b(n)$, and no third removal occurs.

Consider the following finite sets of states of (1) at the common-clock cuts:
$$
                          \mathcal X_n=2B-a_n+\mathcal V_{n,L}.
$$
For every sufficiently large $n$, the advance from $T_n$ to $T_{n+1}$ is a **bijection** from $\mathcal X_n$ onto $\mathcal X_{n+1}$. Indeed $a_{n+1}=B+a_n$, so these cuts are precisely $2B$ and $bB$ on the parent clock. The value $3B+v$ in GridTransport, (4), is $2B-a_n+v$ after translation. All such parent states occur, and all stay distinct up to the parent deadline. At the earlier cut the normalized phase in (1) is $\sigma^{a_n}$ times the input phase of the child computation. This proves the lower bounds in (2).

For clarity, these trajectories can be extended backwards indefinitely. Fix a sufficiently large cut $T_{n_0}$ and a state in $\mathcal X_{n_0}$. Follow its unique forward sequence through the bijections at successive cuts. At each $n$ choose a grid-comparison input in $\mathcal D_{n,L}$ producing that forward state. The resulting segment from $-a_n$ through $T_n$ must pass through the prescribed states at all earlier cuts $T_j$, $n_0\le j<n$. To check this for more than one preceding cut, at $-a_{n-1}$ use the grid projection (9) of GridDescent. If the input falls just outside an endpoint, replace it as there. The exact and replacement trajectories agree by $T_{n-1}$. In fact they agree **before** $-a_{n-2}$, by the near-endpoint agreement in Section 1 of GridDescent: the release or the fourth short cell used there takes fewer than $b^{n-2}$ clocks. The same argument at each lower order proves the claim.

For a fixed $j\ge n_0$ the possible states at $-a_j$ in these segments are in a fixed finite interval. Indeed (8)–(9) of GridDescent give the domain at order $j$ enlarged at the ends by $O_b(j)$, and the preceding endpoint replacement has already agreed by this clock. Choose successively a constant subsequence for the states at $-a_j$ as $j$ increases. Determinism gives compatible trajectories on the intervening intervals, hence a solution on all integer times with the chosen tail.

## 3. A bound for any finite start

Let $(t_0,X_0)$ be fixed in (1). At large $n$ its starting clock and height in the chart (4) are both between $V$ and $2V$, since $a_n=V+a_{n-1}$. Until clock $2V$ the state stays positive and
$$
                        V/2\le y(2V)=o_b(KV).                      \tag{5}
$$
In this estimate the upper limit in $n$ at each $b$ is taken first. Here is a proof with no grid entry condition.

Until reaching $B$, complementation below $B$ gives the decreasing-clock rule of [AnyStride](AnyStride.md) at coefficient $-C-L$ on the complement. Its initial value is at most $B-V$, hence the state remains at least $V-o_n(B)$, at least $V/2$ for large $n$ at this fixed base. To bound it above, consider successive levels $jV$ for $2\le j\le\lfloor K\rfloor$. If the next level is attained by $2V$, take the last nonnegative excess over $jV$ up to that attainment. It starts at $O_b(n)$ by the crossing bound. Put $W=V/b$. Remove from time the multiple of $W$ at or immediately below this start. Its prefix is $b+k$ in units of $W$ with $0\le k<b$. The remaining inputs before $2V$ allow exact digit subtraction, so the coefficient is $C+L+j-1-k$. The phase is preserved up to the allowed rotation.

If this coefficient is below the ordered upper threshold $a_0$, a crossing of the next level is impossible by the subcritical estimate of [GrowthEquivalence](GrowthEquivalence.md). Otherwise its excess over $a_0$ is at most $3K$, since $C-a_0=o(K)$. By [HarmonicBound, (3)](HarmonicBound.md) in the all-cycle form of [UniformHarmonic](UniformHarmonic.md), the required time from the new clock origin is at least $K W\Phi(3)/2$. Less than $W$ of that time is lost to rounding. Thus at most $O(b/K)$ such levels can be passed in $V$ clocks. Since $K\gg b/(\log b)^3$, this is $o(K)$, excluding attainment of $\lfloor K\rfloor V$ and justifying the positive chart. This proves (5).

From $2V$ remove its clock prefix, using coefficient $C+L-2$. The initial height is $o_b(KV)$ and at least $V/2$. By UniformHarmonic the first hit of $B$ occurs at a clock
$$
                       T=(2-L/K+o(1))KV .
$$
The coefficient is at least $C$, the normalized input parameter is $L/K+o(1)$, and $\Phi(x)=2-x$ here. The absolute time includes the $2V$ already used. The positive trajectory remains in the ordinary chart to the hit, also by the reverse bound. On the excess over $B$ the coefficient increases by one with the unheld signed convention of [HarmonicSteps](../rivers/HarmonicSteps.md). The remaining normalized parameter is $2(L/K-1)+o(1)$, bounded away from zero and one. Thus (4) of that note gives no second hit of a new level $2B$ and
$$
                       y(B)=2B-(2-L/K+o(1))KV.
$$
These estimates stay in (4), so the argument by first crossing applies throughout. This proves (3).

Consequently at the parent cut $2B$ every fixed solution is eventually at $3B+v_n$ with $v_n\in\mathcal D_{n,L+1}$. On the next cell its state becomes $5B+M_{n,L+1}(v_n)$, exactly as in GridTransport. For any fixed finite list of distinct tails all these images must be distinct at every sufficiently large $n$. Their adjusted phases in the child test at $L+1$ are
$$
                   \sigma^{a_n+T_n}p=\sigma^B p .
$$
Restrict $n$ to any eventual residue of $B$ to obtain the upper bounds of (2). They hold for the entire collection since they apply to every finite list. $\square$

## 4. Distinct paths arriving from the negative clocks

In fact $R_L$ counts exactly the distinct tails with an extension to the whole clock for which $X(-a_n)+a_n$ lies in the defining interval of $\mathcal D_{n,L}$ enlarged by $O_b(n)$ at both ends for arbitrarily large $n$. The backwards construction has this property at every large $n$. Conversely an input in this range can be replaced by one inside the interval without changing the state at $T_n$, by the same near-endpoint agreement. From that cut on the trajectory is among the $R_L$ tails.

For an integer $m$ indexing a grid endpoint in Section 1 of GridTransport and a phase $p\in\mathcal P$, there is exactly one solution on the entire integer clock with
$$
                    X(-a_n)=-a_n-m b^{n-1}+O_b(n)                  \tag{6}
$$
and normalized phase $p$ in (1). The notation in (6) describes the past. Several such paths can have the same future.

Indeed choose initial points $z=-mV+O(D)$ in the grid input interval at time $-a_n$, with phase $\sigma^{-a_n}p$ in the chart. By the grid point projection of GridDescent, Section 3, the corresponding state at $-a_{n-1}$ has translated position $-mV/b+O_b(n)$ and the required phase. By Section 1 there it agrees with the chosen trajectory at order $n-1$ by its fourth short cell, before $-a_{n-2}$. This gives eventual agreement on every fixed terminal half-line as the starting order increases. The resulting path has (6). Two paths satisfying (6) agree after the same comparison at arbitrarily early times, proving uniqueness.

At most $O(\ell/((\Xi+\Lambda)^2\log b))$ of the $R_L$ selected distinct tails can fail to be represented by paths (6). Apply the grid estimate of UniformGrid on the whole fixed interval at sufficiently large orders. Each grid output gives the state of its two-sided path by the preceding agreement. In particular for bounded periods at sufficiently large bases **all $R_L$ tails in the lower bound** have such representatives, since $\Xi+\Lambda$ is bounded below for bounded periods and the integer error tends to zero.

If two original rivers on the corresponding label are permanently separate at some drift, then throughout $1.44K\le L\le1.46K$ at least $\sqrt{N\min(N,\ell)}/30$ distinct tails of (1) are necessary, with $N$ as in GridTransport, (6). This follows from (2) and GridTransport, (8). For bounded periods these would include $\gg_\ell\sqrt K$ distinct tails of **one** normalized phase for some phase in each comparison, even among (6). A bound excluding that many on one of these comparisons is still missing.

The [integer checks](verify_centered_digits.py) cover both signs of the digit representation, the translations at consecutive orders and finite trajectories at the common cuts.
