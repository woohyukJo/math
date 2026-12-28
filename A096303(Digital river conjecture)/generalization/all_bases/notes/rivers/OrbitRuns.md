# Two step sizes on one rotation orbit before a fast meeting interval

**Status.** Conditional hand proof at a fixed base. The output here is a bound by the period on the number of meeting classes. A different step would be needed to identify the remaining corrected phases.

Fix $b\ge128$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Under $T_e=F+e$ with $e\ge0$, take a nonzero doubling label $\mathcal R$ of $x+e\bmod m$ of period $\ell$. Let $\sigma$ denote doubling on the stable lift of $-\mathcal R$ modulo $D$ (the representatives divisible by $2^\alpha$). Write $\ell=Gu$ with $G$ dividing a power of $b$ and $(u,b)=1$. Its $\sigma^G$-orbits $\mathcal P_i$ have size $u$.

Use [HalfRows](HalfRows.md) with its coefficient $A$, number of cells $N$ and left width $JQ$, where
$$
 P=b^h,\qquad Q=P/b,\qquad H=Dh,\qquad d=P-H-A .
$$
One may take $J=\lfloor b/2\rfloor+1$ or use a larger width proved there. For each orbit take the exact finite-peak threshold $c_i$ of [ExactFloor](../comparison/ExactFloor.md) and the first speed-$b$ coefficient $g_i$ of [FastLines](../comparison/FastLines.md). Set
$$
               C=\lceil b/3\rceil,\qquad
        B_i=b-A+c_i-2,\qquad W_i=J-B_i .                          \tag{1}
$$

## 1. Statement

Assume on all the orbits that
$$
                   0\le B_i<J,\qquad g_i-c_i\ge3 .                 \tag{2}
$$
For example this holds for $c_i\le0$ throughout the lift. The bound $g_i\ge6$ follows from [PhaseCharge](../comparison/PhaseCharge.md). For the lower bound on $B_i$ use $c_i\ge1-\lceil3b/8\rceil$, and $b-A-\lceil3b/8\rceil-1\ge0$ by the formulas of HalfRows or its finite certificate. Its value can be zero at the small end. For $b\ge4096$ with the larger $J$ from (7) there, the width here is $W_i=G_0-c_i-E+1$, where $G_0$ denotes the speed lower bound called $G$ there.

Mark $p\in\mathcal P_i$ if $c_i<C$ and arbitrarily large clock-zero inputs of parameter $p$ fail to continue forever at speed one in
$$
        x(t+1)=F(x(t))+c_i-s(t),\qquad
               x(t)-t+c_i-1\equiv2^t p\pmod D .                    \tag{3}
$$
A negative output counts as failure. Use $\mathcal B_i$ for this set. If the unit line occurs at $c_i$, a stabilized miss of tag $p$ excludes a mark, by [LaunchRectangles, Section 2](LaunchRectangles.md). If the line is absent at $c_i<C$, one must allow the whole orbit.

For every residue $Q_0$ attained infinitely often by $Q\bmod\ell$, let $\rho=\sigma^{Q_0}$. It generates the rotations within each $\mathcal P_i$.

**Theorem.** If more than $\ell$ permanent meeting classes occur on the label at even one drift, then for **every** such $Q_0$ there are an orbit $i$ and a phase $\pi\in\mathcal P_i$ such that
$$
    \boxed{\quad \rho^z\pi\in\mathcal B_i
       \quad \text{for all } z\in
         \{-bB_i,-b(B_i-1),\ldots,-b,0\}\ \cup\ [0,W_i-1] .\quad} \tag{4}
$$
The interval denotes integers. The first set is just $\{0\}$ at $B_i=0$. There are $J$ tests counting both runs and their common origin only once, before reduction modulo $u$. These tests use simultaneous launches satisfying
$$
                         Q/b^2<x(0)<(C-c_i)Q                      \tag{5}
$$
at arbitrarily high orders. On the first run, every consecutive pair of launches $z,z'$ in chronological order is related by the **same** ordinary rule (3) with
$$
                              z'=x_z(P)-Q,                         \tag{6}
$$
where $x_z(0)=z$. The second run has the identical relation with $Q$ in place of $P$ inside the argument. The two runs use the same actual trajectory.

In particular failure requires at least
$$
                \min\{u,\max(B_i+1,W_i)\}
$$
marked phases on one orbit, since $(b,u)=1$. If $u\le\lceil(J+1)/2\rceil$, a single unmarked phase on **each** orbit proves the period bound for all drifts. This includes $u\le b/4$. Also $u\le b/4$ whenever $4\mid D$, or when $D$ is odd and has two different prime divisors. In the latter case $u$ is odd, divides the order of the full unit group modulo $D$, and the latter is divisible by four. With $4\mid D$ simply use $u\le m$. Neither condition concerns the distribution of primes.

Unlike [LaunchRectangles](LaunchRectangles.md), the theorem does not require a strict digit-weight inequality involving $C-c_i$. The common upper coefficient $C$ is supplied by [ThirdPassage](../comparison/ThirdPassage.md). We use it only to bound the large launch in (5) and to handle one endpoint.

## 2. A placement with consecutive decreasing coefficients

We may include an arbitrary fixed polynomial enlargement $O_b(h^2)$ of the **left** width $JQ$ in HalfRows. Indeed the weighted exclusion has strict slack, and the exact alternative of Section 2 there uses the bounded-lead projection from a polynomial floor in FastBand. Subsequent cells use the original allowances. The right width $\epsilon_b P$ stays unchanged.

Let $V$ be the repunit of length $d-e$, positive at large $h$, and put
$$
                              Y=V b P^2 .
$$
Immediately after $Y$ the drift is $d$ on offsets through the width $bP^2$. Thus the identifications of HalfRows are actual visits at drift $e$. They fit in that width since $N<b$ and each step there is $P+O_b(h)$. Immediately **before** $Y$ the last $D$ blocks of width $P^2$ have successive coefficients from $A$ down to $A-D+1$, in the convention that coefficient $a$ means drift $P-H-a$. Indeed $s(Vb-l)=s(V)+D-l$ for $1\le l\le D$.

At the left edge of any final group of $l\le D$ blocks, the entering offset from any fixed earlier trajectory is at most $P+O_b(h)$. The previous prefix ends one unit lower since $Vb-l$ has a nonzero final digit. Its low part has at most $2h$ digits. A more distant prefix cannot jump across a whole block, since even the global step bound up to $Y$ is $O_b(P)$. All phases are stable by this stage. One may also take all external drifts $0\le e\le P/3$ and starts below $P^2$ simultaneously, using the placement separately for each drift. The number of preceding steps tends uniformly to infinity.

Call a first offset at $Y$ covered if it fits the enlarged HalfRows test at row zero or one. Thus an uncovered offset is above $\epsilon_bP$ and below $P-JQ-h^2$, decreasing $\epsilon_b$ if needed. We fix an uncovered path. Its last input before $Y$ belongs to the final $P^2$ block. The index $i$ used from now on is determined by the orbit of its final depth phase, as made precise below. Look back exactly $B_i+1$ blocks. Their coefficients are
$$
                       c_i-j,\qquad j=0,\ldots,B_i ,
$$
since $c_i-B_i=A-D+1$. This many blocks are available because $c_i\le C<A$.

Use a **single** clock across these blocks, from zero to $(B_i+1)P$. The position relative to their common start is $(t+1)P-1-w$. On a nonnegative depth below $P$ the tentative rule is $F(w)+c_i-s(t)$, on a negative depth it is $w+H+c_i-s(t+1)-s(-1-w)$. Hold the clock and subtract $P$ if the tentative value is at least $P$. These are the actual steps since the local drift at the group origin is $P-H-c_i$ and the consecutive prefixes add. Negative depths have magnitude $O_b(h)$ by the reversed estimate [AnyStride](../comparison/AnyStride.md), using the clock complemented in $h+1$ digits. This includes the negative part of the entrance. Every reset and sign change enters at size $O_b(h)$. The last input at clock $(B_i+1)P-1$ cannot be negative on an uncovered path, since that would already put it above $Y$ at small offset. Hence the terminal depth satisfies
$$
                      JQ+h^2-1<w_{\rm end}<P-\epsilon_bP .         \tag{7}
$$
The terminal phase $w_{\rm end}-(B_i+1)P+c_i-1$ modulo $D$ equals the negative of the shifted physical phase at this position. This follows also from the drift and digit sum of $Y$. In particular the choice of $i$ is independent of the group length. Without a hold a normalized depth phase is constant and at each hold it doubles. All translations below use multiples of $Q$ in time and preserve the minimal orbit for large $h$.

## 3. Necessity of the long run

We use two estimates of LaunchRectangles, Section 2, on orbit $i$. Their proofs use only the individual bound $g_i-c_i\ge3$, the lower coefficient bound and the higher slope estimates of WeightedBridge. From any nonnegative entry of height at most $Q/b^2$ present at $d'Q$ in (3), $2\le d'\le b$, one has
$$
                     x(d'Q)\le Q+O_b(h)
                       \quad\text{or}\quad x(d'Q)\ge d'Q-h^4 .      \tag{8}
$$
Also any successful ordinary launch of arbitrary size at zero has the second bound, uniformly at sufficiently high orders. For $d'=b$ use the successful-start estimate at the next power with multiplier one.

There is no hold at all in the chosen group on an uncovered path. Otherwise consider the last hold, in block $j$ at a clock $jP+t$, $0\le t<P$. Use the last nonnegative excess over $jQ$ from this reset through the end of the block, unless the excess ends negative. Its entry is $O_b(h)$ by the reset or the crossing. Subtract $jP$ from the global clock and $jQ$ in position. The coefficient is exactly $c_i$ on this portion, since the matching digit costs cancel up to the last input and until a hold. The parameter belongs to $\mathcal P_i$ since there are no further holds.

By (8) at $d'=b$ we obtain terminal depth at most $(j+1)Q+O_b(h)$ or at least $jQ+P-h^4$. A negative final excess gives the former immediately. For $j>0$ the latter is impossible without a hold. For $j=0$ it contradicts (7) if this is the final block. Otherwise such a high depth forces a hold in block one. Indeed, from that depth remove the spatial prefix $(C-c_i+1)Q$ at the start of block one and use ThirdPassage on the excess at $C$ up to the remaining simple multiple of $Q$. The removed prefix is below $P$ and its distance from $P$ is at least $Q$, by (1) and $C<A$.

The small bound propagates through every later block by the same argument. At the next start the excess over its new pivot is at most $O_b(h)$, or a later crossing begins at that size. Eventually $w_{\rm end}\le(B_i+1)Q+O_b(h)$, contradicting (7). This proves absence of holds. Repeating the argument from the start of **any** block shows that for $0\le j\le B_i$,
$$
                   z_j=w(jP)-jQ>Q/b^2 .
$$
The excess cannot lose sign before that block ends, since this gives the same small-entry argument after a crossing, or an immediate small bound. The ordinary trajectory from $z_j$ agrees through $P$ and is unsuccessful by the high alternative just excluded. Its next launch, when present, is $z_{j+1}=x_{z_j}(P)-Q$.

## 4. The last block at the finer spacing

Put $B=B_i$, $W=W_i$. On this block inspect also
$$
                   y_k=w(BP+kQ)-(B+k)Q,\qquad 0\le k<W .
$$
At $k=0$ this agrees with $z_B$. The two prefixes again have equal digit sums since $B+k<J<b$. From the last nonnegative portion above this pivot the remaining ordinary deadline is $(b-k)Q$. The small bound of (8) would give $w_{\rm end}\le(B+k+1)Q+O_b(h)$, impossible by (7). The high bound would give $w_{\rm end}\ge BQ+P-h^4$, also impossible. Thus $y_k>Q/b^2$, the excess keeps its sign through the terminal time, and the corresponding launch is unsuccessful. Consecutive inputs satisfy $y_{k+1}=x_{y_k}(Q)-Q$.

On either run, a launch of height at least $(C-c_i)Q$ can use a spatial prefix raised by $C-c_i$ digits in units of $Q$. If this pivot is already at or above $P$, the proposed height is impossible. Otherwise ThirdPassage at $C$ forces a hold by the end of the block. The remaining time is at least the remaining spatial target, and the phase restriction is not needed for this lower result. This proves the upper bound in (5).

Finally, let $\pi$ be the normalized phase at the common launch. Each first-run move advances the phase by $\sigma^P$, each second-run move by $\sigma^Q$. Since $P=bQ$ this gives (4). If more than $\ell$ pairwise disjoint paths occur, every sufficiently high placement has an uncovered path by HalfRows. Fix $Q_0$, then take an unbounded subsequence with common $i,\pi$. The nonzero lower bound in (5) gives arbitrarily large failures for each indicated phase. This proves the theorem. $\square$

The [checks](verify_orbit_runs.py) verify the pivot translations, the width inequalities, both phase increments and the count of the necessary marks. No claim of success for an arbitrary positive-lead tag is used.
