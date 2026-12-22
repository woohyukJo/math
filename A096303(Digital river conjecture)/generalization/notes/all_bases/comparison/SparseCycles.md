# Two cycles with the same period and denominator can require different arguments

Write $b\ge2$, $D=b-1$, $M=b^2$, $F(x)=x+s_b(x)$. Fix a rational doubling cycle $\alpha_i$, and take any radix with $d_i=D\alpha_i$ integral. The comparison is
$$
 x_{i+1}=F(x_i)+1-\delta-s_b(i),\qquad x_i-i-\delta\equiv d_i\pmod D. \tag{1}
$$
A negative output ends a run.

**Theorem.** For every sufficiently large period $l$, put $r=2^l-1$. There are two reduced fractions of denominator $r$, both having exact doubling period $l$, with the following properties for **every sufficiently large** $b\equiv1\bmod r$. Use the same coefficient $\delta=0$ and the canonical input $x_0=d_0$ in both cases.

* For the first cycle, the path reaches every target $d b^n$, $1\le d\le D$, by the clock of that target, and never becomes negative.
* For the cycle of $1/r$, the path reaches $b^2$ before clock $b^2$ but never reaches $b^3$.

Both conclusions hold at every rotation of the respective cycle. If $l$ is chosen large first and then held fixed, this gives infinitely many radices for the same two cycles. It rules out extrapolating the coefficient-one comparison of [ShortCycles.md](ShortCycles.md) to arbitrary periods, even with a radix cutoff allowed to depend on the period. The obstruction concerns (1). It gives no disjoint pair of actual digital rivers.

## 1. The cycle of a single binary one

Its fractions in increasing order are $2^j/(2^l-1)$ for $0\le j<l$. The binary expansion is a repeating word with one 1. Thus the parameter $p$ in [CycleThreshold.md](CycleThreshold.md) is $1/l$. Let $V,J,\theta$ be as there. We first prove
$$
 \theta\le 72/l^2. \tag{2}
$$
On $[0,1]$, $V=1-1/l+N$ with $N(u)=l^{-1}\#\{j:\alpha_j\ge1-u\}$. The mean of $N$ is $1/l$ and
$$
 \int_0^1 N^2
 =\frac1{l^2}\sum_{i,j}\min(\alpha_i,\alpha_j)
 =\frac1{l^2}\sum_{j=0}^{l-1}(2(l-1-j)+1)\frac{2^j}{2^l-1}
 \le\frac6{l^2}.
$$
For the last estimate sum $(2k+1)2^{-k}$ for $k\ge0$. Since $V\ge1/2$, the identity for $J(0)-1$ in the threshold note gives $J(0)-1\le12/l^2$. The lower slope bound $1/6$ on the decrease of $J$ proves (2).

In the next sections $l$ is sufficiently large and fixed, then $b$ tends to infinity. Errors $o(1)$ are uniform over the rotations and may depend on $l$. We prove a stronger bounded comparison. With $\delta\ge-b/l^2$, allow the upper inequality in (1) and arbitrary entries of size at most $100D$. Then the peak is below $b^3$ and the value, when present, returns to at most $100D$ at every multiple of $M$. This includes the canonical input at $\delta=0$.

## 2. Two consecutive units blocks

At local time $t$ and effective cost $A$, write
$$
 x=t+A+d_i+Dn,\qquad Z=t+A-n.
$$
The lower scalar comparison for $Z$ is the equality walk of the threshold note. When proving an upper bound on $n$, one may replace the initial count by a larger one and the effective cost by a smaller one. This follows immediately from the one-step inequality
$$
 n'\le n+\epsilon_i-\left\lfloor\frac{t+A-n+d_i}{b}\right\rfloor,\qquad
 \epsilon_i=\lfloor2\alpha_i\rfloor .
$$
The same rule holds for a nonnegative excess over a spatial pivot that is a multiple of $M$, by digit subadditivity and the corresponding shift of the cost.

We claim that any two successive units blocks with costs in $[-b/l^2,2b]$ increasing by one, begun with a fresh entry at most $100D$, stay below $M$. Partial first blocks and restarts are allowed. Use the comparison cost $-\lceil b/l^2\rceil$ at the first block and initial count at most 110. At scaled time $\tau=t/b$ this gives a scalar start at least $\tau-1/l^2-o(1)$ in scaled units. The two useful speed bounds are
$$
 V(z)\ge3/l\quad(-3/l\le z\le0),\qquad
 V(z)\ge1-1/l\quad(z\ge0).
$$
Indeed at least four fractions exceed $3/l$ for large $l$. The passage-time proof in Section 3 of the threshold note extends to $[-3/l,0]$ here because the mean increment is positive. The individual increments are nonnegative there because the single high phase has $\alpha>1/2$ and all other phases have $\epsilon_i=0$. The bounded discrepancy between a partial periodic sum and its mean costs $O_l(1)$ steps at each of the finitely many pieces.

In the first block the time spent with negative scalar is at most $1/(3l)+o(1)$ in scaled units. Afterwards the count gains at most $1/l+o(1)$ in units of $b$ over any remaining segment. Hence $n/b\le 4/(3l)+o(1)$ throughout. At the next start the count has increased by just one at the seam, and the scalar is at least $-2/l$ in scaled units. Thus at most $2/3+o(1)$ of the second block is spent below zero in the scalar comparison, and
$$
 n/b\le 4/(3l)+2/3+1/l+o(1)< 3/4
$$
for large $l$. These bounds give $x<M$ in both blocks. They apply to any final portion after a restart as well.

## 3. A short group that drops one spatial level

Suppose the costs of successive units blocks increase by one and lie in
$$
 (1-1/(100l))b\le A\le2b.
$$
From any initial value at most $M+100D$, the state returns to the small ceiling $100D$ within at most $S_l=O(\log l)$ full blocks, with an absolute implied constant. Later restarts at most $100D$ are allowed. Once a small entry is made, the small upper comparison in the threshold note suffices, since the costs exceed $\theta b+2000l^4$ for large $b$.

Here is the proof for the original uninterrupted run. In the first block the count $n$ stays below $b+110$. At $x<M$ this is immediate and an upward crossing adds at most two units of count. For $x\ge M$ and $n\le b+110$ we have $Z/b\ge-1/(100l)-o(1)$. The ordinary scalar increment is then nonnegative, since the high phase has $\alpha>1/2$. The extra digit floor $\lfloor x/M\rfloor\ge1$ gives $Z'\ge Z+1$, hence the count cannot increase there. This proves the bound up to the first seam. In any later block the same estimate holds whenever the initial count is below $b+110$.

During the last fifth of the first block $Z/b\ge0.78$ for large $b$. At least two fractions exceed $1/4$, so $V(0.78)\ge1+1/l$. The count therefore drops by at least $b/(5l)-O_l(1)$ over this part. At the next block start $Z/b\ge1/(10l)$.

Set $z_0=1/(10l)$. By (2), for large $l$ we have $\theta\le z_0/2$. For $z_0\le z\le1/2$,
$$
 J(z)\le1-z/12.
$$
Increasing the final integral endpoint $1+z$ by $z/24$ keeps the passage time strictly below 1 since $V\ge1$ on the added interval. The uniform passage-time estimate then gives a next block start at least $(1+1/30)z$ in scaled units, allowing for integer rounding. The scalar at block starts reaches $b/2$ in $O(\log l)$ blocks. From that point it gains at least $b/60$ at each seam, by monotonicity of the scalar block increment. Within another absolute number of blocks the count would be below $-b$, impossible for a nonnegative state. This proves the asserted return, with a peak below $2M$ by the count bound in the first block and decreasing block-start counts thereafter.

## 4. The whole clock

On a block of length $M$ a high digit prefix only increases the cost and rotates the cycle. It suffices to work at $i=qb+t$, $0\le q<b$. The [single-block bound](CycleThreshold.md) applies if $\delta\ge\theta b+2000l^4$. Otherwise, for sufficiently large $b$,
$$
 -b/l^2\le\delta\le73b/l^2 .
$$
Put $R=\lceil100 b/l^2\rceil$. As in [ThresholdBand.md](ThresholdBand.md), on an excursion above $rM$ the shifted effective cost is $\delta+q-r$ and every crossing injects at most $3D$.

In the first $2R$ units blocks advance the pivot by one level per pair, using Section 2. At the end the cost for the excess over $RM$ is at least $99b/l^2$, so (2) and the single-block return of the threshold note keep all endpoint excesses at most $100D$. In the last $S_l R$ blocks lower the pivot by one level per $S_l$ blocks. Indeed the effective cost there is at least
$$
 b-b/l^2-(S_l+1)R\ \ge\ b-b/(100l)
$$
for large $l$ and then large $b$, because $S_l=O(\log l)$. There is room for both parts and Section 3 applies throughout the final descent. All the effective costs are at most $2b$. These arguments allow first entries at any clock. We have returned to $100D$ with peak below $(R+2)M<b^3$, as claimed.

For every fixed $l$ the first threshold theorem also applies for large enough $b$ at $\delta=0$ from the canonical input $d_0$. Hence a hit of $M$ before clock $M$ is guaranteed while a hit of $b^3$ is impossible. In particular the path must eventually become negative. Otherwise the established peak would contradict a sufficiently long string of clocks of arbitrarily high digit sum. For example, on $[b^n-b^4,b^n)$ the clock digit sum is at least $D(n-4)$ and the state digit sum at most $3D$.

## 5. A second cycle with the same denominator

Let $r=2^l-1$. The binary words of length $l$, with the all-one word excluded, correspond to $k/r$ for $0\le k<r$ by periodic repetition. For any fixed discrepancy tolerance, all but $O(2^{(1-\kappa)l})$ words have empirical distribution on the unit circle within that tolerance over one period, for some $\kappa>0$. To see this use the disjoint-word estimate in [TypicalCycles.md](TypicalCycles.md), Section 3, on a fixed dyadic partition of resolution $j$. Omit the last $j-1$ starts when counting words of length $j$ so that no bits wrap around, then restore those starts at cost $O(j/l)$ in frequency. Approximation by the partition gives the assertion for all intervals.

There are more reduced points than exceptions for all large $l$. In fact for each $\varepsilon>0$ one has $\varphi(r)\ge c_\varepsilon r^{1-\varepsilon}$ by the product formula. In $r/\varphi(r)$ use $(1-1/p)^{-1}\le p^\varepsilon$ except at finitely many primes. Take $\varepsilon<\kappa$. Choose a reduced point with one-period discrepancy below half the deterministic tolerance of the typical-cycle theorem. The period is exactly $l$ because $2^j-1<r$ at $0<j<l$. Each interval of at most $b$ consecutive clocks has discrepancy normalized by $b$ at most the one-period tolerance plus $l/b$. This verifies the typical-cycle theorem for all sufficiently large radices with $r\mid b-1$.

At $\delta=0$ it gives every asserted upper passage on the first cycle. If any negative value occurred, the finitely many earlier values could not cover arbitrarily large targets. This proves the contrasting behavior under the same radix, coefficient, period and reduced denominator. $\square$
