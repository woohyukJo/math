# A finite procedure for the fastest critical speed

Use the upper comparison, bases, strides and phase conventions of [GrowthEquivalence](GrowthEquivalence.md). Write $a$ for its computable threshold. Let $V$ be its fastest critical speed, measured per unit of clock.

**Theorem.** The integer $v$ in $V=b^v$ is computable from the comparison data. Positive evidence is a repeated segment from GrowthEquivalence. To exclude a speed we use one finite check at that speed and a previously established exclusion at the next faster speed. The latter comparison allows a slightly larger initial floor. This is what permits induction as the floor grows.

## 1. The tests

For a proposed integer $j$ let
$$
 L=b^h,\qquad B=b^{h-j},\qquad H_j(h)=\lceil b^j(h+1)^{16}\rceil,\qquad
 \Delta_h=h^{20}.
$$
Use only sufficiently large $h$ relative to the fixed $j$. Let $A_j(h)$ mean that **no** admissible path starting at a clock in $[0,B]$ at height at most $H_j(h)$ reaches $L-\Delta_h$ by clock $B$. This is decidable by a finite calculation since the states before the hit are bounded. It allows every initial phase in the prescribed set.

We have
$$
 V<b^j\quad\Longleftrightarrow\quad
 A_j(h)\text{ holds for all sufficiently large }h . \tag{1}
$$
Indeed infinitely many failures give a record limit from zero on the scale $B$ attaining at least $b^j$ by time 1. Conversely a repeated path of speed $V\ge b^j$ starts at a fixed clock with a fixed height and reaches at least $V B-O(1)$ at clock $B$ for large $h$, since $q\mid B$. Here we use attainment by repetition from GrowthEquivalence, including the equality case.

## 2. An effective induction step

We prove for all $h$ above a computable cutoff depending on $j$,
$$
 A_{j+1}(h-1)\ \land\ A_j(h-1)\quad\Longrightarrow\quad A_j(h). \tag{2}
$$
Let $P=L/b$, $T=B/b$ and divide the large interval into $b$ pieces of length $T$. By the faster test,
$$
 x<P-\Delta_{h-1}\qquad(0\le t\le T/b),
$$
since the faster test at spatial exponent $h-1$ uses precisely clock length $T/b$ and $H_{j+1}(h-1)\ge H_j(h)$ eventually. The inequality concerns the times present on the path, and a later first entry will have an even larger gap from $P$.

Here are the bounds used in every piece. Write
$$
 I=Dh+|a|+q+2,\qquad
 d=\max(r_0,\lceil\log_b I\rceil),\qquad
 J=b^{13d},\qquad R=2b^{6d},
$$
where $r_0$ is a successful bounded-test depth for $c=a$ in [FiniteBounds](../common/FiniteBounds.md). At any pivot $kP$ with $1\le k<b$ a crossing from below enters the excess at most at $I$, and every gain up to the crossing is at most $I$. On $[kT,(k+1)T)$ a nonnegative excess over $kP$ uses upper coefficient $a$ on the local clock, by subadditivity and the equality of the prefix digit sums. On $[T/b,T)$ the excess over $P$ also uses this coefficient after removing the clock prefix $T/b$, since $s(T/b+u)=1+s(u)$ until $T$. The translations preserve the allowed phase data for all the chosen powers.

Require
$$
 \begin{gathered}
 H_j(h)+2\Delta_h+R < P/2,\qquad
 R+I\le H_j(h-1),\qquad
 \Delta_{h-1}>2 I(J+1). \tag{3}
 \end{gathered}
$$
A starting gap at least $\Delta_{h-1}$ delays every entry to the local excess until after clock $J$, so the late-entry result of FiniteBounds bounds this excess by $R$. In the first piece we conclude $x\le P+R$ throughout. In the second piece, $[T,2T]$, the initial excess over $P$ is at most $R$ when present and all later fresh entries are at most $I$. The test $A_j(h-1)$ now gives
$$
 x<2P-\Delta_{h-1}\qquad(T\le t\le2T).
$$
In each remaining piece, starting at $kT$ for $2\le k\le b-1$, the gap at $kP$ again delays the excess, giving $x\le kP+R$ and restoring a sufficient gap at $(k+1)P$. An original entry in the middle of any of these pieces is below the pivot by more than $\Delta_{h-1}$. Since $b\ge3$ at least one remaining piece is available. The resulting peak is below $L-\Delta_h$, proving (2).

All size conditions are effective. Take $h-j-2\ge s_0$ for the clock shifts. In (3) use $b^d\le b^{r_0}+bI$ and replace ceilings above by adding one. The second and third comparisons then hold by eventual domination of polynomials of strictly smaller degree, using $b^j h^{16}$ as the lower bound on $H_j(h-1)$. The first follows by comparing an explicit polynomial to $b^{h-1}$, for instance bounding its coefficients by their absolute values and checking when its growth ratio is below $b$. The inequality on the faster floor follows from $b h^{16}\ge(h+1)^{16}$ for large $h$.

## 3. A starting speed for the downward induction

For completeness we give an effective uniform upper cutoff directly. Let $w(y)=2^{-s(y)}$, $W=\sum_{i=0}^D2^{-i}$. Choose an integer $K$ with
$$
 \sum_{k>K}\frac{2Dk}{W^k}<1/4 .
$$
The series is a differentiated geometric series. By [LinearComparison, Section 1](LinearComparison.md), within $[0,b^{h-1})$ the points $y$ satisfying
$$
 s(x)\le s(y)+DK+(y-x)/2\qquad(0\le x<y)
$$
carry at least $3W^{h-1}/4$ weight. The weight of levels up to $H_j(h)$ is at most $H_j(h)+1\le W^{h-1}/4$ for effectively large $h$. A hit in $A_j(h)$ would pass all later levels below $b^{h-1}$. Each step at $t$ passes good levels of weight at most
$$
 2^{DK+a}w(t)\sum_{l\ge1}2^{-l/2}<3\cdot2^{DK+a}w(t),
$$
using the previous inequality with $l=y-x$. The total weight of possible input clocks is at most $W^{h-j}$. Choose $j_{\rm top}$ with
$$
 W^{j_{\rm top}-1}>6\cdot 2^{DK+a}.
$$
At this $j$ the available charge is insufficient. This gives $A_{j_{\rm top}}(h)$ for every $h$ above a computable cutoff.

## 4. Termination

For any fixed $j<j_{\rm top}$ with an established tail of true tests at $j+1$, one true $A_j(h)$ beyond both cutoffs proves the whole tail at $j$ by (2). Search for such a true test while also enumerating the finite repetition certificates of [GrowthEquivalence, Section 7](GrowthEquivalence.md) with speed at least $b^j$. By (1) and the repeated path theorem exactly one search succeeds. In the first case descend to $j-1$. In the second case stop. Since $V=b^v$ with $v\in\mathbb Z$, the first stop is at $j=v$. $\square$

This procedure is for the comparison allowing decreases consistent with (1) of GrowthEquivalence. It supplies neither a practical bound on the sizes searched nor the fastest speed at the first growing coefficient of the exact recurrence.
