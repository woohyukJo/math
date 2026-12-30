# Last passage times and a critical coefficient

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and any positive integer stride $q$. Use a nonnegative integer clock $t$, increasing by $q$, and nonnegative integer states. Choose one of the two rules
$$
 x'=F(x)+a-s(t),\qquad \text{or}\qquad x'\le F(x)+a-s(t) . \tag{1}
$$
Keep this choice throughout. One may consider all phases or impose the following restriction. Let $m$ be the odd part of $D$ and choose a fixed nonempty union $\mathcal R$ of cycles of doubling modulo $m$. Require
$$
 x-t+a-q\bmod m\in\mathcal R
$$
at every state. For the equality rule this residue doubles on each step. In the inequality rule the displayed membership is a separate requirement.

We show that a limit of running maxima has a strong constraint at every level with a finite base-$b$ expansion. It leads to a classification of the fastest growth at the first coefficient admitting nonzero growth on the scale of the clock. The results apply separately to the two choices in (1). They do not assert equality of the resulting critical coefficients.

## 1. The scaling convention

Take $P=b^h\to\infty$ and finite paths of (1) on clocks between 0 and $A P$ for some fixed $A>0$. The starting and ending clocks can vary, including the starting residue modulo $q$. Assume $x_{\rm start}=O(P)$. Plot the running maximum divided by $P$ against $t/P$, with linear interpolation and constant extension before and after the path. Call any subsequential uniform limit $f$ a **record limit**.

Such subsequences exist. Indeed by [LinearComparison](LinearComparison.md) all states are $O(P)$ and the increase in the running maximum over any $n\ge1$ steps is at most
$$
 O\big(n(1+\log(2+P/n))\big)
$$
by its estimate (3) starting at the beginning of the segment. Thus the same compactness argument as in [LimitPaths](LimitPaths.md) applies. The limit is continuous and nondecreasing. For the exact rule the unmodified paths have the same limits: the complement argument of Section 1 of LimitPaths bounds any decrease by $o(P)$ uniformly, also with an arbitrary initial clock.

Let $\mathcal C$ consist of the integer coefficients $a$ admitting a record limit with $f(0)=0$ and $f(A)>0$ for some $A$. Equivalently, on an unbounded sequence of scales one can start at $o(P)$ and reach at least $\epsilon P$ by clock $O(P)$ for a fixed $\epsilon>0$.

**Lemma.** The set $\mathcal C$ has a least member $a_*$. All sufficiently large integers are in $\mathcal C$.

**Proof.** At large coefficient take clock zero and an initial state in $[0,m)$ of the required label, or zero without a restriction. The recovery lemma in [AnyStride](AnyStride.md), Section 2, shows that the exact rule stays nonnegative and reaches at least $t-O(\log(2+t))$. It also qualifies for the inequality rule.

At sufficiently negative coefficients we show that the peak from any initial bound $H\ge1$ is at most $3bH$, on any clock interval. We even allow restarts up to $H$ and omit phase conditions. It is enough to prove this at one coefficient $a\le0$ since the unrestricted inequality is monotone in the coefficient.

For integer $H$ large let $P=b^k$ be the least power at least $2H$, $B=Dk+1$, $L=b^{\lceil3\log_b B\rceil}$. Use induction on $H$. The inequalities below hold above a fixed threshold $H_0(b,q)$ independent of $a\le0$. In particular $B<H$, $3bB\le bH$, and
$$
 H+(L+1)Dk<P .
$$
Thus no path can reach $P$ during $0\le t<L$. Divide the subsequent clock into blocks $jL\le t<(j+1)L$, $j\ge1$. The excess $z=x-P$ when nonnegative has upper coefficient $a+1-s(j)\le a$ on the local clock, by subadditivity. A crossing into it has height at most $B$, using $F(P-1)=P-1+Dk$ as the maximum below $P$.

On each block the induction hypothesis gives peak $3bB$ for this excess provided the block starts with excess at most $B$ or none. In the last $\lceil 3bB\rceil+2$ steps the local clock costs are at least $D\log_b L-D\log_b B-O_{b,q}(1)$ by complementation. This exceeds every digit sum up to $3bB$ for large $B$. Hence every complete block returns the excess to at most $B$ or ends it, even with new entries. If the original path begins inside a block, it starts below $P$. Entries on a step going to the next block are covered by the same crossing bound. We conclude $x\le P+3bB\le3bH$. For $H\le H_0$ choose $a$ sufficiently negative that $F(x)+a\le x$ up to $H_0$. This starts the induction and proves the lemma. $\square$

The definition of $\mathcal C$ is a growth condition at finite horizons. It does not require that any one path survive indefinitely.

For unit stride and $b\ge3$, [the Lean proof](../../lean/Classification/General/NegativeFloor.lean) uses a different first block. Let $L=b^r$ be the least power at least $H$ for $H>0$. By the [fixed-coefficient bound](../../lean/Classification/General/LinearComparison.lean) at zero, an initial block of length $L$ has peak at most $2C_bL$. Choose fixed $c$ with $b^c>2C_b$ and pivot $P=b^{r+c}$. The remaining blocks have local excess coefficient at most $a$ as above. The induction now gives a bound $(b^{c+1}+1)H$ for all sufficiently negative $a$, with no logarithmic choice of the first block.

## 2. A rule for every finite digit string

For a nonnegative number $y\in\mathbb Z[1/b]$ put
$$
 S(y)=s(b^k y)
$$
for any $k\ge0$ making the argument integral. This is independent of the padding by zeros. For $f(0)\le y<f(A)$ let
$$
 g(y)=\max\{t:f(t)=y\}.
$$
Then $g$ is strictly increasing and right-continuous on its domain. The maximum is taken so that a horizontal segment is assigned its **right** endpoint.

**Last passage theorem.** For every $y\in\mathbb Z[1/b]$ in that domain,
$$
 g(y)\in\mathbb Z[1/b],\qquad
 c(y):=a+S(y)-S(g(y))\in\mathcal C . \tag{2}
$$
In particular $S(g(y))\le S(y)+a-a_*$. Moreover for some right neighborhood of $g(y)$ we have
$$
 f(t)-y\le C_{b,q}(1+\max(0,c(y)))(t-g(y)). \tag{3}
$$
The size of the neighborhood can depend on the level. The multiplicative constant does not.

**Proof.** Put $u=g(y)$ and fix $k$ large enough that $e=b^k y$ is integral. Let $d=\lfloor b^k u\rfloor$, so $u$ lies in the clock cell beginning at $d b^{-k}$, including its left endpoint. On a sufficiently short interval immediately to the right of $u$, the clock stays in that cell and the record stays below $(e+1)b^{-k}$. The record is strictly greater than $y$ at every point to the right of $u$.

Keep this interval fixed while taking the approximating paths. Put $Q=P/b^k$. Subtract $dQ$ from the clock and $eQ$ from the state. The first record at or past the clock $uP$ is at most $yP+o(P)$, by uniform convergence and the vanishing grid increments. By any fixed time slightly farther to the right in the interval, the record exceeds $eQ$ by a fixed positive fraction of $P$. Take a state achieving this later record and retain the last uninterrupted portion above or at $eQ$ back to the first available input at or after $uP$, stopping at the most recent entry if necessary. Its first excess is $o(P)$: an entry by crossing has size $O(\log P)$ and an input already present has the preceding record bound. The later record is attained inside this clock interval since the earlier record was smaller. These conclusions are unchanged if the first sample must be taken at the actual path start.

On the retained portion both translated coordinates belong to $[0,Q)$, so the new rule is exactly the chosen version of (1) with coefficient
$$
 a+s(e)-s(d).
$$
The allowed residue is unchanged since $Q\equiv1\bmod m$. This exhibits membership of that coefficient in $\mathcal C$, with scale $Q$ and with no need to extend the trajectory beyond the chosen record. Thus $s(\lfloor b^k u\rfloor)\le a+S(y)-a_*$ for every sufficiently large $k$. The digit sums of the truncations of $u$ are nondecreasing and bounded, so the expansion terminates. This proves (2).

Now take $k$ also large enough that $b^k u$ is integral. The same retained portion up to any fixed $t$ in the right neighborhood has at most $(t-u)P/q+O(1)$ steps. Estimate (2) of LinearComparison with initial value $o(P)$ and coefficient $c(y)$ proves (3) on passing to the limit. $\square$

## 3. Affine intervals in every region of increase

**Proposition.** In any open time interval where $f$ is nonconstant there is a nonempty open subinterval on which $f$ is affine with slope $b^j$, $j\in\mathbb Z$, and intercept in $\mathbb Z[1/b]$. In particular the union of the interiors of constant and such affine pieces is dense.

**Proof.** Take a nonempty open interval $V$ of levels strictly between values achieved inside the given time interval. Then $g(V)$ is contained in that time interval. Among the levels $y\in V\cap\mathbb Z[1/b]$ choose the least value $c_0$ of $c(y)$ in (2). Call levels attaining this minimum minimal in $V$. We will use the same proof if the minimum is taken over a collection of record limits and the allowed levels in all of them have the same lower bound $c_0$.

Fix a minimal $y$ and put $u=g(y)$. For large $n$, the additions of $b^{-n}$ at $y$ and of $g(y+b^{-n})-u$ at $u$ take place entirely after the last digits of $y,u$. For the second one use right-continuity. Since $c(y+b^{-n})\ge c_0$, (2) gives
$$
 S(g(y+b^{-n})-u)\le1 .
$$
The difference is positive. Hence
$$
 g(y+b^{-n})-u=b^{-k_n}
$$
for integers $k_n$, and these levels are themselves minimal. Strict increase gives $k_{n+1}\ge k_n+1$. Thus $k_n-n$ is nondecreasing, and it is bounded above by (3) because $b^{k_n-n}\le C_{b,q}(1+\max(0,c_0))$. It eventually has a constant value $j(y)$.

Choose a minimal $y$ maximizing $j(y)$, possible by the uniform upper bound and integrality. Put $v=b^{j(y)}$. Then for some sufficiently small power $B=b^{-n}$,
$$
 g(y+B)=u+B/v ,
$$
with no carries at either coordinate. We prove equality on the entire interval between these endpoints with the linear rule of slope $1/v$ for $g$.

Divide the interval into $b$ equal pieces of length $L=B/b$. At every internal grid point,
$$
 g(y+dL)\le u+dL/v\qquad(1\le d<b). \tag{4}
$$
Indeed the difference from $u$ is less than $B/v$ and has digit sum at most $d$ by minimality and lack of carries. A number below $B/v$ of that weight is at most $dL/v$, by putting its digits in the greatest available places.

Proceed by induction on $d$. If equality holds at $y' =y+(d-1)L$, that level is minimal by the identical added digits in the two coordinates. A strict inequality in (4) at $d$ would give $0<g(y'+L)-g(y')<L/v$. For $L$ and each $L/b^i$ the increment in $g$ then occurs entirely below the place $L/v$, and the increment at $y'$ adds a single digit without carry. Thus every corresponding increment of $g$ is again a single power, by the minimum property. The nondecreasing exponent differences from these increments start strictly above $j(y)$. This implies $j(y')>j(y)$, a contradiction. We have equality at all subdivision points.

All new internal points are minimal, with matching added digits and no carry. On each subinterval the same argument applies with the same global upper bound on $j(y')$. Subdivide repeatedly. Equality on the dense set of subdivision points implies equality everywhere by monotonicity. Inverting this linear segment gives the asserted interval of $f$. $\square$

This supplies actual open intervals, whereas the differentiability statement of LimitPaths applies also at points not assumed to be interior to such intervals. Density of the interiors does not by itself give a full-measure conclusion.

## 4. The fastest critical comparison

**Theorem.** There is an integer $j_*$ depending only on the base, stride, chosen rule and allowed residues with the following properties. At coefficient $a_*$ every record limit from $f(0)=0$ satisfies
$$
 f(t)\le b^{j_*}t . \tag{5}
$$
For every fixed $A>0$ the entire line $f(t)=b^{j_*}t$ on $[0,A]$ occurs as such a limit. This is an attainment statement about families of finite paths. It leaves open whether all critical paths have this speed.

**Proof.** Consider all levels with $c(y)=a_*$ in all record limits at coefficient $a_*$ that start at zero. This collection is nonempty. Indeed some such limit rises, and (2) at $y=0$ gives $S(g(0))=0$ so $g(0)=0$. At any level in the collection the argument of Section 3 applies to sufficiently small positive increments, with the same lower bound $a_*$. Let $j_*$ be the maximum of the resulting integers $j(y)$ and $v=b^{j_*}$.

For a limit that rises we prove $g(y)\ge y/v$ on $0\le y<f(A)$. This holds at zero. Suppose it holds at a grid point $y$ and we wish to add a single power $L$ of $b$ with $S(y+L)=S(y)+1$ and $y+L<f(A)$. Assume $y/L$ is integral. If $g(y)>y/v$ then it must be at least $(y+L)/v$: an intermediate value would have digit sum strictly greater than $S(y/v)=S(y)$, contrary to (2). If $g(y)=y/v$ then $c(y)=a_*$. A strict inequality $g(y+L)<(y+L)/v$ would now force $j(y)>j_*$ exactly as in the subdivision argument. This proves the desired inequality at $y+L$. Build any finite expansion by adding units from the highest place down, one at a time without carry. The inequality follows on the dense set of finite expansions and therefore everywhere. Taking levels just below $f(t)$ gives (5).

At a maximizing level, the subdivision proof of Section 3 gives a right-hand affine segment
$$
 f(u+\delta)=y+v\delta,\qquad u=g(y),\quad c(y)=a_* .
$$
The two prefixes $y,u$ have the same digit sum. Take a sufficiently small fixed time interval on this line to the right of $u$ with both coordinates in their respective aligned cells beginning at $u,y$. Subtract $uP,yP$ from clock and state on the approximating paths there. As in Section 2 the coefficient stays $a_*$, and the residue condition is preserved.

For precision in taking a continuous portion, choose a positive sequence $\delta_h\to0$ that decreases slowly enough that the error in the record on this interval is $o(\delta_h)$. In the exact case include the uniform error of the state itself. In the inequality case an arbitrarily large downward jump after a record is possible. We show that there is no fall below $yP$ between time $u+\delta_h$ and a slightly shortened right endpoint once $\delta_h$ is sufficiently slow. For any fixed $0<\delta$ in this range, a fall after $u+\delta$ requires a fresh rise from $yP$ or below to at least $yP+v\delta P/2$ before the next strict record. This takes a positive fraction of $P$ steps by the uniform continuity estimate for record gains in Section 1 applied from that input. It would force a constant segment of nonvanishing length in the limiting record, impossible on this line. More explicitly one can choose a fixed short length $\epsilon>0$ inside the endpoint margin for which that rise is impossible in $\epsilon P$ clock units. The record would be unchanged over those units, whereas the limiting increase is $v\epsilon$. This rules out such falls for each fixed $\delta$, and diagonal choice gives the required $\delta_h$.

The translated portion can thus start at scaled time $\delta_h+o(1)$ with scaled height $o(1)$, and extend through a fixed positive length. For the inequality case its own running maximum converges to $v\delta$ in the new coordinates: any fixed later value of the old record strictly exceeds the old record at the cut, and hence is attained after it. The start height bound follows from the old record as well. Finally one may replace the scaling power $P$ by $P/b^k$ for any fixed $k$. This extends the interval of the limiting line by the factor $b^k$ without changing its slope. Restrict to the requested horizon, extending over an initial vanishing interval by the starting value as in Section 1. This proves attainment. $\square$

In particular, if $U_a(P,H)$ denotes the maximal height achievable up to clock $P$ from any entry $x\le H$ under the chosen rule, then
$$
 \lim_{\epsilon\downarrow0}\ \limsup_{h\to\infty}
 \frac{U_{a_*}(b^h,\lfloor\epsilon b^h\rfloor)}{b^h}
 = b^{j_*}.
$$
The lower bound uses attainment and the upper bound follows by a diagonal subsequence and compactness. This does not assert a lower estimate for a prescribed starting state, or even identify the critical coefficient from a finite test.

## 5. Restriction to individual phases

Suppose $q$ divides a power of $b$. We can instead use only clocks $t=qi$ and require
$$
 2^{-i}(x-t+a-q)\bmod m\in\mathcal P
$$
at every state. Here $\mathcal P$ is a fixed nonempty set preserved by multiplication by $2^{b^r/q}$ for all sufficiently large $r$. This variant has its own set $\mathcal C$ and threshold $a_*$. All preceding conclusions hold unchanged.

In fact the only translations used to extract new paths have clock shift $dQ$ with $Q$ a power of $b$ tending to infinity, or $uP$ with fixed $u\in\mathbb Z[1/b]$ and $P$ tending to infinity. Each preserves the phase set after index reset by the assumed rotations. The low-coefficient bound is unrestricted. At high coefficient take the desired phase at clock zero and use the exact rule, which preserves it. The arguments involving $g$ depend only on (2) and (3).

A curve of the actual digital river gives a further restriction at successive row boundaries. See [DepartureTimes](DepartureTimes.md).
