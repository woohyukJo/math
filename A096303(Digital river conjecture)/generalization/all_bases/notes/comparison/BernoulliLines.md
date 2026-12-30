# Sharp bounds for record limits from the lines they admit

**Status.** Hand proof candidate at every fixed integer base $b\ge2$. Section 6 states the [Lean theorem](../../lean/Classification/General/BernoulliLines.lean) for exact first passages and rational weights at $b\ge3$. This is a theorem about scaled comparisons. It does not impose a distribution on the starts of physical rivers.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. With $a$ an integer use either
$$
       x(t+1)=F(x(t))+a-s(t)
       \qquad\text{or}\qquad
       x(t+1)\le F(x(t))+a-s(t) .                                   \tag{1}
$$
Keep the choice of rule fixed, with nonnegative integer clocks and states. One may impose any one of the phase conventions of [CriticalSpeed](CriticalSpeed.md) for unit stride. In particular we may restrict to a minimal rotation orbit of the stable lifts, requiring $x(t)-t+a-1\equiv 2^t p\bmod D$ with $p$ in that orbit. Throughout the proof we need only that the phase convention persists under the two prefix removals there. The unrestricted comparison is included.

Use **record limits** $f$ as in CriticalSpeed. Divide time and the running maximum of the state by $P=b^h$ and take a uniform limit on a fixed compact clock interval as $h\to\infty$. Entry and stopping times may vary, with constant extensions, and the first height is $O(P)$. These limits are continuous and nondecreasing by [LinearComparison](LinearComparison.md). In the exact case the states themselves have the same limits.

Let $\mathcal L$ be the set of integer pairs $(c,v)$ for which a record limit at coefficient $c$ is the line $b^v t$ on $[0,1]$, with the chosen rule and phases. Restriction and a fixed change of the scaling power show that it suffices to have the line from zero on any interval of positive length. These are scaled limits of finite trajectories. No one infinite trajectory is required.

## 1. Statement

For $\lambda>0$ put
$$
     r=e^{-\lambda},\qquad L=\sum_{i=0}^{D}r^i.
$$
Give each interval $[j b^{-n},(j+1)b^{-n}]$, $j\ge0$, mass
$$
                         L^{-n} r^{s(j)} .                          \tag{2}
$$
Here $n$ may be any integer. The subdivision rule gives a consistent locally finite measure $\mu$. There are no atoms since $L>1$. Equivalently on $[0,1]$ these are independent digits with probabilities $r^i/L$. Put $V(x)=\mu([0,x])$. Then $V$ is an increasing homeomorphism of $[0,\infty)$ onto itself, and
$$
              V(bx)=LV(x),\qquad
              V(j+y)-V(j)=r^{s(j)}V(y)\quad(0\le y\le1).
$$

**Theorem.** For any record limit $f$ at coefficient $a$, the function $V\circ f\circ V^{-1}$ is Lipschitz. Almost everywhere its derivative lies in the following set:
$$
             \boxed{\quad\{0\}\ \cup\
                \{e^{\lambda(a-c)}L^v:(c,v)\in\mathcal L\}.\quad}    \tag{3}
$$
Consequently for any $t_1<t_2$ in the domain,
$$
 \boxed{\quad
     V(f(t_2))-V(f(t_1))
     \le e^{\lambda a}\max_{(c,v)\in\mathcal L}
                     \big(L^v e^{-\lambda c}\big)
                    \big(V(t_2)-V(t_1)\big).
     \quad}                                                         \tag{4}
$$
The maximum is finite and is the best constant simultaneously over all $a$, all permitted records and all time intervals, after the factor $e^{\lambda a}$ is removed. A line realizes it. The upper and exact rules need not have the same set of lines.

The last passage theorem of [CriticalSpeed, Section 2](CriticalSpeed.md) controls the digit sums of inverse images. After rescaling an interval of near-maximal mass ratio, just two terminating levels suffice to determine a line. For (4) alone, Section 4.1 avoids differentiation and integration. In particular (4) has no error term, no asymptotic lower bound on the base and no restriction on $\lambda>0$.

## 2. A uniform bound on the weighted ratios

Fix an aligned time interval $I=b^{-n}[i,i+1]$ in the domain, with integer $i\ge0$, and write
$$
                    y(t)=b^n f(b^{-n}(i+t)),\qquad 0\le t\le1 .
$$
Split $[y(0),y(1)]$ among unit cells $[j,j+1]$. In a cell of positive overlap let $J_j\subseteq[0,1]$ denote the overlap translated by $-j$, and put
$$
                         c_j=a+s(j)-s(i).
$$
The ratio of the output mass to the time mass, multiplied by $e^{-\lambda a}$, is
$$
                        \sum_j e^{-\lambda c_j}\mu(J_j).            \tag{5}
$$

Choose an integer $c_-$ so negative that no record limit from zero grows at a coefficient below $c_-$. Such an integer exists by CriticalSpeed, Section 1. Two restrictions hold.

1. On any interval of positive overlap,
$$
                  y(1)-j\le C_b(1+(c_j)_+).                        \tag{6}
$$
To see this use the original scaling power and $Q=P/b^n\to\infty$, first with $n,i,j$ fixed. On the time cell remove $iQ$ in time and $jQ$ in position. For a nonnegative excess over $jQ$ use subadditivity in the position, giving the unrestricted upper inequality at $c_j$. Its entry is at most $Q+o(Q)$ at the left edge, or at most this much at an original entry, since $y(0)<j+1$. A fresh crossing has excess $O(\log P)=o(Q)$ with the cell fixed. There are at most $Q$ steps. The estimate [LinearComparison, (2)](LinearComparison.md) on the portion producing the last record proves (6). A positive increase of the record in the cell is required here and follows from positive overlap.
2. Every terminating fraction $w\in[0,1)$ with $j+w$ **in the interior** of the output interval satisfies
$$
                       c_j+S(w)\ge c_- ,                           \tag{7}
$$
where $S$ is digit sum after clearing the denominator by a power of $b$. Indeed the last time of this level lies strictly inside the clock interval. Its digit sum is at least $s(i)$ in the original normalized coordinates. The level's digit sum is $s(j)+S(w)$. Apply the last passage theorem of CriticalSpeed, Section 2. Alternatively, cross the level in a finer time cell inside $I$ and use the same prefix calculation as in that proof.

Decompose the entire output interval, up to endpoints, into maximal aligned intervals of length at most one. Write one of these as $[w,w+b^{-l}]$, $l\ge0$, and set $c_w=a+S(w)-s(i)$. Its contribution to (5) is $L^{-l}r^{c_w}$. The level $w+b^{-l-1}$ is strictly inside and has digit sum $S(w)+1$, so (7) gives
$$
                         c_w\ge c_--1.
$$
The count of proper subintervals at each order $l\ge1$ is at most $2b$. Their parents extend beyond the output interval and hence touch one of its two endpoints. Thus the total contribution at orders $l\ge d$, $d\ge1$, is at most
$$
                    2b r^{c_--1}\frac{L^{-d}}{1-L^{-1}} .            \tag{8}
$$

For $l=0$ and $c_w=c$, (6) gives at most $C_b(1+c_+)+2$ possible integer left endpoints, all within this distance of the right end. The resulting sum over $c\ge c_--1$ converges. This proves the uniform bound.

We also obtain **concentration on bounded coefficients**. Suppose (5) is at least $\eta>0$. Discard orders $l\ge d$ for which (8) is less than $\eta/4$. At the remaining orders the total from $c_w>K$ can be made less than $\eta/4$, by the same convergent series at order zero and by the bounded number of proper cells. A bounded number of intervals of bounded order and coefficient remain. One of them contributes a fixed positive amount. The unit cell containing it has index $j=\lfloor w\rfloor$ with
$$
                    c_w-Dl\le c_j\le c_w .
$$
This proves concentration and even gives an entire spatial subcell of bounded order.

For $b\ge3$ the linear dependence on $c_j$ in (6) can be weakened. For each integer $m\ge1$, [an integer comparison](LinearComparison.md#arbitrary-coefficient-loss) gives
$$
         y(1)-j\le C_{b,m}\, b^{\lfloor (c_j)_+/m\rfloor}.
$$
Use a fixed $m$ with $br^m<1$. Grouping nonnegative coefficients in blocks of length $m$ then gives a geometric series with ratio $br^m$ in the preceding count. Thus the growth estimate at a fixed auxiliary weight, chosen close enough to one, already suffices. The same observation gives finiteness above every positive price threshold in Section 4, by taking $Lr^m<1$ and applying the estimate to $b^v$.

Approximate an arbitrary clock interval from inside by aligned intervals of one fine mesh. Summing the bounds (5) and passing to the limit proves the asserted Lipschitz property.

### 2.1. A bound directly on the finite records

For rational $r$ and $b\ge3$, the [finite comparison](../../lean/Classification/General/Concentration.lean) supplies both the cap and the subcell before taking a limit. Here are the quantifiers and the counting argument.

Use a record on the integer grid of order $H$, truncated at $b^H$. Fix a time resolution $d$ and use time cells of width $b^h$, $H=d+h$. Decompose one output interval into [maximal aligned cells](../../lean/Classification/General/AlignedCover.lean) of widths $b^k$, $k\le h$. For the spatial cell starting at $y$ and time cell starting at $i b^h$ put
$$
       e=s(y)-s(i),\qquad
       g=\max\left(\left\lfloor e_+/m\right\rfloor,
                    \left\lfloor(h-k)/l\right\rfloor\right).
$$
Choose positive integers $m,l$ with $2br^m\le1$ and $L^l\ge(2b)^2$. There are constants $A_0,A_1$ depending only on $b,r,a$ such that at each fixed $d$, for all sufficiently large $h$,

* at most $A_0 b^g$ cells have a given value $g$,
* each of them has mass at most $A_1(2b)^{-g}$ times the time-cell mass.

Indeed there are at most $2(b-1)$ cells of each proper order and at most $l(g+1)$ such orders. For the full cells of grade $g$, the [excess over the left endpoint](../../lean/Classification/General/LevelCrossing.lean) has effective coefficient $a+e$. The bound of [LinearComparison](LinearComparison.md#arbitrary-coefficient-loss) puts every such left endpoint within $O_{b,r,a}(b^g)$ whole cells of the end. This gives the count, since $g+1\le b^g$.

The mass ratio is $r^e L^{-(h-k)}$. When $e\ge0$ the discount follows immediately. For negative $e$ the input prefix gives $-e\le (b-1)d$. At fixed $d$ the spare factor $(2b)^{\lfloor(h-k)/l\rfloor}$ absorbs this cost for all sufficiently large $h-k$. The remaining relative depths are bounded in terms of $d$. For all of them $b^k$ eventually exceeds the fixed multiple of $(b-1)H+a_+$ in the [negative-coefficient bound](../../lean/Classification/General/NegativeFloor.lean). Crossing the entire cell forces $a+e$ above the negative cutoff, independently of $d$. This proves the second assertion.

[Summation over the grades](../../lean/Classification/General/GradeSum.lean) gives a ratio at most $2A_0A_1$, with the tail from $g\ge g_0$ smaller by a factor $2^{-g_0}$. When the original ratio exceeds a fixed positive rational, one cell of bounded grade accounts for a fixed positive proportion of the input mass. Its relative depth and effective coefficient are bounded independently of $d$. The [extraction theorem](../../lean/Classification/General/Focused.lean) also arranges for the jump allowance divided by the width of this subcell to tend to zero. It imposes no cap at the last digit of a raw trajectory.

## 3. Extracting a strictly increasing comparison

Write $g=V\circ f\circ V^{-1}$. Take any interior point of differentiability $z$ with derivative $\rho>0$. Use the aligned intervals $I_n=b^{-n}[i_n,i_n+1]$ containing $V^{-1}(z)$, breaking a tie either way. They eventually lie inside the clock domain. Set $y_n(t)=b^n f(b^{-n}(i_n+t))$. Differentiability at $z$ gives, uniformly on $0\le t\le1$,
$$
     \frac{V(y_n(t))-V(y_n(0))}{r^{s(i_n)}}
                         =\rho V(t)+o(1).                          \tag{9}
$$
Indeed the length of $V(I_n)$ is $L^{-n}r^{s(i_n)}$, and both endpoints used in the difference lie within this distance of $z$.

By Section 2 some spatial unit cell with index $j_n$ contributes a fixed positive amount to (9). On a subsequence
$$
                 c=a+s(j_n)-s(i_n)
$$
is a fixed integer. The two ends of the overlap in the weighted output of (9), measured from $y_n(0)$ in the units there, have subsequential limits separated by a positive distance. Choose a fixed closed time interval $K\subset(0,1)$ of positive length whose image under $\rho V$ lies strictly between these two limits, with room on both sides. On this interval, after another subsequence,
$$
       y_n(t)-j_n\longrightarrow Y(t)\in(0,1),\qquad
       V(Y(t))=d+\rho r^{s(i_n)-s(j_n)}V(t)
                    =d+\rho e^{\lambda(c-a)}V(t) .                 \tag{10}
$$
Here $d$ is a constant obtained by convergence at one endpoint. This follows from (9) and the translation rule for $V$ inside the cell. The convergence is uniform. By retaining margins we have the same statement on a slightly larger interval, with $Y$ strictly increasing.

We explain why $Y$ on $K$ is a portion of a record limit at the fixed coefficient $c$. For each $n$ select an original approximating path at power $P_n$ so large that $Q_n=P_n/b^n$ tends to infinity, the scaled record error times $b^n$ tends to zero and $(1+\log P_n)/Q_n\to0$. In particular $P_n$ need not increase at any prescribed rate. Remove $i_nQ_n,j_nQ_n$ from time and position. While the translated input lies in $[0,Q_n)$ both digit identities are exact, with the coefficient now $c$. The normalized phase is changed only by an allowed rotation, since $i_nQ_n\equiv s(i_n)$ and $j_nQ_n\equiv s(j_n)\bmod D$ and $Q_n$ is a sufficiently high power.

The true inputs are below the upper edge by the bound on the running maximum. They cannot fall below the lower edge on $K$ for infinitely many $n$. After such a fall the next fresh excess has entry $o(Q_n)$ by the chosen scales. To return to the old maximum it must rise by at least a fixed positive fraction of $Q_n$, since $Y$ is separated from zero. The linear bound at $c$ in (6) applied to this fresh portion requires a fixed positive fraction of $Q_n$ clocks. This would give an interval of constant record of length bounded below on the enlarged interval, contrary to strict increase in (10). An end or a missing start in $K$ is excluded in the same way by the constant extension. This reasoning also works after slightly enlarging $K$ within the margins.

Use those extra margins to start the translated path a little before $K$. Its own running maxima on $K$ converge to $Y$, since the record at the left endpoint of $K$ strictly exceeds the one at the earlier start in the limit. Compactness with constant extensions supplies a record limit on the full clock interval with this restriction. This argument allows arbitrary downward steps of the inequality in (1).

## 4. From an interval of increase to a line

Use (10) directly. Write $g$ for the inverse of $Y$ on the interior of its range on $K$. At every terminating level $y$ there, the last passage theorem of [CriticalSpeed, Section 2](CriticalSpeed.md) gives a terminating $g(y)$ and a common integer lower bound for
$$
                  c(y)=c+S(y)-S(g(y)).
$$
Here $S$ is the digit sum after clearing a power of the base. The inverse is unambiguous because $Y$ is strictly increasing on a slightly larger interval. Take a terminating $y$ minimizing $c(y)$ in this range and put $u=g(y)$.

Choose $n$ sufficiently large that $y+b^{-n}$ is still in the range and the addition occurs beyond the last digit of $y$. By continuity of $g$ the positive increment $w=g(y+b^{-n})-u$ is small enough that $u+w$ also has no carry into the digits of $u$. Both endpoints are terminating. Minimality gives
$$
            0\le c(y+b^{-n})-c(y)=1-S(w).
$$
Thus $S(w)=1$, so $w=b^{-k}$ for some $k$. In particular we can use one aligned cell on each axis. On their full lengths (10) reads
$$
       r^{S(y)}L^{-n}=\rho r^{a-c}\,r^{S(u)}L^{-k}.
$$
At every fraction $0\le t\le1$ of these lengths the respective mass increments are the same two quantities multiplied by $V(t)$. Strict increase of $V$ gives
$$
              Y(u+b^{-k}t)=y+b^{-n}t\qquad(0\le t\le1).
$$
Thus one further terminating level after a minimizing one determines the whole line segment. The [integer rigidity lemma](../../lean/Classification/General/Rigidity.lean) proves this implication on every common grid. This argument uses no density assertion for the affine pieces.

Put $v=k-n$. Subtract both prefixes on this line as in CriticalSpeed, Section 4. This gives
$$
                    (c',v)\in\mathcal L,\qquad c'=c+S(y)-S(u).
$$
For clarity, start on the line at a small positive distance from $u$ tending to zero slowly. On any fixed interior segment the original inputs cannot go below the spatial pivot by the same recovery-time argument as in Section 3. Thus the prefix removals are exact after shortening the right end within the aligned cells. The new entry clock and state, after removal and scaling, both tend to zero. A fixed change of scaling extends the limiting line through time one.

For small positive $t$ the measure identities give
$$
 \frac{V(y+b^v t)-V(y)}{V(u+t)-V(u)}
        = r^{S(y)-S(u)}L^v .
$$
Equation (10) gives the same ratio as $\rho e^{\lambda(c-a)}$. Therefore
$$
                   \rho=e^{\lambda(a-c')}L^v ,
$$
proving (3). In fact this proves the assertion at **every** interior point of differentiability with positive derivative.

The set of lines is nonempty by CriticalSpeed, Sections 1 and 4. Each pair satisfies $c'\ge c_-$ and $b^v\le C_b(1+(c')_+)$ by LinearComparison. The expression $L^v e^{-\lambda c'}$ therefore has only finitely many possible pairs above any fixed positive lower bound. Its maximum exists. A real Lipschitz function is the integral of its almost everywhere derivative up to an additive constant. Integrating (3) proves (4), and using $[0,1]$ on a maximizing line proves sharpness. $\square$

### 4.1. The increment bound without differentiation

For the entrance estimates one needs only (4). There is an elementary proof with a stronger local conclusion. Fix **one** record limit $f$ and any nondegenerate compact time interval $J$ in its domain. Define
$$
 R_J=\sup_{I=[u,v]\subseteq J}
       \frac{V(f(v))-V(f(u))}{V(v)-V(u)},
$$
where $I$ ranges only over aligned cells. If $f$ is nonconstant on $J$, then
$$
      R_J=r^{c'-a}L^w\quad\text{for some }(c',w)\in\mathcal L .       \tag{10a}
$$
In particular the least Lipschitz constant in mass coordinates on each such interval is itself a line price.

**Proof.** The uniform bound in Section 2 makes $R_J$ finite. By adding inequalities on a single fine mesh and approximating endpoints from inside, the same bound $R_J$ holds for all subintervals. Hence $R_J>0$ when $f$ is nonconstant.

Write $I=b^{-n}[i,i+1]$, $t_I(s)=b^{-n}(i+s)$ and put
$$
    W_I(s)=
    \frac{V(f(t_I(s)))-V(f(t_I(0)))}{V(t_I(1))-V(t_I(0))}.
$$
On $[0,1]$ the difference $R_J V-W_I$ is nondecreasing. Indeed the input fraction between any two parameters $s,t$ in the cell is exactly $V(t)-V(s)$. The full difference starts at zero and ends at $R_J-W_I(1)$. Consequently
$$
  0\le R_J\big(V(t)-V(s)\big)-\big(W_I(t)-W_I(s)\big)
       \le R_J-W_I(1) \qquad (0\le s\le t\le1).                    \tag{10b}
$$
Choose cells with $W_I(1)\to R_J$. Then $W_I\to R_J V$ uniformly. This is exactly (9), with $\rho=R_J$, by the scaling law for $V$. The cells need not have a common point. Even a constant sequence of maximizing cells is allowed, since the finer approximation of each record in Section 3 can be taken at arbitrarily large order.

Now use concentration from Section 2 on these cells. The argument following (9) uses only the uniform approximation and $\rho>0$. It produces a strictly increasing translated limit on a fixed subinterval. Section 4 extracts a line there, giving (10a). Bounding $R_J$ by the maximum line price proves (4). $\square$

**Finite version.** Suppose aligned ratios in a finite tree are bounded by an integer $M$. Starting at any cell of ratio at least $P/Q$, descend at most $d$ generations whenever a descendant exceeds the current ratio by more than $1/E$. There can be fewer than $ME$ such improvements for positive $M,E$. With $(ME+1)d$ generations available one can therefore stop with at least $d$ left. Write $R$ for the ratio at the stopping cell. At every depth through $d$ the upper bound $R+1/E$ holds on the descendants and hence on their unions. Applying it also on the complement bounds the absolute difference between the output increment and $R$ times the input increment by $1/E$ times the parent input mass. The [integer proof](../../lean/Classification/General/ExtremalCell.lean) allows cuts on different meshes. Its [sequence version](../../lean/Classification/General/CoarseExtremal.lean) requires one cap $M$ that holds eventually on each fixed mesh. The cutoff may depend on the mesh. The selected cells shrink while their remaining depths grow. In particular this procedure does not require the cap to hold at the last digit of a discrete path.

[The price formula](../../lean/Classification/General/AlignedPrice.lean) and [the two-level argument](../../lean/Classification/General/Rigidity.lean) are formalized on arbitrary common grids with rational weights. Section 2.1 gives the cap for the relevant first-hit records. The choice of a line of the required slope and the subsequent estimates are distinct steps.

## 5. Computing with the bound

Write $c_v$ for the least coefficient of a line of slope $b^v$ if it exists. With the convention that absent terms are omitted, (4) for an entry $o(P)$ reaching $b^k P-o(P)$ by clock $b^jP$ implies
$$
                a\ \ge\ \min_v\big(c_v+(k-j-v)\log L/\lambda\big).
                                                                    \tag{11}
$$
The same conclusion holds when the attainment is earlier and only the running maximum is retained. Since $\log L/\lambda$ varies continuously from infinity to zero, this gives all the corresponding supporting lines of the lower convex envelope of the points $(v,c_v)$. In particular a corner at $v$ gives a speed bound over the whole path at $c_v$ even when $c_v$ is strictly above the first growing coefficient.

This is a way to use coarse lower bounds on the line coefficients in a sharp inequality for arbitrary portions. The statement alone supplies no estimates for the gaps $c_{v+1}-c_v$ and no finite entrance or phase alignment. The [checks](verify_bernoulli_lines.py) test the weights, the two removals and the change of coefficient in (10).

## 6. The exact first-passage theorem checked in Lean

The [formal statement](../../lean/Classification/General/BernoulliLines.lean) concerns the form of (4) needed for the time tests. Fix $b\ge3$, a signed integer coefficient $a$, a rational $0<r<1$ and any allowed set of normalized phases preserved by time translations through multiples of $b^p$ for all sufficiently large $p$. Use exact portions starting at arbitrary clocks, each stopped at its first hit of $b^H$ by clock $b^H$, where $H$ tends to infinity. Take the running record, extend by constants on both sides and clip at $b^H$. Sample at the endpoints of any fixed interval of terminating fractions of the full time scale.

If the output mass increment exceeds $P/Q$ times the time mass increment for arbitrarily large samples, with $P,Q$ positive integers, then
$$
                    P/Q \le L^v r^{c-a}
$$
for integers $c,v$ with [actual exact portions realizing the line](../../lean/Classification/General/LinePortion.lean) under the same phase condition. More precisely, for every $k$ with $b^k>2$ and every prescribed lower cutoff on the orders, there are a time order $p$, a spatial order $j$ above that cutoff with $j-p=v$, and a portion at coefficient $c$. In coordinates scaled by $b^p$ and $b^j$, its states differ from the diagonal by at most $3b^{-k}$ on $[b^{-k},1-b^{-k}]$. Its own clipped and extended record differs by at most $4b^{-k}$ throughout $[0,1]$.

The proof uses only integer inequalities. After [extracting the cells](../../lean/Classification/General/Focused.lean), the [last-passage clocks](../../lean/Classification/General/WindowGrowth.lean) of all interior terminating levels have a common subsequence with terminating limits. This uses the negative-coefficient estimate on two adjacent clock cells. If both clock prefixes have too many digit units then growth after the level crossing stays within a fixed multiple of the jump allowance, contradicting the positive mass gain in the second cell.

The [mass equation](../../lean/Classification/General/WindowInverse.lean) follows by bracketing each inverse clock with neighboring cuts. The inner ratio is rational since any one ordered pair of terminating levels determines it. The [two-level argument](../../lean/Classification/General/LevelPair.lean) and [its subdivisions](../../lean/Classification/General/InverseLine.lean) give a line for the inverse on a full cell. To keep margins on both sides, [restrict to its second child](../../lean/Classification/General/SelectedBand.lean). This adds the same digit to the two prefixes. The [interior estimate](../../lean/Classification/General/LineInterior.lean) controls the actual states behind the record, and removing the two prefixes preserves the required phase class. [Restoring their weights](../../lean/Classification/General/WindowPrice.lean) gives the claimed price, including the difference of spatial and time orders.

No compactness or line-price inequality is an input to this first-passage statement. It makes no assertion about differentiability in (3), irrational weights, or the upper inequality rule. The application to a particular group still needs lower bounds on the coefficients of its possible lines.
