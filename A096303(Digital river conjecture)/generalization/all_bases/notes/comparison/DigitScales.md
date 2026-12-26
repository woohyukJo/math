# From integer comparisons to any fixed number of digit scales

Let $D=b-1$, let $(d_i)$ be any doubling cycle modulo $D$ in its forward order, and write $\alpha_i=d_i/D$. Let $b$ tend to infinity along any sequence for which the uniform measures of these cycles converge weakly on the circle to $\mu$. The starting phase can vary at every use of a block. We write $f_0,f_1,\ldots$ and $p_j,q_j$ for [RotationIteration](RotationIteration.md) at this measure, with $f_j$ right-continuous and $f_{j,-}$ its left limit.

We prove a transfer result for fixed $h\ge2$ on the time scale $b^{h-1}$ and space scale $b^h$. The integer rules permit translated inputs and one-sided comparisons, even close to a large carry. This is needed in [AllDepthThreshold](AllDepthThreshold.md), where the height ultimately crossed is not fixed in advance.

## 1. A signed extension of digit sum

For $k\ge1$ and any integer $x$ put
$$
 S_k(x)=s_b(x\bmod b^k)+\lfloor x/b^k\rfloor .
$$
The remainder is nonnegative. We have $S_k(x)\equiv x\bmod D$. It is the ordinary digit sum for $0\le x<b^{k+1}$, and $S_k(-1-z)=Dk-1-s_b(z)$ for $0\le z<b^k$. The identity driving the induction, for $k\ge2$ and any integer $J$, is
$$
 S_k(x)=S_{k-1}(x-J b^{k-1})+J-D\lfloor x/b^k\rfloor . \tag{1}
$$
Indeed the last $k-1$ digits agree and the digit at position $k-1$ is $\lfloor x/b^{k-1}\rfloor-b\lfloor x/b^k\rfloor$.

Take integral costs $\delta$ with $\delta/b\to a$ finite, and require
$$
 x_i-i-\delta\equiv d_i\bmod D .
$$
Use either the lower rule or the upper rule, fixed throughout a path. The lower rule is
$$
 x_{i+1}\ge w_i+S_h(w_i)+1-\delta-S_{h-1}(i),\qquad
 w_i\ge x_i,\qquad w_i\equiv x_i\bmod D . \tag{2}
$$
For the upper rule reverse **both** inequalities. Suppose uniformly on the paths
$$
 |w_i-x_i|+|x_{i+1}-x_i|=O(b). \tag{3}
$$
No assumption that a general comparison has bounded increments is implicit in this rule. Section 5 explains how to obtain such paths when taking bounds on the actual recurrence.

## 2. Transfer theorem

In time $t=i/b^{h-1}$ and height $X=x_i/b^h$, use linear interpolation. Take bounded time intervals, bounded starting heights and any uniform path limit $X(t)$, allowing the intervals to converge as well. The Lipschitz bound in (3) gives subsequences. Put
$$
 z=\{t\}+a-\{X(t)\}.
$$
Almost everywhere in the limit interval we have
$$
 \begin{array}{ll}
 \dot X(t)\ge f_{h-2}(z)&\text{for the lower rule},\\
 \dot X(t)\le f_{h-2,-}(z-\mathbf1_{\mathbb Z}(X(t)))&\text{for the upper rule}.
 \end{array} \tag{4}
$$
There is a second convention on a path confined to a single strip. If **all inputs** $x_i,w_i$ are in $[0,b^h)$, use $z=\{t\}+a-X(t)$ and omit the indicator, including at heights zero and one. A final output may cross the boundary.

### First scale

At $h=2$ we have
$$
 S_2(x)=x-D\lfloor x/b\rfloor-D\lfloor x/b^2\rfloor .
$$
The map $x+S_2(x)$ is nondecreasing on every progression of step $D$ on the entire signed line, since both floors increase by at most one. Thus in (2) we may use $x_i$ instead of $w_i$.

Write $i=qb+u$, $0\le u<b$, $A=\delta+q$, $x_i=u+A+d_i+Dn$. For the exact equality with $w_i=x_i$, (1) gives
$$
 n'=n+\lfloor 2\alpha_i\rfloor-
 \left\lfloor\frac{u+A-n+d_i}{b}\right\rfloor-\left\lfloor\frac{x_i}{b^2}\right\rfloor.
$$
The one-sided rules give the corresponding bounds. The output count uses $u+1$ at the old cost. At the next units block it increases by one when changing coordinates. This is the same formula as [CubeThreshold, Section 3](CubeThreshold.md), now also for signed positions. Since $q=O(1)$, $n/b=x_i/b^2+O(1/b)$. The seam adjustment is negligible on the scaled interval.

On any subinterval of fixed positive scaled length, the average of
$$
 \lfloor2\alpha_i\rfloor-\lfloor z_0+\alpha_i\rfloor
$$
tends to $f_0(z_0)$ for each continuity point $z_0$. This is the uniform sampling assertion of [CubeThreshold, Section 2](CubeThreshold.md), including arbitrarily long periods and limiting mass at zero. Near a noninteger time and limiting noninteger height, squeeze the argument before $\alpha_i$ in the combined floor between fixed continuity points close to $z$. At integer height the extra possible argument is $z-1$, accounted for on the upper side. In a confined strip the last floor in the count equation is always zero. Integrate the bounds on a short fixed neighborhood before shrinking it to a differentiability point. This proves (4) and the single-strip assertion.

### Induction step

Suppose $h\ge3$. At a differentiability point $t_0$ not an integer, take a short time neighborhood and partition it into successive intervals of $N b^{h-2}$ clocks with left endpoint $Q b^{h-2}$, discarding incomplete ends. Here $N$ is a fixed positive integer. At the start of one such interval put $J=\lfloor x_{\rm start}/b^{h-1}\rfloor$. Use the translated variables
$$
 j=i-Q b^{h-2},\qquad y=x-Jb^{h-1},\qquad w'=w-Jb^{h-1}.
$$
By (1) the same rule at level $h-1$ uses effective cost
$$
 \delta-J+Q+D\big(\lfloor w/b^h\rfloor-\lfloor i/b^{h-1}\rfloor\big). \tag{5}
$$
It is congruent to $\delta-J+Q$ modulo $D$, exactly the required shift of phase. Every choice of the two floors in (5) therefore preserves the phase condition.

For a lower bound use the largest possible first floor throughout, and for an upper bound the smallest. Near a noninteger limit these are both $\lfloor X(t_0)\rfloor$ for a sufficiently small neighborhood. At an integer height the lower rule uses $X(t_0)$ and the upper one uses $X(t_0)-1$. For a confined strip always use zero. The time floor is fixed. Thus the new cost divided by $b$ can be kept within any given $\eta>0$ of the relevant argument of (4) at $t_0$, by shrinking the neighborhood first and then taking $b$ large. This uses $J/b=X_{\rm start}+O(1/b)$ and $Q/b$ equal to the scaled starting time of this small interval.

Call the relevant argument $s$. After scaling by $b^{h-1}$ in space, $b^{h-2}$ in time, every subsequential limit on a group of $N$ units satisfies the inductive velocity bound. Its initial height is bounded and the translated paths have the required constant in (3). By the separated-parameter order of [RotationIteration, Section 1](RotationIteration.md), its displacement is at least $L_N(s+2\eta)-1$ in the lower case or at most $U_N(s-2\eta)+1$ in the upper case, computed for input function $f_{h-3}$. This applies also to one-sided paths, since the comparison uses only the respective bound. The one-unit loss permits integer translation to order the starting heights. The corresponding finite estimates have an $o(1)$ error uniform over the groups, by passing to subsequences of any violating groups.

Divide by $N$ and average. The velocity has the same units at both scales because the space to time scale ratio is $b$ at each one. The discarded ends cost $o(1)$ for fixed $N$ as $b\to\infty$. Take this limit first, then $N\to\infty$, then shrink the neighborhood and $\eta$ to zero. The right and left representatives give exactly (4). $\square$

## 3. Consequences in a single strip

Keep $h$ fixed, let $f=f_{h-2}$ and use $\phi$ and $B$ of RotationIteration for this $f$. Consider one period, $0\le t\le1$, in the single-strip convention of Section 2.

**Gain.** Suppose $a<p_{h-1}$. A limit on a nonnegative segment from $t=0$ using the lower rule satisfies
$$
 X(t)\ge X(0)+c t \tag{6}
$$
for some $c>0$ depending only on the limiting parameters. Indeed take $a<A<p_{h-1}$ and put $u=A+t-X+X(0)$. While in the strip, $u'\le1-f(u)$. If $f\ge1$ on $(a,p_{h-1})$ use the gain of at least one per unit time up to the exit. Otherwise choose $A$ with $f_-(A)<1$. On excursions above $A$, the integral of $\phi$ from $A$ to $u$ is at most $t$ and $B(A)>1$. The argument of [RotationIteration, Section 2](RotationIteration.md) gives $c=1-1/B(A)$. Starting at integer clocks tending to time zero is allowed. The estimate holds up to the endpoint of the segment even when that endpoint is a boundary of the strip.

**Return test.** Suppose $a>p_{h-1}$. A limit of the upper rule beginning with height zero at $0\le t_0<1$ cannot reach height one by time one, and cannot stay nonnegative through time one. Indeed take $p_{h-1}<A<a$ with $B(A)<1$ and $f_-(A)<1$, and put $u=A+t-X$. Then $u'\ge1-f(u)$ as long as the path exists in the strip. As in [CubeThreshold, Section 5](CubeThreshold.md), strict separation of the parameters gives a positive lower speed for $u$ on and just below $u=A$. The height has upper velocity less than one. Survival gives the contradiction
$$
 1-t_0\le\int_{A+t_0}^{A+1}\phi(s)\,ds
       \le(1-t_0)B(A)<1-t_0 .
$$
This test works on the integer paths by the compactness argument in that section. In particular, for a compact family of limiting parameters strictly on this side of the threshold there is a uniform $\eta>0$ with the following eventual bounds:

* From height at most $\eta b^h$ at the beginning of an aligned period of $b^{h-1}$ clocks the path cannot reach $b^h$ or survive the entire period without a negative output.
* A fresh entry $o(b^h)$ anywhere in the period cannot reach $b^h$ and any nonnegative endpoint has height at most $\eta b^h$.

For the first claim, failure along starting allowances tending to zero gives a limit starting at zero. For the second one the only possible surviving segments have limiting starting time one, forcing endpoint height zero in the limit. Throughout, the input bounds in (3) are uniform over the family.

## 4. A sign test without confining the strip

If $a<p_{h-2}$ and $a+1<q_{h-2}$, the lower inequality (4) gives **nonnegative velocity throughout** and velocity bounded below by a fixed positive constant for a fixed initial portion of each period. Indeed its argument is at most $a+1$ and at most $a+\xi$ on the first $\xi$ part. Take $\xi>0$ small enough for $a+\xi<p_{h-2}$. The estimate applies also below zero for the signed extension in (1), and at integer levels. It is uniform under sufficiently small changes in the limiting parameter. This is the reason to iterate the construction until the sign interval has nearly unit width.

## 5. Comparison by an ordered envelope

To bound a lower trajectory from below until a target $B=b^h$, at height $x<B$ use
$$
 \min_{x\le w<B,\ w\equiv x\bmod D}\big(w+S_h(w)\big)
$$
in place of $x+S_h(x)$, on $[-B,B)$ if needed. This minimum is nondecreasing in $x$ on each progression, by inclusion of the sets. The new height stays below the actual one unless the actual path has already reached the target. The comparison preserves phases. A minimizer satisfies $0\le w-x\le Dh+1$ since $-1\le S_h(w)\le Dh$ on the signed domain. Hence with costs of order $O(b)$ and clocks in a fixed number of periods the comparison has (3). The analogous upper bound on a nonnegative domain uses a maximum over $0\le w\le x$, in the same residue class.

In particular, the return test applies to **any** upper comparison by dominating it with the ordered upper envelope. A cost larger than a given one may first be reduced by a multiple of $D$ to an interval of length $D$ above the given lower bound for the cost. A lower comparison admits the analogous use of the ordered lower envelope. The input $w$ for a lower envelope may lie above the actual input. The order assertion uses that the actual input itself is among the allowed arguments when the two paths are ordered, not monotonicity of $S_h$.

For approaches to an intermediate level $b^j$ with $2\le j<h$, a lower envelope at height $h$ may sample $w\ge b^j$ when $x$ is just below $b^j$. Use the single-strip convention at height $j$ only when the scaled trajectory stays strictly below one, or when the minimization itself has been truncated at $b^j$. The proof in [AllDepthThreshold](AllDepthThreshold.md) uses intermediate targets strictly below one for precisely this reason.
