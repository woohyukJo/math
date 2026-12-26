# A rotation number for a block of digit clocks

This note defines a threshold for the comparison
$$
 x_{i+1}=x_i+s_b(x_i)+1-\delta-s_b(i).
$$
The application to the first passage of $b^3$, including the quantifiers in $b$ and the allowed phases, is in [CubeThreshold](CubeThreshold.md). The construction here uses a probability distribution on the circle, so a period need not be fixed or even bounded as $b$ increases.

## 1. Averaging one digit

Let $\mu$ be an invariant probability measure for doubling on $\mathbb R/\mathbb Z$, using representatives $\alpha\in[0,1)$. Define
$$
 V(z)=1+\int(\lfloor z+\alpha\rfloor-\alpha)\,d\mu(\alpha),
 \qquad V_-(z)=\lim_{u\uparrow z}V(u).
$$
Then $V$ is nondecreasing and right-continuous, $V(z+1)=V(z)+1$ and
$$
 z\le V_-(z)\le V(z)\le z+1,\qquad \int_0^1 V(z)\,dz=1. \tag{1}
$$
For a uniform measure on a nonzero finite doubling cycle this is [CycleThreshold](CycleThreshold.md)'s step function. More generally if $\mu\ne\delta_0$, then
$$
 0<p=\int\alpha\,d\mu=\mu([1/2,1))<1 .
$$
Indeed $\{2\alpha\}=2\alpha-\lfloor2\alpha\rfloor$. No mass can lie at $1/2$, since the mass of the inverse image of zero is already accounted for by zero. Thus $V(0)=1-p$, $V(1/2)=1$, $V(1-)=2-p-\mu(\{0\})>1$. In particular $V$ is positive on $[0,\infty)$.

For this case define the two-digit threshold $\theta\in(0,1/2)$ by
$$
 J(\theta)=1,\qquad J(z)=\int_z^{z+1}\frac{du}{V(u)}\quad(z\ge0).
$$
By strict convexity in (1), $J(0)>1$. Also $J(1/2)<1$ and $J$ decreases strictly by the unit translation of $V$. For $\mu=\delta_0$ put $\theta=0$, so that $V(z)=1+\lfloor z\rfloor$.

## 2. Motion across successive units blocks

Let $a$ be real. On any finite time interval with integer endpoints use absolutely continuous paths $y$ with
$$
 z=\{t\}+a-\{y\},\qquad
 1-V(z)\ \le\ \dot y\ \le\ 1-V_-(z)+\mathbf1_{\mathbb Z}(y)
 \quad\text{almost everywhere}. \tag{2}
$$
Away from jumps this is an ordinary scalar differential equation. At an integer height the two adjacent strips have velocities differing by one. Allowing both limits, and all intermediate velocities, is important when an orbit stays near such a boundary. We need no uniqueness of a path at a jump. Adding an integer to a path preserves the rule. Paths can be concatenated at an integer time if their values agree there.

**Existence and closure.** Paths exist from every starting value and have locally uniform bounds on speed for $a$ in a compact set by (1). We give the details of the limit convention. At a noninteger time, if $(t_j,a_j,y_j)\to(t,a,y)$ and $\mu_j$ converges weakly to $\mu$ on the circle, lower limits of allowed velocities are at least the lower bound of (2), and upper limits are at most its upper bound. For a limiting argument $z$ in one strip, squeeze the moving argument between fixed $z-\epsilon,z+\epsilon$ at continuity points of $V$. At such points the bounded periodic integrand is continuous except on a $\mu$-null set, so the integrals converge. At $y\in\mathbb Z$ an additional limit $z-1$ of the argument is possible and the upper bound increases by one. This proves the claim.

On a common compact time interval, uniform limits of these paths solve (2) for the limiting data. Indeed bound all velocities in a small time neighborhood of a noninteger time by the bounds there with an arbitrarily small enlargement, integrate on shorter intervals and differentiate the limit where it is differentiable. The same argument works if the velocities were sampled at points within a vanishing distance of the local time and state. Therefore piecewise linear Euler paths, taking for example the left endpoint velocity $1-V(z)$ at the beginning of each mesh interval, have convergent subsequences giving solutions. Compactness here uses the common Lipschitz bound.

**Ordering with separated parameters.** If $a_1<a_2$ and $y_1(0)\ge y_2(0)$ then $y_1(t)\ge y_2(t)$ for every common later time. In fact on
$$
 0<y_2-y_1<a_2-a_1
$$
we have $z_1<z_2$, with $z_1<z_2-1$ when $y_2$ is integral. Monotonicity, translation of $V$ and (2) give $\dot y_1\ge\dot y_2$ almost everywhere there. An absolutely continuous difference cannot enter this strip from zero in the wrong direction.

## 3. Long-time displacement

For $n\ge1$ an integer let $U_n(a)$ and $L_n(a)$ be the largest and smallest $y(n)-y(0)$ among paths of (2), using all initial values. Reducing the starting value modulo one and using compactness gives extrema. Splitting at integer times gives subadditivity of $U_n$ and superadditivity of $L_n$. Consequently
$$
 v^+(a)=\lim_{n\to\infty}U_n(a)/n=\inf_n U_n(a)/n,\qquad
 v^-(a)=\lim_{n\to\infty}L_n(a)/n=\sup_n L_n(a)/n .
$$
For example the upper assertion follows by writing an arbitrary length as a multiple of a fixed length plus a bounded remainder.

The ordering just proved gives
$$
 U_n(a_2)\le L_n(a_1)+1\qquad(a_1<a_2). \tag{3}
$$
Translate the path with smaller parameter by an integer so that it starts at most one higher than the other. Hence $v^-(a_1)\ge v^+(a_2)$ and $v^-\le v^+$. Both functions are nonincreasing and differ at most at countably many points. Use either value between them, for example $\nu(a)=v^+(a)$. We call the common asymptotic displacement at the other points the rotation number. All integrals below ignore the exceptional values.

We record a stability property. If $\mu_j\to\mu$ weakly and $a_j\to a$, then
$$
 v^-_\mu(a)\le\liminf v^-_{\mu_j}(a_j)
 \le\limsup v^+_{\mu_j}(a_j)\le v^+_\mu(a). \tag{4}
$$
Indeed the outer bounds hold for the finite-length extrema by the compactness argument of Section 2. Use the infimum or supremum over the length. This applies even if a limiting measure acquires atoms.

## 4. The interval of zero displacement

For $\mu\ne\delta_0$ put $I(x)=\int_0^x du/V(u)$ for $x\ge0$ and
$$
 g=I(1/2)-I(\theta)-1/2 .
$$
We prove $0\le g<1/2$ below. The full sign test is
$$
 v^-(a)>0\quad(a<\theta),\qquad
 v^-(a)=v^+(a)=0\quad(\theta<a<1-g),\qquad
 v^+(a)<0\quad(a>1-g). \tag{5}
$$

To prove the middle assertion, let $z$ run from $\theta$ to $1+\theta$ by the time change $dt=dz/V(z)$. The path $y(t)=\theta+t-z(t)$, $0\le t\le1$, starts and ends at zero and is concave. It is positive in the interior, since the derivative is nonincreasing and the path is not constant. It stays below one since $V\ge1-p$ on this interval of arguments. Its maximum is $\theta+g$ since $V$ passes one at $1/2$. Thus $a+t-z(t)$ stays in $[0,1]$ for $\theta\le a\le1-g$. It solves (2) there, even during contact with an integer level, and repeats periodically. Apply (3) on the interior.

For the first assertion choose $a'$ with $\max(a,0)<a'<\theta$. Use the same time change from $a'$ over one time unit. Now $J(a')>1$ and the path $y_*(t)=a'+t-z(t)$ has endpoint $e_*>0$. It is again concave and remains below one. At parameter $a$ an integer level once attained cannot be crossed downwards, since just below that integer the argument is at most $a$ plus an arbitrarily small positive number and $V\le1$ there. In any full time unit begun at fractional height $w$, until reaching the next integer, the gain is bounded below by $y_*(t)$ at local time $t$. Indeed at a putative small negative difference from $w+y_*(t)$ in the same strip, the argument for the actual trajectory is strictly smaller than that for $y_*$, by $a<a'$ and $w\ge0$. This gives the ordering by the same derivative argument as in Section 2. It applies up to the first time the comparison itself reaches the next integer, if earlier. Thus in at most $\lceil 1/e_*\rceil+1$ whole units we gain an integer level, proving strictly positive lower speed.

For the last assertion it suffices by ordering to take $1-g<a<3/2$. An integer upper barrier cannot be crossed upwards, since just to its right the argument remains above $1/2$ and the velocity is nonpositive. Work in the strip $0<y\le1$ until reaching zero. On each unit interval, including times when $y=1$, set $z=a+\{t\}-y$. Then $\dot z\ge V_-(z)$ almost everywhere, also at $y=1$ by the upper bound of (2). Once the argument is positive and bounded away from zero it increases, so time spent traversing an interval of arguments is at most its integral of $1/V$. Values at jumps make no difference because $z$ increases at a rate bounded away from zero.

At local time $3/2-a$ we have $z\ge1/2$. The time remaining is $a-1/2>1/2-g$, whereas
$$
 \int_{1/2}^{1+\theta}\frac{du}{V(u)}
 =1-\int_\theta^{1/2}\frac{du}{V(u)}=1/2-g .
$$
This also gives $g<1/2$. Thus the next block starts with $z\ge\theta+c$ for a fixed $c>0$ unless the lower level has already been reached. Thereafter $J(z)\le J(\theta+c)<1$, forcing an increase of more than one by a uniform margin before each seam. Such an increase cannot continue inside the strip. Every path therefore loses an integer level within a uniformly bounded number of periods.

**Verification of the half-time inequality.** Choose $0\le r\le1/2$ with $I(1/2)-I(r)=1/2$. Such an $r$ exists since $V\le1$ on this half. Then
$$
 \int_r^{1/2}\frac{1-V}{V}=r,\qquad
 H=\int_0^{1/2}(1-V)=\int_{1/2}^1(V-1)
 \ge r(1-V(r))+rV(r)=r .
$$
Use monotonicity on each side of $r$ for the last bound. Since $V\le 2-p$ on $[1/2,1)$ and $V\ge2-p$ on $[1,1+r]$,
$$
 J(r)=\frac12+\int_{1/2}^1\frac{1}{V}+\int_1^{1+r}\frac{1}{V}
 \le 1-\frac{H}{2-p}+\frac r{2-p}\le1 .
$$
Thus $\theta\le r$, as required.

For $\mu=\delta_0$ a path $y(t)=t$ works at $-1<a<0$, and $y(t)=0$ at $0<a<1$. Use (3) to get $v^-(a)>0$ below zero and both speeds zero on $(0,1)$. The proof for $1<a<3/2$ still works, with $\theta=0$ and $V=1$ on $[0,1)$. This gives (5) in the degenerate case with $g=0$.

## 5. The next threshold

Define
$$
 \Phi_\mu(a)=
 \begin{cases}
 (1-\nu(a))^{-1},&\nu(a)<1,\\
 +\infty,&\nu(a)\ge1,
 \end{cases}
 \qquad
 B_\mu(A)=\int_A^{A+1}\Phi_\mu(a)\,da . \tag{6}
$$
These are nonincreasing functions with positive values, possibly infinite. There is a **unique** $\Theta(\mu)\in[\theta-1,\theta]$ such that
$$
 B_\mu(A)>1\quad(A<\Theta(\mu)),\qquad
 B_\mu(A)<1\quad(A>\Theta(\mu)). \tag{7}
$$
Indeed (5) gives the strict comparisons for $A<\theta-1$ and $A>\theta$. If two distinct arguments both had integral one, monotonicity would make $\Phi_\mu$ equal to one almost everywhere on the union of their unit intervals and the interval between them. That would give an interval of zero speed of length greater than one, impossible by (5). Taking the boundary of the upper set of costs with integral below one gives (7). This definition need not impose any value at the boundary itself. In particular $\Theta(\delta_0)=0$.

For $\mu\ne\delta_0$ we in fact have $\Theta(\mu)<\theta$. Here is one way to check that the integral cannot jump to infinity just to the left of $\theta$. We show $v^+(0)<1$. The following inequality is useful:
$$
 I(1/2)<1 . \tag{8}
$$
Use the reflected representative $\beta=1-\alpha$ in $(0,1]$, put $m_0=\int\beta=1-p$, and let $\beta'$ be its next doubled representative in $(0,1]$. Almost surely $\beta'=2\beta-\mathbf1_{\beta>1/2}$, since $\beta=1/2$ has zero mass. Then
$$
 V(u)=m_0+\Pr(\beta\le u)\quad(0<u<1/2).
$$
On $[m_0,1]$ the chord bound gives $1/V\le(1+m_0-V)/m_0$. Also $\Pr(\beta<1/2)=1-m_0$ and
$$
 \mathbb E(\tfrac12-\beta)_+
   =\tfrac12(1-m_0)-\tfrac12\mathbb E(\beta'\mathbf1_{\beta<1/2})
   >\tfrac12-m_0 .
$$
The inequality is strict since $\Pr(\beta>1/2)=m_0>0$ and $\beta'>0$. Integrating the chord bound now gives (8).

At $a=0$ consider any path from $w\in[0,1)$. An integer level once reached cannot be crossed downwards. After reaching one at time $\tau$ it gains at most $p(1-\tau)$ in the rest of the period. Indeed in the next strip the argument $z=t+1-y$ starts at $\tau$ and increases once positive, with $\dot z\ge V_-(z)$ away from the integer and $\dot z=1$ almost everywhere on a sticking part. At zero the strict bound $V_-(0)=1-p-\mu(\{0\})>0$ gives the same start. The claim follows from $V_-(z)\ge1-p$ for $z>0$. In particular the path cannot reach two.

If $w<1/2$, before reaching one the argument $z=t-y$ starts strictly above $-1/2$. It cannot decrease there since $V_-(z)\ge0$, with derivative of the argument one almost everywhere on a sticking part. Thus the speed is at most one before the crossing and strictly below one afterwards. An advance of one ending exactly at the first crossing would require $w=0$ and $y=t$ throughout, impossible at $z=0$ by $V_-(0)>0$.

If $w\ge1/2$, an advance of at least one would require a crossing at $\tau$ and then $z(1)=2-y(1)\le1-w\le1/2$ using the left time limit. The new argument increases from $\tau$ to at most $1/2$. Throughout this motion $\dot z\ge V_-(z)$ even during sticking, since $V\le1$ up to $1/2$. Therefore $1-\tau\le I(1/2)-I(\tau)<1-\tau$ by (8) and $I(\tau)\ge\tau$. This is impossible. Compactness and translation give $U_1(0)<1$. By (5) the integral at $\theta$ is strictly less than one, and it varies continuously in a neighborhood since $\theta>0$ and $\nu$ there is bounded away from one. This proves the strict inequality between the thresholds.

## 6. Continuity in the cycle distribution

The map $\mu\mapsto\Theta(\mu)$ is continuous for weak convergence of doubling-invariant measures. At $A<\Theta(\mu)$ use (4) and Fatou's inequality in (6) to get $\liminf B_{\mu_j}(A)\ge B_\mu(A)>1$. At $A>\Theta(\mu)$ choose $A'$ strictly between the two. Since $B_\mu(A')<1$, there is a point $s\in(A',A)$ with $v^+_\mu(s)<1$. By (4) and monotonicity all the integrands on $[A,A+1]$ are uniformly bounded for large $j$. Another use of (4) at almost every argument gives convergence of the integrals and hence $B_{\mu_j}(A)<1$ eventually. The two comparisons give the assertion.

This definition by a family of one-dimensional motions is independent of the finite base used to approximate the measure. The [transfer to the integer recurrence](CubeThreshold.md) uses two different time scales. Equation (2) describes the first, and (6) measures passage time on the second.
