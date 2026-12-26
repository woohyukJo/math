# Iterating the rotation construction

This note defines a continuous function $\Lambda$ of a doubling-invariant probability measure on the circle. It is the limit of the digit thresholds, beginning with the two-digit threshold of [CycleThreshold](CycleThreshold.md) and the three-digit threshold of [UnitRotation](UnitRotation.md). The application to **all depths at once** is in [AllDepthThreshold](AllDepthThreshold.md). A fixed positive margin in normalized cost will be essential there.

## 1. One application of the operator

Use a nonincreasing right-continuous real function $f$ on $\mathbb R$. Write $f_-$ for the limit from the left. For a real parameter $a$ consider absolutely continuous paths with
$$
 z=\{t\}+a-\{y\},\qquad
 f(z)\le\dot y\le f_-(z-\mathbf1_{\mathbb Z}(y))\quad\text{almost everywhere}. \tag{1}
$$
The upper value at an integer allows the limit from the preceding strip. The function $f$ need not have any rule under integer translation. Define $v^\pm(a)$ from the extreme displacements over $n$ full periods, divided by $n$ and taken to the limit as in [UnitRotation, Sections 2–3](UnitRotation.md). Define
$$
 (Rf)(a)=\lim_{\eta\downarrow0}v^+(a+\eta).
$$
We use right-continuous representatives throughout.

Here are the details needed for the extension to general $f$.

* Local bounds on speed give compactness. At noninteger times, along converging time and position pairs the lower velocity has lower limit at least the stated lower value, and the upper velocity has upper limit at most the stated upper value. This also works for converging parameters and functions $f_j$ converging to $f$ at its continuity points, by squeezing between two such points. Piecewise linear Euler paths give existence from every initial state. Integrating in small neighborhoods at differentiability points of a limit gives closure, as in UnitRotation.
* For $a_1<a_2$, a lower path at $a_1$ starting no lower than an upper path at $a_2$ stays no lower. Here "lower path" means that only the lower bound on velocity in (1) is imposed, and likewise for the upper bound. If $0<y_2-y_1<a_2-a_1$, the arguments obey $z_1<z_2-\mathbf1_{\mathbb Z}(y_2)$. Thus $\dot y_1\ge\dot y_2$ almost everywhere in that strip. This proves the order assertion.
* Denote the extreme displacements by $U_n,L_n$. Splitting at integer times gives $v^+=\inf_n U_n/n$ and $v^-=\sup_n L_n/n$ by subadditivity and superadditivity. Translating the starting height by an integer gives $U_n(a_2)\le L_n(a_1)+1$. In particular $v^-\le v^+$ agree outside a countable set, $Rf$ is nonincreasing, and the finite-length compactness gives the following stability. If $f_j\to f$ at continuity points of $f$, then $Rf_j\to Rf$ at continuity points of $Rf$. Indeed the finite extrema give the outer bounds $v^-(a)$ and $v^+(a)$ on limiting speeds at parameter $a$, also along varying parameters tending to $a$. Both values at a continuity point of $Rf$ equal $Rf(a)$ by the ordering. Right limits in the definition can be approximated by parameters arbitrarily close to $a$.

## 2. The sign interval

Suppose $f$ is positive below $p$, zero on $(p,q)$ and negative above $q$, where
$$
 p\le q\le p+1.
$$
We allow $p=q$. Put
$$
 \phi(s)=
 \begin{cases}
 1/(1-f(s)),& f(s)<1,\\
 +\infty,& f(s)\ge1,
 \end{cases}
 \qquad B(a)=\int_a^{a+1}\phi(s)\,ds .
$$
There is a unique $p'\in[q-1,p]$ with $B(a)>1$ for $a<p'$ and $B(a)<1$ for $a>p'$. Indeed $\phi$ is nonincreasing. Below $q-1$ the integrand is at least one and strictly larger on a positive length. Above $p$ the opposite holds. Two different arguments with integral one would force $\phi=1$ almost everywhere on an interval of length greater than one. We do not need equality at $p'$.

**Proposition.** The sign interval for $Rf$ is $(p',q')$ with
$$
 m'=\int_q^{p'+1}(1-\phi(s))\,ds,\qquad q'=p'+1-m'. \tag{2}
$$
In particular $q'\ge q$ and $q'-p'\le1$. Endpoint values do not enter this statement.

### Zero speed

For every $s>p'$ one has $f(s)<1$ by the finiteness at arguments strictly above $p'$. By a decreasing limit of the argument,
$$
 T=\int_{p'}^{p'+1}\phi(s)\,ds\le1.
$$
If $T<1$ then $f_-(p')\ge1$, since otherwise the integral would vary continuously in a neighborhood. Also $f(p')\le1$ by right continuity. Start $z$ at $p'$, wait there for $1-T$ units of time, then run up to $p'+1$ with time element $\phi(z)\,dz$. This is an absolutely continuous motion, since $\phi$ is bounded below by a positive number on this interval. After the wait its derivative is $1-f(z)$ almost everywhere. The possible discontinuity levels cost no time during the increasing motion.

Put $y(t)=p'+t-z(t)$ on $[0,1]$. This function is concave with endpoints zero since $1-f$ is nondecreasing, and any waiting part has slope one for $y$. Its maximum is $m'$ by measuring the descent after $z=q$. The bound $m'<1$ follows from the positive lower bound on $\phi$ and $p'+1-q\le1$. For $p'\le a\le q'$ translate the height to $a+t-z(t)$, which stays in $[0,1]$. It solves (1), including on the wait and any contact interval with the endpoints of the strip. Repeating periodically and using the ordering gives zero speed in the interior.

### Positive speed

Let $a<p'$. An integer level once attained cannot be crossed downwards since just below it the largest possible argument is at most $a$ plus an arbitrarily small positive number, strictly below $p$.

In one time period start at fractional height $w$. If the next integer has not yet been reached, put $u=A+t-(y(t)-w)$ with $a<A<p'$ and reduce the starting integer part to zero. Then
$$
 u'\le 1-f(u)
$$
since the argument of the lower bound of (1) is $t+a-y(t)<u$. If $f\ge1$ on $(a,p')$, the trajectory gains at least at speed one until it reaches the next integer, by considering an initial segment on which $u<p'$. Otherwise choose $A$ with $f_-(A)<1$. On any excursion above $A$ we have
$$
 \int_A^{u(t)}\phi(s)\,ds\le t.
$$
This follows from the chain rule for a Lipschitz primitive there. On the countably many discontinuity levels the derivative of the composition is zero almost everywhere on each level set. Since $B(A)>1$, $u(t)$ stays below $A+1$ and $y(t)-w\ge t(1-1/B(A))$ by monotonicity of $\phi$. This inequality is immediate if $u(t)\le A$. In particular there is a fixed positive gain per full period until the next integer is attained. Beginning anew at the next whole time unit proves $v^-(a)>0$.

### Negative speed

Let $a>q'$. No integer can be crossed upwards since just above it the argument is greater than $q$. Until descending to the next integer work in $0<y\le1$, with $z=a+t-y$ on each unit time interval. Then
$$
 \dot z\ge1-f_-(z)
$$
even at $y=1$. Above $p'$ this forces increase, and the time to traverse any compact interval there is at most its integral of $\phi$.

First we show that, if no descent to zero has yet occurred, a new time unit begins with $z\ge p'+c$ for some fixed $c>0$. If $a>q+1$ this already holds at every unit start. For $q'<a\le q+1$, take local time $1+q-a+\eta$, with a sufficiently small $\eta>0$. We have $z\ge q+\eta$ and the time remaining is
$$
 a-q-\eta> q'-q=\int_q^{p'+1}\phi .
$$
Therefore $z$ passes $p'+1$ with a fixed margin before the seam. At subsequent unit starts $z\ge p'+c$, so $B(z)\le B(p'+c)<1$. The increase before each seam exceeds one by a uniform margin, since $\phi$ is bounded above there. This is impossible for arbitrarily many periods inside one strip. Thus $v^+(a)<0$. This proves (2). $\square$

## 3. A common limit of the thresholds

For a doubling-invariant measure $\mu$ on the circle start at
$$
 f_0(s)=1-V_\mu(s)=\int(\alpha-\lfloor s+\alpha\rfloor)\,d\mu(\alpha),
 \qquad f_{j+1}=R f_j .
$$
Write $p_j,q_j$ for their sign endpoints. By [UnitRotation, Section 1](UnitRotation.md),
$$
 0\le p_0\le1/2\le q_0\le1,
$$
including the possible point mass at zero. The first operation gives $p_1=\theta$ there, and the next gives $p_2=\Theta(\mu)$, the three-digit threshold. Indeed the operator at $f_0$ agrees with that note because $V(s-1)=V(s)-1$.

The intervals $[q_j-1,p_j]$ are nested and shrink to a single number. To see this, $f_0(s)\ge -s$ and induction on the minimum velocity in (1) gives $f_j(s)\ge-s-j$. In particular on $[q_j,p_{j+1}+1]$ we have $-(j+2)\le f_j\le0$ except possibly at endpoints. Thus (2) yields
$$
 \begin{aligned}
 1+p_{j+1}-q_{j+1}
 &\le\frac{j+2}{j+3}(p_{j+1}+1-q_j)\\
 &\le\frac{j+2}{j+3}(1+p_j-q_j).
 \end{aligned}
$$
Consequently
$$
 \boxed{\quad q_j-1\le\Lambda(\mu)\le p_j,\qquad
                 1+p_j-q_j\le\frac{2}{j+2}.\quad} \tag{3}
$$
For $\mu=\delta_0$ the first interval is already a point and $\Lambda=0$. [GeometricThreshold](GeometricThreshold.md) improves the length bound in (3) to $2^{-j}$ for every invariant distribution, and $4^{-j}$ for uniform measure.

The function $\Lambda$ is continuous for weak convergence of the measures. First, $f_0$ converges at continuity points of the limit by the periodic integrand. At higher iterations use the stability in Section 1. At each application the boundary $p'$ depends continuously on such convergence of the input functions. For fixed $A<p'$ use Fatou's inequality to retain $B(A)>1$ eventually. For $A>p'$ choose $A'<A$ with $B(A')<1$. At some continuity point between $A'$ and $A$ the limiting $f$ is below one. Monotonicity then bounds all integrands uniformly on $[A,A+1]$, so $B(A)<1$ persists. Thus every $p_j$ with $j\ge1$ is continuous. The uniform error in (3) gives continuity of their limit.

## 4. Why a finite number of scales suffices with a margin

If a normalized cost $a$ is strictly above $\Lambda$, choose $j$ with $p_{j+1}<a$. For this $j$ the time integral through a full unit of the argument at cost $a$ is strictly less than one. This gives a bound on the comparison by [DigitScales](DigitScales.md).

If $a<\Lambda$, choose $j$ large enough that
$$
 a<p_j,\qquad a+1<q_j .
$$
The lower velocity $f_j(\{t\}+a-\{y\})$ is then nonnegative everywhere, and bounded below by a fixed positive number for a fixed initial portion of every unit of time. Both properties persist on a small neighborhood of $a$. In [AllDepthThreshold](AllDepthThreshold.md) the first property controls a deficit across a high carry, and the second makes progress uniform once the next clock block begins. All uses of scaling take the number of scales fixed **before** the base tends to infinity.
