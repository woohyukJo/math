# What the second moment controls in a return

**Status.** Hand estimates for [MiddleDepth](../rivers/MiddleDepth.md). The numerical inequalities have a [rational check](../rivers/verify_middle_depth.py). They use no list of phase representatives.

Let $b\ge2^{21}$, $D=b-1$ and let $\alpha_i$ run through a nonzero stable doubling cycle modulo $D$, divided by $D$. Write $\ell$ for its period, $P=b/\ell$, $\Gamma=P/\sqrt b$, and
$$
 f(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),
 \qquad e(z)=f(z)-(1/2-z),\qquad d=\|e\|_\infty .
$$
The function $e$ has period one and mean zero. By [CosetEnergy, (2)–(3)](CosetEnergy.md),
$$
                       \|e\|_2\le E=\Gamma/\sqrt{12}.
$$
Indeed the nonzero Fourier coefficients of the centered fractional part have magnitude $1/(2\pi|k|)$. Apply the prefix bound for their phase multipliers with the decreasing weights $k^{-2}$ and use Parseval. The bound includes the unsmoothed empirical field.

[ReflectionEnergy](ReflectionEnergy.md) gives the same mean square estimate and the stronger uniform maximum bound $d\le\Gamma^{2/3}/2$ in the range used here.

## 1. From the mean square to the largest deviation

For $0<\Gamma\le1/2$ put $x=(\Gamma/2)^{2/3}$. We claim
$$
                   \boxed{\quad d\le x-.24x^2.\quad}               \tag{1}
$$
The reason for the quadratic term is that a large deviation on one side requires an opposite contribution elsewhere.

For every $0\le t\le1-d$, the integral of $(e+t)^2$ or $(e-t)^2$ is at least $(d+t)^3/3$. Indeed $e(z)-e(z-u)\le u$ for $u\ge0$. At a positive extremum take the interval to its left and at a negative one the interval to its right, using limits for one-sided extrema. Integrate the square of the resulting linear lower bound in magnitude. Both integrals equal $\|e\|_2^2+t^2$. Write $d=s-s^2/2$ with $0\le s\le1$, and take $t=s^2/2$. This gives
$$
                         s^3(4-3s)\le\Gamma^2 .
$$
Let $s_*$ satisfy equality on $[0,1]$. The left side is increasing, so $s\le s_*$ and $s_*\ge x$. Now $(1-u/2)/(1-3u/4)^{1/3}$ decreases on this interval. Consequently
$$
 d\le s_*-s_*^2/2
       \le x\,\frac{1-x/2}{(1-3x/4)^{1/3}}\le x(1-.24x).
$$
For the last step cube both sides. After removing the positive factor $x$ the difference is $.03-.0372x-.018424x^2+.010368x^3>0$ for $0<x\le.4$.

## 2. The first sign interval

Let $G=Rf$, with sign endpoints $p_1,q_1$ and width $d_1=1+p_1-q_1$ as in [RotationIteration](RotationIteration.md). Write $p_2,q_2$ for the endpoints of $RG$. Take $B=2^{21}$, with $48\le P\le256$ at $b\ge B$ and also $40\le P\le48$ at $b\ge2B$. We will use
$
     d\le d_b(P)=\tfrac12(P^2/b)^{1/3}<.158,\quad
     .048<p_1<.125,\quad .087<d_1<.181,\quad q_2-1>-1/16 .          \tag{2}
$
The first estimate is [ReflectionEnergy](ReflectionEnergy.md). The inequalities $q_2\ge q_1>15/16$ and $d_1<.181$ are from [RotationIteration](RotationIteration.md), [SignedEntrance, Section 3](../rivers/SignedEntrance.md) and [EightRotations](EightRotations.md).

For $u=z+1/2>d$ put $\phi(z)=1/(1-f(z))$. Then
$$
 \phi(z)=\frac1u+\frac{e(z)}{u^2}
                   +\frac{e(z)^2}{u^2(u-e(z))}.
$$
In the integral on $[z,z+1]$, subtract the mean of the weight in the middle term and use Cauchy–Schwarz. The standard deviation of $(u+t)^{-2}$ on $0\le t\le1$ is $1/\sqrt{3u^3(u+1)^3}$. Thus the integral lies between
$$
   \log(1+1/u)-r,\qquad
   \log(1+1/u)+r+\frac{E^2}{u^2(u-d)},\qquad
                       r=\frac{E}{\sqrt{3u^3(u+1)^3}} .
$$
At $u=.548,.625$ these bounds place the integral above and below one respectively, even at $E=.0511$ and $d=.158$. Here and below the decimal bound on $E$ is rounded upwards. This proves the bounds on $p_1$.

Write $A(v)=v-\log(1+v)$ and $z_0=.5+p_1$. On any interval of length at most one the absolute integral of $e$ is at most $E/2$, by subtracting the length from its indicator before Cauchy–Schwarz. As in [RotationAreas, Section 1](RotationAreas.md) this gives
$$
 A(z_0)-.38E-1.2E^2 \le d_1\le
           A(z_0)+\frac{E}{2(1-d)^2}+\frac{d^2}{2(1-d)} .           \tag{3}
$$
For clarity, $d_1$ is the integral of $1-\phi$ from the last zero of $f$ to $1+p_1$, including the sign change when $f$ jumps across zero. For the lower bound start at $1/2$ and apply Cauchy–Schwarz to the centered weight $(1+t)^{-2}$ on $0\le t\le z_0$, extended by zero through one before centering. Its variance is
$
        \frac{1-(1+z_0)^{-3}}{3}-\left(\frac{z_0}{1+z_0}\right)^2<.38^2 .
$
Indeed it decreases from $z_0=.548$ onwards. The quadratic term costs at most $E^2/(1-d)<1.2E^2$. For the upper bound drop the quadratic contribution, start the primitive at the sign change in $[.5-d,.5+d]$ and allow $d^2/(2(1-d))$ for the affine integral up to $1/2$. This argument uses no smoothness at jumps. The lower estimate gives $d_1>.087$. The simpler pointwise estimate $d_1\le A(z_0+d)$ follows by integrating the positive part of $1-1/(z+.5+d)$.

## 3. A stronger descending expansion

Here is a useful property of any nonincreasing field with $f(z+1)=f(z)-1$. In the inverse-time calculation for a descending trajectory, suppose a period without a hit takes the argument from $p_1+u$ to $p_1+1+u'$, $u>0$. As in [ReturnSeparation, Section 1](ReturnSeparation.md),
$$
               \int_{p_1+1}^{p_1+1+u'}\phi
                             \ge\int_{p_1}^{p_1+u}\phi .
$$
Since $\phi(z)-\phi(z+1)=\phi(z)\phi(z+1)$ above $p_1$, first $u'\ge u$, then
$$
 (u'-u)\phi(p_1+1+u)
     \ge\int_{p_1}^{p_1+u}\phi(z)\phi(z+1)\,dz
     \ge\phi(p_1+1+u)\int_{p_1}^{p_1+u}\phi(z)\,dz .
$$
Thus
$$
 \boxed{\quad u'\ge u+\int_{p_1}^{p_1+u}\phi(z)\,dz
               \ge u+\log(1+u/v),\qquad v=z_0+d .\quad}            \tag{4}
$$
Only the last bound uses the comparison to the affine field. In particular the first bound alone gives $u'\ge2u$ through $u=1$ if $\int_{p_1}^{1+p_1}\phi=1$.

Set $u_0=z_0-d$ and $a=v/(1+v)$. Since $\log(1+x)\ge x/(1+x/2)$ for $x\ge0$, (4) gives
$$
             1/u'\le a/u+1/(2(1+v)^2).
$$
At cost $q_1+s$, $0<s\le.1$, the first descending period from an integer gives excess at least $(1+u_0)s$ unless the lower integer is reached. This is the initial period of [FirstDrop](FirstDrop.md) or [CoupledRange, Section 3.1](../rivers/CoupledRange.md). Indeed $q_1+s<1.5-d$, and after the first possible wait the time excess at $1+p_1$ is at least $s$. Repeating the reciprocal inequality gives a hit by period $j$ if
$$
     \frac{a^{j-1}}{(1+u_0)s}+\frac{1-a^{j-1}}{2(1+v)}<1
                         \quad\text{and}\quad s<d_1 .
$$
In fact the excess required is $1+s-d_1<1$. Repeating from successive integers proves a magnitude at least $1/j$. Strict tests also give this for the left limit at the displaced cost.

### A common drop for every matched velocity

Define
$$
 \begin{aligned}
  x_c&=1.21/P+60/b,\qquad x_g=2.8/P+60/b,\\
  L&=(1+u_0)/v,\quad
  R_j=\max\left(\frac1{L^j-1},\frac{B_{j-1}(v)}{1.548-d}\right),\\
  B_3(v)&=.215v-.053,\qquad B_7(v)=.018(v-.48).
 \end{aligned}
$$
The first radius in the maximum is the positive one of CoupledRange. For the second radius use the preceding calculation, since for $n=3,7$ on $.548\le v\le.784$,
$$
               \frac{2(1+v)v^n}{(1+2v)(1+v)^n+v^n}\le B_n(v).
$$
The [check](../rivers/verify_middle_depth.py) multiplies out the positive denominator and tests the coefficients in the Bernstein basis on that interval, as in [TemporalPrimitive](TemporalPrimitive.md).

We have
$$
       R_4<.1,\qquad R_4+R_8+2x_c<d_1,\qquad .5-d-2x_g>1/4 .
                                                                    \tag{5}
$$
To verify the middle inequality use (3) with the tangent to $A$ at $.548$ and $E\le.0511 P/256$. On $[48,256]$ take $d=d_B(P)$ and $.548\le z_0\le.625$. On $[40,48]$ use $d_{2B}(P)$ and $.577\le z_0\le.625$ by Section 4 below. It suffices to test both endpoints in $z_0$ and $\log P$. Indeed the error bound is increasing and convex in $\log P$. For fixed $z_0$ the two radii are increasing convex functions of $d$. For fixed $d$ the powers $(v/(1+u_0))^j$ are convex in $z_0$ by $(j-1)(1-2d)>2v$. The second entry in each maximum is affine in $z_0$. Taking the maximum preserves convexity. At $P=48$ it suffices to check the larger deviation allowance and the wider $z_0$ interval.

Suppose $F$ is a nonincreasing right-continuous field between the two translates of $G$ by $x_c$ through arguments of magnitude $1.18$, and by $x_g$ globally. Then
$$
           F(z)-F_-(z+1+\theta)\ge1/4\qquad(\theta>0).
$$
Indeed by (5) the two expansion radii can be increased slightly while staying below $.1,d_1$. All four displaced points at distance $R_j+x_c$ from the corresponding endpoints lie inside the central range, since $p_1<.125$ and $q_1<1.125-.087$. Use the two-radius argument for opposite weak signs and the last bound in (5) for equal strict signs as in CoupledRange.

Writing bars for the sign data of $RF$, we also obtain
$$
        \bar p_2\le p_1+x_c<.156,\quad
        \bar q_2\ge q_2-x_c,\quad \bar d_2<.066 .                  \tag{6}
$$
The endpoint integrals fit the central range since $q_1-1\le p_2\le p_1$. For the width use $(d_1+2x_c)(1+2d+2x_g)/4$ as in (7) there. To check the product put $X=d_1+2x_c$, $Y=1+2d+2x_g$. It suffices that $X+.16Y<.41$ by the arithmetic-geometric mean inequality. Through $P=128$ use $d_1\le A(.625+d)$, then use $d_1<.181$. The upper bounds are convex in $\log P$ on each interval, so only $40,48,128,256$ are required.

## 4. A lower endpoint for the longest matched periods

We use the following constants, with the smaller radix bound restricted as in Section 2.

| $P$ | Minimum $b$ | $d$ below | $E$ below | $u<z_0<v$ | $d_1<w$ | $q_2-1$ above |
|---|---:|---:|---:|---|---:|---:|
| $[40,48]$ | $2B$ | .042 | .00677 | $(.577,.587)$ | .130 | $-.007$ |
| $[48,56]$ | $B$ | .058 | .0112 | $(.573,.591)$ | .135 | $-.018$ |

The first two estimates follow from (2) and the mean square. The integral test of Section 2 at $u,v$ gives the next estimate, and (3) gives the bound by $w$.

Use the two areas of [RotationAreas, (4)](RotationAreas.md). For $X=p_1-p_2$ and $Y=d_1-X$,
$$
        d_2=\int_0^X\frac{G(p_1-s)}{1-G(p_1-s)}\,ds
            =\int_0^Y\frac{-G(q_1+s)}{1-G(q_1+s)}\,ds .
$$
This follows directly from RotationIteration since $p_2\ge q_1-1>-1/16$ and $G_-(p_2)\le .5+d+1/16<1$.

Take the corresponding line below.

| $P$ | $s_4$ | $s_5$ | $s_6$ | $t$ | $X_*$ |
|---|---:|---:|---:|---:|---:|
| $[40,48]$ | .029 | .012 | .005 | .050 | .066 |
| $[48,56]$ | .034 | .014 | .006 | .045 | .074 |

The positive expansion factor is at least $L=1+(1-2d)/(v+d)$. We have $(L^i-1)s_i>1$, so the positive speed at distance $s_i$ is at least $1/i$. The magnitude of the negative velocity is at most $1/2$ through $w$ and at most $1/3$ through $t$. Indeed for $H=1+(1+2d)/(u-d)$,
$$
 H^j(1+v+d)\left(s+\frac{s^2}{2(1-s/3)}\right)<1+s-w
      \qquad ((j,s)=(1,w),(2,t)).
$$
The calculation of RotationAreas, (3), applies with these constants. Departure from the upper integer has positive time fraction since $q_1+w<1.5-d$. It gives initial excess at most $(1+v+d)(\exp s-1)$, followed by a factor at most $H$ per complete period. At jumps the inverse-time identities still hold, since $1-f$ is bounded below by a positive constant above $p_1$. At departure use the last point of the sign change, allowing a jump across zero. The left side divided by the right side increases with $s$, so the tests suffice on the full intervals.

If $X\ge X_*$ the first area is at least
$$
        (X_*-s_4)/3+(s_4-s_5)/4+(s_5-s_6)/5
                     >(w-X_*)/3-\min(w-X_*,t)/12 ,
$$
whereas $Y<w-X_*$ bounds the second by the right side. Thus $X<X_*$. The second integral gives $d_2\le Y/3-\min(Y,t)/12$. Use $Y\le w-X$. Since $X$ plus this upper bound increases with $X$, we have
$$
             q_2-1>u-.5-X_*-(w-X_*)/3+\min(w-X_*,t)/12 .
$$
This proves the last column in the first table. $\square$
