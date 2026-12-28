# Linear speed margins for every iterate of the rotation operator

**Status.** Uniform hand argument for the limiting operator. No assumption on the length or the distribution of a finite doubling cycle is needed. The proof controls both signs, even when the averaged velocity has jumps.

Use an arbitrary doubling-invariant probability measure on the circle. Write $f_0(s)=\int(\alpha-\lfloor s+\alpha\rfloor)\,d\mu(\alpha)$ and $f_{j+1}=R f_j$ as in [RotationIteration](RotationIteration.md). At parameter $a$ the operator uses the velocities of
$$
 z=\{t\}+a-\{y\},\qquad
       f_j(z)\le\dot y\le f_{j,-}(z-\mathbf1_{\mathbb Z}(y))
                  \quad\text{almost everywhere}.                  \tag{1}
$$
Use the right-continuous representative for each $f_j$ and write $f_{j,-}$ for its left limit. The positive and negative velocity thresholds are $p_j,q_j$, with common limiting cost $\Lambda=\lim p_j=\lim(q_j-1)$.

**Theorem.** For every $j\ge0$ and $0<r\le1$,
$$
 \boxed{\qquad
        f_j(\Lambda-r)\ge\frac{r}{512\cdot2^j},\qquad
        f_{j,-}(\Lambda+1+r)\le-\frac{r}{512\cdot2^j}.
           \qquad}                                                \tag{2}
$$
At a fixed distance $r$ the estimate in [RotationMargins, (1)](RotationMargins.md) uses $(r/(32(j+1)))^{j+1}$ for small $r$. In (2) the margin occurs only once. The reason is that a full time period beginning farther into a spatial strip permits a larger gain. We count time periods by the reciprocal of that distance.

## 1. Starting estimates and radii

We have $-1/8\le\Lambda\le1/6$ by [BroadRows, Section 2](../rivers/BroadRows.md). At $j=0$ take $R_0=1/3$ and $c_0=1/2$. For $0<r\le R_0$ the bounds are
$$
            f_0(\Lambda-r)\ge c_0r,\qquad
            f_0(\Lambda+1+r)\le-c_0r .                             \tag{3}
$$
We give the endpoint details extending the initial signs of RotationMargins. A point mass at zero gives $f_0(s)=-\lfloor s\rfloor$. Otherwise use $f_0(s)\ge-s$ when $\Lambda\le r/2$. If $\Lambda>r/2$, the half-time point $u\ge p_1\ge\Lambda$ of [UnitRotation](UnitRotation.md) satisfies
$$
           u=\int_u^{1/2}\frac{f_0(s)}{1-f_0(s)}\,ds.
$$
Thus $f_0(\Lambda-r)\ge2u/(1+2u)\ge r/2$, trivially also when the value is at least one. On the other side use $f_0(s)\le1-s$ when $\Lambda\ge-r/2$. Otherwise $g=1-q_1\ge-\Lambda>r/2$ and
$$
             g\le\int_{1/2}^1\frac{-f_0(s)}{1-f_0(s)}\,ds .
$$
On the last $g$ units of this interval the integrand is at most $1/2$. On the rest it is at most $-f_0(\Lambda+1+r)$ by monotonicity. This proves (3).

For $j\ge1$ put $R_j=1-2^{-j}$. In the step from $j$ to $j+1$ abbreviate
$$
         p=p_j,\quad q=q_j,\quad p'=p_{j+1},\quad q'=q_{j+1},
         \quad R=R_j,\quad f=f_j.
$$
The following inequalities hold:
$$
        \Lambda-R+1\ge p,\qquad p'+R\le q,\qquad
                   \Lambda+1+R\le q+1 .                            \tag{4}
$$
For $j\ge1$ use $p-q+1\le2^{-j}$ by [GeometricThreshold](GeometricThreshold.md), $q-1\le\Lambda\le p'\le p$. At $j=0$ use $p_0\le1/2\le q_0$, $p_1\le1/6$ and the displayed bounds on $\Lambda$.

## 2. Gain during a full period

Suppose (3) holds for $f=f_j$ with constant $c=c_j\le1/2$ throughout $0<r\le R$. Define
$$
 k=\frac{c}{2(1+c)},\quad
 \phi(s)=\frac1{1-f(s)}\ \ (f(s)<1),\quad
 \phi(s)=+\infty\ \ (f(s)\ge1),\quad
 B(z)=\int_z^{z+1}\phi(s)\,ds .
$$
By Section 2 of RotationIteration, $B(z)>1$ below $p'$, $B(p')\le1$, and $\int_q^{p'+1}\phi=q'-q$. For $u>0$ and $m=\min(u,R)$,
$$
 \begin{split}
            B(\Lambda-u)&\ge1+c m^2/2,\\
                     B(p'+u)&\le1-k m^2 .                          \tag{5}
 \end{split}
$$
For the first inequality use monotonicity to begin at $\Lambda-m$. Integrate the difference $\phi(s)-\phi(s+1)$ from there up to $\Lambda-\eta$ and then take $\eta\downarrow0$. Here $\phi(s)\ge1+c(\Lambda-s)$ while $\phi(s+1)\le1$ almost everywhere by (4). Use $B(\Lambda-\eta)>1$. If the first integral is infinite the result already holds. This proof also covers $B(\Lambda)<1$ at a jump. For the second inequality use $s=p'+v$, $0<v<m$. Now $\phi(s)\ge1$ by (4), and $\phi(s+1)\le1/(1+cv)$ since $p'\ge\Lambda$. Their difference is at least $cv/(1+c)$. Integrate and use monotonicity again.

**Positive motion.** Fix $a=\Lambda-r$, $0<r\le R$. Attained integer levels cannot be crossed downwards, since just below such a level the argument in (1) is strictly below $p$. In a time period starting at fractional height $w$ take $u=r+w$. Unless the next integer is attained during that period, the net increase is at least
$$
                          k\min(u,R)^2 .                            \tag{6}
$$
Indeed the strip estimate of RotationIteration for a starting argument $z_0=a-w$ gives gain at least $1-1/B(z_0)$ with $1/\infty=0$. To see the endpoint convention, compare $z=z_0+t-(y(t)-y(0))$ in local time with a starting argument $A>z_0$ tending down to $z_0$. On excursions above $A$ the integral of $\phi$ from $A$ to $z$ is at most the elapsed time, by the chain rule and $\dot z\le1-f(z)$. Use $A$ with $f_-(A)<1$. If no such $A$ occurs arbitrarily close, $z$ cannot rise through the intervening interval and the gain is at least one. Otherwise the average of $\phi$ on an initial part of $[A,A+1]$ is at least $B(A)$ and $B(A)>1$ for close $A$. Pass to the limit using monotone convergence on the translated interval. The first bound of (5) gives (6).

**Negative motion.** Fix $a=\Lambda+1+r$. Attained integer levels cannot be crossed upwards, since just above the level the argument exceeds $q$. Use $0<y\le1$ until the next integer below is attained and write $z=a+t-y$ within a period, including at $y=1$. Then $\dot z\ge1-f_-(z)$. At the first full period end either the lower level has been attained or the argument at the next start satisfies
$$
                              z_{\rm new}\ge p'+r .                  \tag{7}
$$
In fact take $t_0=1+q-a+\eta$ for arbitrarily small $\eta>0$, in $(0,1)$ by (4) and $a>q$. Then $z(t_0)\ge q+\eta$. Reaching $p'+1$ takes at most $q'-q$ further units of time, using the integral above and the increasing argument. After that level the speed of $z$ is at least one. Subtracting one at the seam gives $z_{\rm new}\ge p'+a-q'-\eta$, which proves (7) since $q'\le\Lambda+1$.

On any subsequent full period with $u=z(0)-p'\ge r$, the argument advances by one within $B(p'+u)$ units of time, unless the lower level of $y$ is reached first. Indeed $f_-(s)<1$ above $p'$ by the strip argument of RotationIteration. Beyond this advance the argument exceeds $q$ and its speed is at least one. Thus (5) gives the same increase (6) in $u$ at the next seam, now measuring a decrease of height.

## 3. Counting periods

On either side begin at $u\ge r$ and use (6) until the required integer is reached. While it is not reached we have $u\le1+r$, using $\Lambda\le p'$ on the negative side. On a full step starting below $R$ the reciprocal of $u$ decreases by at least
$$
                         \frac{k}{1+ku}\ge\frac{k}{1+k}.
$$
Ignore at most one step going across $R$. Once above or at $R$ every full step gains at least $kR^2$. Including an initial partial period, the preparation in (7), the transition step and a final period, one strip takes at most
$$
 \begin{split}
 4+\frac{1+k}{k}\left(\frac1r-\frac1R\right)
                 +\frac{1+r-R}{kR^2}
       &\le 4+\frac{1+k}{k Rr}
        \le\frac{1+5k}{k Rr}.                                     \tag{8}
 \end{split}
$$
For the first inequality multiply the two variable terms by $kr/(1+k)$ and use $0<r\le R\le1$. The resulting quadratic $1-r/R+r(1+r-R)/R^2$ is at most $1/R$ by convexity. The time bound works for a partial initial strip too. Reapply it at consecutive integer hits, using the one-way barriers. After division by elapsed time and passage to the limit, both speed magnitudes are at least
$$
                             \frac{cRr}{2+7c}.
$$
Taking the required one-sided limits in the parameter preserves these bounds by continuity of the right side in $r$.

By monotonicity we can enlarge the radius to $R_{j+1}$ with the choice
$$
           c_{j+1}=\frac{c_j R_j^2}{(2+7c_j)R_{j+1}} .             \tag{9}
$$
Here the induction inequalities as in (3) use the right-continuous representatives. Left limits in the negative estimate follow by approaching from smaller positive $r$. We have $c_1=2/99>1/50$, $c_1<1/49$ and $c_{j+1}\le c_j/2$. Thus for $j\ge1$,
$$
  2^j c_j=2c_1\frac{R_1}{R_j}
          \prod_{l=1}^{j-1}\frac{R_l}{1+7c_l/2}>\frac1{256}.
$$
Indeed $\prod_{l\ge1}(1-2^{-l})\ge1/4$ by separating the first factor and using the sum of the remaining deficits, and $\sum_{l\ge1}7c_l/2<1/7$. The product of the reciprocal factors is at least one minus this sum. Since $R_j\ge1/2$, extending the radius to one costs at most a factor of two. Section 1 covers $j=0$ directly. This proves (2). $\square$

## 4. An initial part of a period

For $0<r\le1/3$ the positive proof also gives a trajectory $Y$ starting from zero with
$$
    \dot Y(t)\le f_{j,-}(\Lambda-r+t-Y(t)),\qquad
          \frac{r^2}{2048\cdot2^j}\,t\le Y(t)\le t
                         \quad(0\le t\le1).                        \tag{10}
$$
For $f_{j,-}(\Lambda-r)\ge1$ take $Y=t$. Otherwise use the first integral of (5) with $c=1/(512\cdot2^j)$ on this radius and the inverse-time construction of [RotationMargins, (2)](RotationMargins.md). The initial segment average of $\phi$ gives $Y(t)\ge (1-1/B(\Lambda-r))t$. This proves (10), including endpoints.

These bounds concern a continuous limiting model. An error estimate for the integer comparisons is still required before applying them to a physical drift. The [rational checks](verify_linear_margins.py) cover the counting constants, the loss in extending a radius, and the product in (9).
