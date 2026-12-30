# A Poisson integral for the maximum over phase orbits

**Status.** Hand inequality. It bounds a lattice sum for all real slopes in an interval by one integral at its extreme slope. No arithmetic condition on the partition in this lemma is needed. In the application the sets in the partition are doubling orbits of spatial frequencies.

Let $\mathcal K$ be a finite set of nonzero signed integers, partitioned into classes $C$. Give each $k$ a weight $a_k\ge0$. For $z=x+\mathrm i y$ in the upper half-plane write
$$
        p_z(u)=\frac{1}{\pi}\frac{y}{(u-x)^2+y^2},\qquad
        z_k(x,y)=kx+\mathrm i |k|y.
$$
Consider
$$
    \mathcal M(x,y)=\int_{\mathbb R}\max_C
                 \sum_{k\in C}a_k p_{z_k(x,y)}(u)\,du .
$$
The maximum is taken **inside** the integral. Different classes can dominate at different locations.

## 1. The largest slope suffices

For $|x|\le H$, $y>0$,
$$
                     \mathcal M(x,y)\le\mathcal M(H,y).             \tag{1}
$$
Indeed it is invariant under simultaneous positive scaling of $x,y$ by a change of variable in $u$. It is even in $x$ by reflection of $u$. For fixed $u$ each summand is harmonic in $(x,y)$, also for $k<0$ by reflecting the horizontal coordinate. Taking a finite maximum gives the submean inequality on every closed disk in the open half-plane. Integrating in $u$ preserves that inequality. Continuity follows by a bound by a constant times $(1+u^2)^{-1}$ locally in $(x,y)$. Thus the function is subharmonic.

In polar coordinates it depends only on the angle. This dependence is convex. For instance subtract the affine interpolant in the angle between any two rays. The interpolant is harmonic on the sector. A strictly positive difference would attain its global maximum on an interior ray by scaling, which contradicts the strong maximum principle. Equivalently the submean property would propagate the maximum throughout the sector. Symmetry about $\pi/2$ now proves (1).

## 2. A lattice of nonzero frequencies

For step $P>0$ and scale $\sigma>0$ define
$$
     A_{v,k}(c)=\frac{(\sigma k)^2}
                {(\sigma k)^2+(vP+kc)^2},\qquad v\in\mathbb Z .
$$
Let $T_k=P/(2\sigma|k|)$. Set $d_k=1$ if
$$
        P/|k|\ge H+\sqrt{\big(\sigma^2+P^2/(4k^2)\big)/3}.          \tag{2}
$$
Otherwise take $d_k\ge T_k/\arctan T_k$. The choice $d_k=1+T_k^2/3$ always suffices in the latter case by Jensen's inequality for $(1+x)^{-1}$.

If $v=0$ is also to be included, take $d_k\ge T_k/\arctan T_k$ in all cases. For arbitrary nonnegative $b_k$, apply (1) with $a_k=|k|d_k b_k$. Then for every $|c|\le H$,
$$
       \boxed{\quad
       \sum_{v\ne0}\max_C\sum_{k\in C} b_k A_{v,k}(c)
         \le\frac{\pi\sigma}{P}\mathcal M(H,\sigma).\quad}          \tag{3}
$$

To see this use a cell of length $P$ centered at $vP$. Write $s=(vP+kc)/(\sigma|k|)$ and $g(u)=1/(1+u^2)$. The ratio of the average of $g(s+w),g(s-w)$ to $g(s)$ is
$$
 \frac{(1+s^2)(1+s^2+w^2)}{(1+s^2+w^2)^2-4s^2w^2}
                                      \ \ge\ \frac1{1+w^2}.
$$
It is at least one when $3s^2\ge1+w^2$. In (2) this holds for $v\ne0$ throughout $0\le w\le T_k$. Otherwise integrate the first lower bound on this interval. Thus a sample of $A_{v,k}$ is bounded by $d_k$ times its cell average. Take the maximum after integrating each sum, bound it by the integral of the maximum and include the omitted central cell. Restoring $\pi\sigma|k|$ converts each kernel to the Poisson density centered at $-kc$. This proves (3). With the latter choice of $d_k$ the same proof permits the central sample on the left.

## 3. An upper sum with rational nodes

Here is a way of evaluating the right side of (3) with an upper error independent of the number of classes. Use both signs of $u$ and a partition of the positive half-axis. On an interval $[a,b]$ write $G$ for the integrand. If every single Poisson density $p$ in the sum satisfies $p''\ge-D p$ on that interval and $D(b-a)^2<8$, then
$$
         \int_a^b G\le \frac{(b-a)(G(a)+G(b))}{2(1-D(b-a)^2/8)}.    \tag{4}
$$
At each interior point select a maximizing class. Compare its sum with the solution of $v''=-Dv$ with the two endpoint bounds. The comparison follows by dividing the difference by the positive function $\cos(\sqrt D(u-(a+b)/2))$ and using the resulting derivative in divergence form. The integral of the comparison solution is the trapezoid times $\tan x/x$ at $x=\sqrt D(b-a)/2$. Since $\sin x\le x$ and $\cos x\ge1-x^2/2$, (4) follows, also at $D=0$ by continuity.

At $a=0$ use $D=2/\sigma^2$. At $a>0$ one can use $D=2(H/\sigma+1)^2/a^2$. In fact for a density with center $x$ and scale $y$, $p''/p\ge-2/y^2$, with $p''\ge0$ when $|u-x|\ge y/\sqrt3$. On the remaining part $a\le |x|+y$ and $|x|\le Hy/\sigma$. For the tail $u\ge b>H\max |k|$, replace the maximum by a sum and integrate the majorants $|k|\sigma/(\pi(u-|k|H)^2)$. Reflection gives the same bounds on the other half-axis. $\square$
