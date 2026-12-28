# Recovering a comparison from every integer time boundary

**Status.** Uniform analytic lemma for the rotation comparison. The integral in this proof averages over small translations in height and argument. A lost part of a time period then costs a bounded change of the integral, even if there are many returns to the same integer height.

Let $f$ be nonincreasing and right-continuous with left limits $f_-$. Let $Y$ solve the rotation rule of [UnitDrop](UnitDrop.md) at cost $a$. Put $\xi(t)=\{t\}+a-Y(t)$. Thus the upper and lower velocities are $f_-(\xi+\lceil Y\rceil-1)$ and $f(\xi+\lfloor Y\rfloor)$. Fix $0<\theta<1/4$. Suppose
$$
 f(z)-f_-(z+1+\theta/8)\ge D_0>0 \quad (z\in\mathbb R).
$$
Take $V$ bounding the Lipschitz constants of $Y$ and $t-Y(t)$ and the oscillation of $f$ on $[a-1-2\theta,a+1+2\theta]$, including one-sided limits. Define
$$
 \begin{split}
 S_+(t)&=f(\xi-\theta+\lfloor Y-\theta\rfloor)
                      -f_-(\xi+\lceil Y\rceil-1),\\
 S_-(t)&=f(\xi+\lfloor Y\rfloor)
                      -f_-(\xi+\theta+\lfloor Y+\theta\rfloor).
 \end{split}                                                       \tag{1}
$$
Both are nonnegative. These are the two surpluses for a comparison with at least $\theta$ of argument separation and the indicated integer parts.

**Theorem.** On any interval $[s,t]$ with $n$ integer points in its interior, for either sign,
$$
        \boxed{\quad\int_s^t S_\pm(v)\,dv
                    \ge \frac{3\theta D_0}{4V}n-\theta .\quad}      \tag{2}
$$
In particular suppose a continuous adverse gap $B$ starts at zero and obeys, within any single period while $r\le B\le r+2\theta$,
$$
       B(t)-B(s)\le E-\int_s^t S_\pm(v)\,dv,\qquad
                 E<\theta,\qquad E\le3\theta D_0/(4V),              \tag{3}
$$
where $r>0$. Then $B<r+2\theta$ throughout. Indeed from the last attainment of $r$ to a proposed first attainment of $r+2\theta$, the increase is at most $(n+1)E-3n\theta D_0/(4V)+\theta<2\theta$.

## 1. The integral inside a period

Use the following potentials, with the minus in the argument for $K_+$:
$$
        K_\pm(t)=\int_0^\theta f\big(\xi(t)\mp u+
                                      \lfloor Y(t)\mp u\rfloor\big)\,du .
$$
Each potential has range of length at most $V\theta$. On a single period, using the time from within that period at the endpoints, we have
$$
                    K_\pm(t)-K_\pm(s)\ge -V\int_s^t S_\pm(v)\,dv .  \tag{4}
$$

To prove this it suffices on the compact argument interval to consider $f(z)=\mathbf1_{z<c}$ for an arbitrary $c$. The general function is a constant plus a positive integral of these steps by the measure of its decreases, with the left limit given by $\mathbf1_{z\le c}$. The bounds on $Y$ and $t-Y$ alone will be used for each step.

For such a step, $K$ is the length of the part of $[0,\theta]$ where the argument is below $c$. It is $V$-Lipschitz in time inside the period. Indeed if the time difference is $v$, changing $u$ by $V|v|$ in the favorable direction offsets both changes, in $\xi$ and in the input of the floor. In the plus case increase $u$ and in the minus case decrease it. The new argument is no larger than the old one and at most $V|v|$ of the original set is lost at an endpoint. Interchanging the times proves the bound.

At almost every time with $K=0$ or $K=\theta$, its derivative is zero. When $0<K<\theta$ the threshold $c$ is strictly between the two extreme argument limits in the interior of the $u$ interval. This uses the strictly monotone linear part of slope of magnitude one between jumps. In the plus case those limits are $\xi-\theta+\lfloor Y-\theta\rfloor$ and $\xi+\lceil Y\rceil-1$. In the minus case they are $\xi+\lfloor Y\rfloor$ and $\xi+\theta+\lceil Y+\theta\rceil-1$, the latter at most the upper argument in (1). In either case the step surplus is one. Thus the derivative is at least $-V S_\pm$ almost everywhere, proving (4) for the step. Integrating in $c$ gives (4) also for general $f$. This argument allows integer contacts of positive duration.

## 2. The gain at a seam

At an integer time boundary the fractional time drops by one and $Y$ is continuous. For the right-hand argument $z(u)$ in the potential the jump is therefore
$$
                        \int_0^\theta(f(z(u))-f(z(u)+1))\,du .
$$
These are the actual one-sided integral limits by the Lipschitz calculation, since the arguments hit the exceptional points of the floor and the jumps of $f$ on a null set of $u$.

Split the interval at the possible jump of the floor. On each part of length $L$, the arguments range over an interval $[w,w+L]$ with unit density. When $L>\theta/8$, pair the first $L-\theta/8$ units of the lower interval with the last $L-\theta/8$ units of its translate by one. Each pair has separation $1+\theta/8$. The remaining difference is nonnegative since $L<1$. On smaller pieces use only nonnegativity. As there are at most two parts, the jump is at least $3\theta D_0/4$.

Sum (4) over the pieces of $[s,t]$ between integer boundaries. The total change of the potential is at most $V\theta$ and at least the sum of the jumps minus $V$ times the integral of the surplus. This proves (2). $\square$

The [checks](verify_integrated_drop.py) verify the two floor conventions for step functions, the Lipschitz comparison and the split at a seam. The use of (2) is independent of the number of complete periods.
