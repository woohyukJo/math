# Restoring the comparison within four time periods

**Status.** A quantitative comparison lemma for the rotation operator. This step is independent of the digit-sum applications. It explains why the error per time period need not be multiplied by the number of periods in a comparison.

Take a nonincreasing right-continuous function $f$ with left limit $f_-$ and let $V\ge2$ bound the absolute values of both functions on $[-H,H]$. Take $|a|\le H-4$, $0<\tau<1/8$. Assume that
$$
       f(z)-f_-(z+1+\tau/2)\ge c\,\tau/2
        \quad\text{when both arguments are in }[-H,H].             \tag{1}
$$
Suppose $Y$ is a solution at cost $a$ in [UnitDrop, (1)](UnitDrop.md), in particular $V$-Lipschitz. Use the two arguments
$$
           z_+(t)=\{t\}+a-Y(t)+\lceil Y(t)\rceil-1,\qquad
           z_-(t)=\{t\}+a-Y(t)+\lfloor Y(t)\rfloor .
$$
The upper velocity for $Y$ uses $f_-(z_+)$ and the lower velocity uses $f(z_-)$. Define nonnegative surpluses
$$
 \begin{split}
 S_+(t)&= f(\{t\}+a-Y(t)+\lfloor Y(t)-\tau/2\rfloor-\tau)
                                      - f_-(z_+(t)),\\
 S_-(t)&= f(z_-(t))-
            f_-(\{t\}+a-Y(t)+\lfloor Y(t)+\tau/2\rfloor+\tau).
 \end{split}                                                       \tag{2}
$$

**Theorem.** Over any four consecutive complete periods, starting at an integer $n$, each sign satisfies
$$
                 \boxed{\quad \int_n^{n+4} S_\pm(t)\,dt
                        \ge \frac{c\tau^2}{16V}.\quad}              \tag{3}
$$
In fact the proof uses only the Lipschitz bound on $Y$. It allows waiting at an integer and any reversals of direction.

## 1. When a short spatial interval is crossed

For $S_+$ suppose the range of $Y$ on these four periods contains $[k,k+\tau/4]$ for some integer $k$. During its traversal the portion in the open interval takes time at least $\tau/(4V)$. Throughout that portion the two arguments are separated by $1+\tau$, so (1) and monotonicity give $S_+\ge c\tau/2$. For $S_-$ use instead a traversal of $[k-\tau/4,k]$. This proves (3) in the respective cases.

## 2. When there is no such crossing

In the first case take $k=\lceil\min Y\rceil-1$. The absence of a traversal gives
$$
              k<Y(t)<k+1+\tau/4 .
$$
In particular $\lfloor Y-\tau/2\rfloor\le k\le\lceil Y\rceil-1$. In the second case take $k=\lfloor\max Y\rfloor$. Now $k-\tau/4<Y(t)<k+1$ and $\lfloor Y\rfloor\le k\le\lfloor Y+\tau/2\rfloor$. With the respective choice put
$$
                       w(t)=\{t\}+a-Y(t)+k .
$$
Then $S_+\ge f(w-\tau)-f_-(w)$ in the first case and $S_-\ge f(w)-f_-(w+\tau)$ in the second. Both lower bounds are nonnegative.

In either case the entire spatial range has length less than $1+\tau/4$. Among the first two and the last two time periods, some pair $[m,m+2]$ has
$$
                     Y(m+2)-Y(m)\le1 .
$$
Use the continuous version of $w$ on each individual period, taking $\{t\}=1$ at its right endpoint. Across the middle seam the left endpoint value of the second curve is $u$, and the right endpoint value of the first is $u+1$. The starting value of the first curve is at most the final value of the second, because their difference in the other order is $1-(Y(m+2)-Y(m))$. Consequently the union of their ranges covers $[u,u+1]$.

Integration of either nonnegative lower bound in the argument variable over $[u,u+1]$ costs at most $1+V$ times its integral in time over these two periods. Indeed use the Lipschitz primitive and the chain rule on each curve, or the one-dimensional change-of-variables inequality. The countably many discontinuities do not cause a loss, since the derivative of a Lipschitz function vanishes almost everywhere on each level set.

Finally for either lower bound the argument integral has the form
$$
                \int_{v-\tau}^{v} f(s)\,ds
                       -\int_{v+1-\tau}^{v+1} f(s)\,ds,
             \qquad v=u\ \text{or}\ u+\tau .
$$
Pair the leftmost quarter of the first interval with the rightmost quarter of the second. The separation is $1+3\tau/4$ and (1) supplies at least $c\tau^2/8$ in the integral. The remaining difference is nonnegative. This proves (3) since $1+V\le2V$. $\square$

## 3. A bound independent of duration

For a continuous height $X$ on a time interval starting with $X=Y$, write $B_+=Y-X$ and $B_-=X-Y$. Fix one sign. Suppose for every subinterval $[s,t]$ inside one time period with $\tau\le B_\pm\le 2\tau$ throughout,
$$
              B_\pm(t)-B_\pm(s)\le E-\int_s^t S_\pm(v)\,dv .        \tag{4}
$$
If
$$
                         4E<\frac{c\tau^2}{16V},\qquad
                                  5E<\tau,                          \tag{5}
$$
then $B_\pm<2\tau$ for the whole comparison, however long it runs. Indeed consider a first attainment of $2\tau$ after the last preceding attainment of $\tau$. Divide the intervening interval into complete groups of four periods and at most five remaining full or partial periods. Each complete group has negative change by (3), and the others cannot supply a net increase of $\tau$.

For $f=f_j$ one can take $c=C_j$ in (1) by [UnitDrop](UnitDrop.md) with radius at most $\tau/2$. Over the range in Section 3 there this costs $b^{o(1)}$ in the error requirement. The [checks](verify_four_periods.py) cover the strip conventions, the two-period covering and the pairing in the integrals. The application with signed digits appears in [PowerMargin](PowerMargin.md).
