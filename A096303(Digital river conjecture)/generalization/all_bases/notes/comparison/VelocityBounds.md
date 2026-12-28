# Finite velocity bounds from the entire path across a strip

**Status.** Hand argument with an integer and rational certificate. All bounds are uniform over probability measures invariant under doubling. They concern the limiting operator of [RotationIteration](RotationIteration.md).

Write $\Lambda$ for the limiting sign threshold and $f_j$ for the successive velocities. Define the lower magnitudes and the drop by
$$
 P_j(r)=\min\{f_j(\Lambda-r),-f_{j,-}(\Lambda+1+r)\},\qquad
 D_j(r)=\inf_a\big(f_j(a)-f_{j,-}(a+1+r)\big).
$$
Both functions are nondecreasing for $r>0$.

**Theorem.** The following inequalities hold:
$$
 \begin{gathered}
       P_j(2^{-20})\ge 2^{-17}\quad(1\le j\le5),\qquad
       P_j(2^{-19})\ge 2^{-18}\quad(1\le j\le6),\\
 \begin{array}{c|rrrrr}
              j&1&2&3&4&5\\ \hline
              D_j(2^{-24})^{-1}\ \text{at most}
                      &84&1878&182049&105831074&488567916795 .
 \end{array}
 \end{gathered}                                                     \tag{1}
$$
The earlier estimates [LinearMargins](LinearMargins.md) and [DirectionalDrop](DirectionalDrop.md) give simple bounds for a variable argument. For (1) we keep the gain at each intermediate position, which is useful at very small arguments.

## 1. The sign bounds

Use $R_0=1/3$ and $R_j=1-2^{-j}$ for $j\ge1$ as in LinearMargins. Write $\phi=1/(1-f_j)$ with the infinite convention and $B(z)=\int_z^{z+1}\phi$. For a period inside one spatial strip let $u$ be the argument of (6) of that note. On the positive side this is the initial height in the strip plus $r$. On the negative side it is the starting argument minus $p_{j+1}$ after the initial period of preparation. Until a whole strip has been gained the variable starts at least at $r$ and is bounded above by $1+r$.

At $j=0$ we can increase $u$ in a complete period by at least
$$
                     A_0(u)=\frac{\min(u,1/3)}{2+\min(u,1/3)}
$$
unless the target is reached. For the positive side use $\phi(s)-\phi(s+1)\ge1/2$ on $[\Lambda-1/3,\Lambda]$ when finite, by the unit jump of $f_0$. Integrate as in LinearMargins to get $B(\Lambda-u)\ge1+\min(u,1/3)/2$. At a jump with infinite integral the same gain follows immediately. For the negative side use the same difference on $[p_1,p_1+1/3]$, since $p_1\le1/6$. This gives $1-B(p_1+u)\ge\min(u,1/3)/2$.

For $j\ge1$ let $p(r)$ be any nonnegative lower bound for $P_j(r)$. Use the gain
$$
                A_j(u)=\int_0^{\min(u,R_j)}
                               \frac{p(s)}{1+p(s)}\,ds .             \tag{2}
$$
Indeed the proof of (5) in LinearMargins gives, with $m=\min(u,R_j)$,
$$
 B(\Lambda-u)\ge 1+\int_0^m p(s)\,ds,\qquad
                        1-B(p_{j+1}+u)\ge A_j(u).
$$
In the first case the full-period gain is at least $1-1/B(\Lambda-u)$, hence at least (2) by concavity of $v/(1+v)$ on padding $p$ by zero to an interval of length one. In the second case the gain in $u$ is at least $1-B(p_{j+1}+u)$ directly.

For $0<r\le R_j$ start at $u=r$ and iterate
$$
                       u\gets u+A_j(u)
$$
until $u\ge1+r$. If $n$ steps suffice then $P_{j+1}(r)\ge1/(n+2)$. This includes one initial partial period and at most one preparatory period for descent by (7) in LinearMargins. At the final step the velocity estimates on an uncompleted strip would reach its required endpoint, so a separate final period is not needed. The argument applies to all solutions at the specified costs. Thus the one-sided bounds on the extremal speeds apply directly, including the left limit in $P_j$.

## 2. The drops

Write $r=2^{-k}$ and take upper bounds $b_{j,k}$ on $1/D_j(r)$. Start with $b_{0,k}=1$. Use the two cases of DirectionalDrop, Section 1. In the opposite-sign case the velocity difference is at least $P_j(r/2)$. In the other case keep $\delta_j,B_j$ from that note, so the selected path has directed speed bound $\rho\ge\delta_j$ and instantaneous bound $V$ with $V/\rho\le B_j$.

In (4) of DirectionalDrop bound the time integral by
$$
                I=\int_0^{1-r/2}
                    \frac{du}{(1-u)D_{j-1}(\min(1,r+u))}.
$$
For $k=0$ use $I\le0.7 b_{j-1,0}$. Otherwise
$$
        I\le 2r b_{j-1,k}+\sum_{m=2}^k 2^{1-m} b_{j-1,m}
                                  +0.7 k b_{j-1,1}.                \tag{3}
$$
Indeed on $[0,r]$ and the dyadic intervals $[2^{-m},2^{1-m}]$ below $1/2$ use $1/(1-u)\le2$. From $1/2$ onwards integrate that factor exactly. The last part of the traversal, with $u\ge1-r/2$, now takes time at most $(r/2)b_{j-1,k+1}$. The same complete-strip count gives
$$
 b_{j,k}=\left\lceil\max\left\{
     \frac1{p_j^*(r/2)},\
     2+\frac{3+0.7(k+1)}{\delta_j}+B_j I
                                    +\frac r2 b_{j-1,k+1}\right\}\right\rceil
$$
as a valid new bound, using the right side of (3) for $I$ and any positive certified lower bound $p_j^*$ on $P_j$ at the indicated radius. The subscript in $p_j^*$ denotes a velocity bound, distinct from a sign threshold.

## 3. Rounding and verification

The [certificate](verify_velocity_bounds.py) uses scale $S=2^{128}$ for the signs. Its grid subdivides each dyadic interval from $2^{-48}$ through one into sixteen equal parts, adjoining the origin. Every gain used at a node is rounded down. The integral (2) uses the lower rate at the **left** endpoint, rounding down separately on each cell, with a cap at $R_j$. Values above the last node use the final gain. This is valid since the gains are nondecreasing. Values of the sign magnitude above the proved radius use monotonicity as well.

The step count with a constant gain until the next node uses a ceiling division. Overshoot is carried to the next step. A zero gain certifies nothing new, so the previous lower rate is kept. The stored speed is the floor of $S/(n+2)$ divided by $S$. These conventions understate each guaranteed advance. Finally the drop recursion uses rational arithmetic and upward rounding at each step. This proves (1). $\square$
