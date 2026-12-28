# A drop estimate using the direction of motion

**Status.** Uniform bound at a fixed number of scales in the rotation operator. This strengthens the constant in [UnitDrop](UnitDrop.md). The lower estimate here works on the whole real line. It has no dependence on the size of the transfer error.

Use $f_j,p_j,q_j,\Lambda$ of [RotationIteration](RotationIteration.md), for an arbitrary doubling-invariant probability measure. For $0<r\le1$ we prove
$$
 \boxed{\quad f_j(a)-f_{j,-}(a+1+r)\ge 2^{-m_j} r
                          \quad (a\in\mathbb R),\quad}
$$
with the following exponents:
$$
 \begin{array}{c|rrrrrrr}
       j&0&1&2&3&4&5&6\\\hline
       m_j&0&7&11&17&26&38&53 .
 \end{array}
$$
The calculation keeps unrounded constants between steps. The essential point is that when the signs do not already prove the estimate, one of the paths travels with speed bounded away from zero **independently of $r$**.

## 1. One path moving in a fixed direction

Use the exact $c_j$ of [LinearMargins, (9)](LinearMargins.md). For a step $j\ge1$ put $s=a+1+r$. When $f_j(a)\ge0\ge f_{j,-}(s)$ the difference is at least $c_j r/2$ by considering $a\le\Lambda-r/2$ and its complement. The radius at step $j$ is at least $1/2$.

For the other cases we collect quantitative velocity estimates. By integration over a full period and monotonicity,
$$
          \int_x^{x+1} f_{j-1}\ \le\ f_j(x)\le f_{j,-}(x)
                                     \ \le\int_{x-1}^x f_{j-1}.
$$
Indeed the argument of the velocity on each period is between $x+t-1$ and $x+t$ in local time $t$. The bounds survive one-sided limits by continuity of the integrals. Since $\int_0^1 f_0=0$ and $f_0(x+1)=f_0(x)-1$, induction gives
$$
           -x-(j-1)/2\le f_j(x)\le f_{j,-}(x)\le(j+1)/2-x .          \tag{1}
$$
Also $f_j(a)\ge1$ at $a<-1/2$ by the persisting line of [RotationStep, Section 1](RotationStep.md). For $1/6\le x\le1$ we have
$$
                        -f_{j,-}(1+x)\ge (x-1/6)^j/j! .             \tag{2}
$$
For $j=1$ use (1). For larger $j$ integrate $-f_{j-1}$ on $[x,1+x]$. It is nonnegative almost everywhere there since $p_{j-1}\le1/6$. Use the part from $1+1/6$ to $1+x$ and induct.

Compare any two solutions $Y,Z$ in the step with input $f_{j-1}$, at $a,s$ respectively. Define
$$
 \delta_j=\max\{(17/24)^j/j!,\,15/8-(j+1)/2\},\qquad
 B_j=\max\{2+(j+1)/2,\ 1+(1+(j+1)/2)/\delta_j\}.
$$
There is a selected monotone path with absolute speed at most $V$, directed displacement at least $\rho(T-2)-1$ over any duration $T$, and
$$
                        \rho\ge\delta_j,\qquad V/\rho\le B_j.       \tag{3}
$$

* If $f_{j,-}(s)>0$ then $s\le p_j\le1/6$. Take $Y$. Its lower velocity is nonnegative since $a+1<p_{j-1}$. By (1) and the line at $-1/2$ take $\rho=\max(1,-a-(j-1)/2)$, and take $V=2-a$ by [GeometricThreshold, (2)](GeometricThreshold.md).
* If $f_j(a)<0$, then $a\ge q_j\ge7/8$ by BroadRows and $q_j\ge q_1$. Take $Z$. Its upper velocity is nonpositive since $s-1>q_{j-1}$. Now $s>15/8$, so (1)–(2) give $\rho=\max(\delta_j,s-(j+1)/2)$. Take $V=s+1$ by GeometricThreshold.

In either case use the finite displacement bounds of UnitDrop on the complete periods. The two partial ends cannot decrease the directed displacement. The ratios in (3) follow by substitution.

## 2. Counting the common parts of each strip

Let $C$ be the lower constant at step $j-1$ on the whole real line. By integer translation start with $0\le u=Y-Z<1$. Follow this difference until it reaches one. As in UnitDrop, it is nondecreasing. When $Y,Z$ are in the same open unit interval,
$$
                         \dot u\ge C\min(1,r+u).
$$
For $u\ge1-r/2$ we always have $\dot u\ge Cr/2$, so this final part takes at most $1/C$ units of time.

Use any preceding segment of duration $T$ with $0\le u\le1-r/2$. Write $E$ for the set of times at which the paths are in the same open unit interval. We have
$$
     \int_E\frac{dt}{1-u(t)}
        \le\frac1C\int_0^{1-r/2}\frac{dw}{(1-w)\min(1,r+w)}
        =\frac1C\left(\frac{2\log(1/r)}{1+r}+\log 2\right).          \tag{4}
$$
Count complete unit intervals traversed by the selected monotone path. On a traversal starting at difference $u_0$ and ending at $u_1$, the two paths share the open strip whenever $Y$ has fractional part in $(u_1,1)$ if $Y$ is selected, or $Z$ has fractional part in $(0,1-u_1)$ if $Z$ is selected. Its contribution to $V$ times the left side of (4) is therefore at least
$$
             \frac{1-u_1}{1-u_0}\ge1-\log\frac{1-u_0}{1-u_1}.
$$
The logarithmic losses sum to at most $\log(2/r)$ by monotonicity. There are at least $\rho(T-2)-3$ complete traversals by (3). Thus the entire duration $T_*$ to advance one integer of difference, including the final part, satisfies
$$
             rT_*\le
              \frac1C\left(1+2C+
                    \frac{3.75C}{\delta_j}+1.45 B_j\right).         \tag{5}
$$
Here $r\log(2/r)\le2/e<0.75$ and $2r\log(1/r)/(1+r)+r\log2\le2/e+\log2<1.45$. These bounds also exclude an infinite wait before the first such advance.

Repeating from the next integer difference and taking the extremal average displacements as in UnitDrop gives the recursion
$$
 C_0=1,\qquad
 C_j=\min\left\{\frac{c_j}{2},
       \frac{C_{j-1}}{1+2C_{j-1}+3.75C_{j-1}/\delta_j+1.45B_j}\right\}.
$$
The starting bound follows from the integer translation of $f_0$. The [rational calculation](verify_directional_drop.py) gives $C_j\ge2^{-m_j}$ with the displayed exponents. $\square$
