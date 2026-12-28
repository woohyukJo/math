# A drop in velocity over an interval slightly longer than one

**Status.** Uniform hand argument for the operator of [RotationIteration](RotationIteration.md). It applies to all probability measures invariant under doubling. It uses no property of a particular cycle.

Use the notation $f_j,\Lambda$ of [LinearMargins](LinearMargins.md), including the left limit $f_{j,-}$. The rotation rule at cost $a$ with input $f=f_j$ is
$$
 f(a+\{t\}-y+\lfloor y\rfloor)
       \le\dot y\le f_-(a+\{t\}-y+\lceil y\rceil-1)                 \tag{1}
$$
almost everywhere. For $J\ge1$, $H\ge 2$ and $0<\eta\le1$, put
$$
   V=H+4J+10,\qquad L=4+J+\lceil\log_2(1/\eta)\rceil,\qquad
        C_j=(2^{18}VL)^{-j}\,2^{-j(j-1)/2}.
$$

**Theorem.** For $0\le j\le J$, $|a|\le H$, $\eta\le r\le1$,
$$
      \boxed{\quad f_j(a)-f_{j,-}(a+1+r)\ge C_j r .\quad}          \tag{2}
$$
In particular a flat piece of the graph cannot extend over more than a unit. The use below requires a quantitative estimate even far from either endpoint of the interval of zero speed.

## 1. Motion at one of two costs

Induct with the larger domain $|a|\le H+4(J-j)$ and the smaller lower bound $r\ge 2^{j-J}\eta$. At $j=0$ use $f_0(a+1)=f_0(a)-1$ and monotonicity. Assume the bound at $j$ and choose $a,r$ for the domain at $j+1$. Throughout the argument all velocities have absolute value at most $V$, by [GeometricThreshold, (2)](GeometricThreshold.md).

Take two solutions $Y,Z$ of (1) at $a$ and $a+1+r$, respectively. On any time interval of length $T$ one of $Y$ moving upwards and $Z$ moving downwards has directed displacement at least
$$
      \rho T-4V,\qquad \rho=\frac{r}{2048\cdot 2^j}.                 \tag{3}
$$
The choice of the path is uniform in the interval. Indeed if $a\le\Lambda-r/2$, use the positive sign in [LinearMargins, (2)](LinearMargins.md) at iterate $j+1$. Otherwise $a+1+r>\Lambda+1+r/2$ and the negative sign applies. On $n$ complete periods the displacement of a solution at cost $s$ is between $n f_{j+1}(s)-1$ and $n f_{j+1,-}(s)+1$. These are the finite inequalities in [ScaleError, Section 4](ScaleError.md), by ordering the solutions at separated costs. The two partial end periods cost at most $2V$, proving (3).

Translate an initial height by an integer so that $u=Y-Z$ starts in $[0,1)$. Consider the interval until $u$ first reaches one. While $0\le u<1$, the argument in the upper bound on $Z$ minus that in the lower bound on $Y$ equals
$$
           1+r+u-\big(\lfloor Y\rfloor-\lceil Z\rceil+1\big).
$$
This is at least $r+u$, and equals $1+r+u$ when $Y,Z$ are in the same open unit interval. Consequently $u$ is nondecreasing here. It cannot cross zero downwards by the separated-cost ordering of RotationIteration. All calls to (2) below at level $j$ have a first argument of absolute value at most $|a|+1$.

## 2. Time spent together in an open strip

For an interval of duration $T$ on which $l\le u\le v<1$, let $E$ be its time spent with $Y,Z$ in the same open unit interval. Then
$$
    E\ge(1-v)(\rho T-6V)/V,\qquad
    C_j\min(1,r+l)\,E\le v-l .                                    \tag{4}
$$
For the first inequality use the path selected in (3). For $Y$, every complete integer level crossed includes the portion with fractional part in $(v,1)$. On it $Z$ belongs to the same open strip. For $Z$ descending, use $(0,1-v)$ instead. At most two end levels are lost. Speed at most $V$ gives the lower bound, including paths with reversals. The second inequality follows by integration of $\dot u$ using (2) on the common open strip. We have proved
$$
            T\le \frac V\rho\left(6+
                  \frac{v-l}{C_j(1-v)\min(1,r+l)}\right).           \tag{5}
$$
In particular there is a bound even if the paths could otherwise persist near opposite ends of a strip.

For $0\le u\le1/2$, use the interval from zero to $\min(r,1/2)$, then double the right endpoint until $1/2$ is reached, clipping the last interval. In (5) the fraction is at most $2/C_j$. For $1/2\le u\le1-r/2$ halve $1-u$ at each step, clipping the last interval. The fraction is again at most $2/C_j$. Each list has at most $L$ members. At $1-r/2\le u<1$ the argument difference is at least $1+r/2$ without any open-strip restriction. Thus $\dot u\ge C_j r/2$ by induction also at this smaller radius. This last piece costs at most $1/C_j$.

The full time through one level is therefore at most
$$
       \frac{16VL}{\rho C_j}+\frac1{C_j}
                  \le \frac{2^{18} VL\,2^j}{r C_j}
                  =\frac1{r C_{j+1}} .                              \tag{6}
$$
The bounds apply to truncated intervals too, so each level is reached. At every new integer difference subtract one from $Y$ and repeat. This gives a lower bound $r C_{j+1}$ for the limiting lower average of the difference of the two velocities, uniformly over solutions. More explicitly the difference of their displacements on $n$ periods is at least $n r C_{j+1}-2$. Take the minimum displacement at the first cost and the maximum at the second, and let $n$ grow. By the extremal inequalities of [RotationStep, (4)](RotationStep.md) this proves (2) at $j+1$. $\square$

## 3. The size of the constant

With $J=O(\sqrt{\log b/\log\log b})$, $H=O(J+1)$ and $\eta\ge b^{-1}$ we have
$$
       \log(1/C_J)=O(J^2+J\log\log b)=o(\log b).
$$
Thus the lower bound costs only a factor $b^{o(1)}$ in this range. The argument does not require a lower bound on the velocity difference at two nearby costs inside the same flat interval. The [checks](verify_unit_drop.py) cover the change of argument at integral heights, the common-strip counts and the constants.
