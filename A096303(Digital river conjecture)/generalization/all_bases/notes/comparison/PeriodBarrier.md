# A periodic barrier at the final comparison scale

**Status.** Hand argument. The terminal digit scale can be handled by a single period of the preceding scale. In particular one can use the endpoints $p_{k-1},q_{k-1}$ of the rotation with input $f_{k-2}$ without a long-time velocity comparison at scale $k$.

Use the notation of [RotationIteration](RotationIteration.md) for any doubling-invariant measure. Write
$$
       f=f_{k-2},\quad p=p_{k-1},\quad q=q_{k-1},\quad d=1+p-q .
$$
Assume $k\ge4$, $0\le d\le1/8$. In this note $\varepsilon$ is at most $1/100$, $\rho=\varepsilon/32$ and $0<v\le1$. Suppose
$$
     f(p_{k-2}-\varepsilon/8)\ge v,\qquad
                   f_-(q_{k-2}+\varepsilon/8)\le -v .               \tag{1}
$$
Put $G=v\varepsilon/32$. We work on a period in local time $t\in[0,1]$, with continuous interpolated height $X$.

## 1. Speeds at the individual endpoints

The inequalities of [VelocityBounds](VelocityBounds.md) for $P_j(r)$ hold also with the two individual endpoints:
$$
      \min\{f_j(p_j-r),-f_{j,-}(q_j+r)\}
           \ \ge\ \text{the certified lower rate at }r .            \tag{2}
$$
For precision, in the induction producing $P_{j+1}$ replace the starting cost on the positive side by $p_{j+1}-r$ and on the negative side by $q_{j+1}+r$. The first integral comparing $B(p_{j+1}-u)$ with one now uses $f_j(p_{j+1}-s)\ge f_j(p_j-s)$. The second uses $p_{j+1}+1\ge q_j$. For $j\ge1$ the radii there satisfy
$$
    p_{j+1}+1-R_j\ge p_j,\qquad
           p_{j+1}+R_j\le q_j,\qquad q_{j+1}+R_j\le q_j+1
$$
by geometric contraction. For $j=0$ the bound $R_0=1/3$ in the positive integral is valid since $p_1\le1/6$ and $f_0$ is nonnegative before $1/2$. For the negative integral use $p_1+1/3\le1/2$. The preparation at cost $q_{j+1}+r$ gives a starting argument at least $p_{j+1}+r$ after one period by [LinearMargins, (7)](LinearMargins.md), since $q_1+1/3\le q_0+1$ also at the first step. The argument after preparation is at most $p_{j+1}+1+r$. Thus all the same step counts give (2).

## 2. Returning to a floor

Let $Z$ solve the inverse-time problem
$$
            \int_p^{Z(t)}\frac{ds}{1-f(s)}=t,\qquad
                   Y(t)=p+t-Z(t),\qquad 0\le t\le1 .
$$
Here we assume $f_-(p)<1$. This follows in our applications from $f_-(p)\le U-p\le1-(1-U+\Lambda)$ by [GeometricThreshold](GeometricThreshold.md), with $U=\sup_z\int\{z+x\}\,d\mu(x)$ and $1-U+\Lambda>0$. Hence the integral from $p$ to $p+1$ is one by continuity at $p$. We have $Y(0)=Y(1)=0$, $0\le Y\le d$ and $\dot Y=f(Z)$ almost everywhere by RotationIteration. Also $0<\dot Z\le3$ almost everywhere, by the same geometric bounds.

Suppose on any subinterval $I=[s,t]$ the height, in a single open or half-open strip of nonnegative inputs below one, obeys the respective lower or upper estimate
$$
 \begin{array}{ll}
 X(t)-X(s)\ge\displaystyle\int_I f(A+u-X(u)+e)\,du-E, & A\le q-7\varepsilon/8,\\
 X(t)-X(s)\le\displaystyle\int_I f_-(A+u-X(u)-e)\,du+E,& A\ge p+\varepsilon ,
 \end{array}                                                       \tag{3}
$$
where $0\le E\le G/2$ and $0\le e\le 9\varepsilon/16$. It is enough to impose a bound up to an exit from the strip. For the lower rule use the barrier $L=1-d-\rho+Y$, and for the upper use $H=\rho+Y$. We claim
$$
 \begin{split}
 X(0)\ge L(0)&\ \Longrightarrow\ X\ge L-E,\quad X(1)\ge L(1),\\
 X(0)\le H(0)&\ \Longrightarrow\ X\le H+E,\quad X(1)\le H(1)
 \end{split}                                                       \tag{4}
$$
for as long as the comparison is needed. Here reaching the top on the lower side or leaving through zero on the upper side can instead stop the comparison. A fresh lower input at least $1-\rho/4$ at any time has the same remaining bounds. So does a fresh upper input at most $\rho/4$.

Indeed while $X\le L+2E$ on the lower side, the argument of its integrand is at most $Z-\varepsilon/4$, since
$$
           7\varepsilon/8-\rho-e-2E\ge\varepsilon/4 .
$$
While $X\ge H-2E$ on the upper side its argument is at least $Z+\varepsilon/4$. By monotonicity and comparison from a last contact this proves the non-strict trajectory bounds, and the endpoint ones too if the favorable separation $2E$ was attained at any time. Fresh inputs have this separation.

If that separation never occurs, integrate the surplus over the full period. On the lower side it is at least
$$
 \frac13\int_p^{p+1}\big(f(z-\varepsilon/4)-f(z)\big)\,dz
                              \ \ge\ \frac{\varepsilon v}{24}.
$$
The first edge interval $[p-\varepsilon/4,p]$ is nonnegative, with velocity at least $v$ on its first half by (1). The last edge $[p+1-\varepsilon/4,p+1]$ is nonpositive since $p+1-\varepsilon/4>p_{k-2}$. On the upper side use $f(z)-f_-(z+\varepsilon/4)$ with the same bound. The first edge begins at $p$ and has nonnegative values since $p+\varepsilon/4<q_{k-2}$. The last begins at $p+1\ge q_{k-2}$ and has velocity at most $-v$ on its last half. The factor $1/3$ comes from the speed of $Z$. In both cases the surplus exceeds $E$. This proves (4).

## 3. A signed start after a carry

Consider the lower rule at $A\le q-1-7\varepsilon/8$ on signed heights between $-1$ and $1$, up to the top hit. We need its lower inequality in (3) with an additional $-1$ in the argument on a subinterval where $X$ is below $-\zeta$, and with no change on any other subinterval. Here $0\le\zeta\le G/16$ allows for adjusting the chosen input in an ordered envelope. Keep the error bounds of Section 2. At local time zero take a signed start $X(0)\ge-d-\rho$. It is also enough to start after omitting a local time $u\le G/16$, from a nonnegative height.

Use $a_0=p-\varepsilon/4$. There is a concave reference $Y_0$ starting at zero, between zero and $t$, with $\dot Y_0\le f_-(a_0+t-Y_0)$ and $Y_0(1)\ge 2G$. Indeed take the line if $f_-(a_0)\ge1$, and otherwise use the positive inverse-time solution in LinearMargins. The full integral is at least $1+v\varepsilon/8$ by (1) on the distances from $p$ between $\varepsilon/8$ and $\varepsilon/4$, giving the asserted height. In fact the gain is at least $v\varepsilon/(8+v\varepsilon)>3G$.

First follow the comparison line
$$
                   \Psi(t)=t-d-\rho\quad(0\le t\le d+\rho).
$$
Then use $\Psi(t)=Y_0(t-d-\rho)$ on the rest of the period. When $\zeta\le\Psi-X\le\varepsilon/64$ on the first part, $X\le-\zeta$ and the argument of the lower estimate is at most
$$
       A+d+\rho-1+e+\varepsilon/64
                         < p-1\le-1/2 .
$$
Hence its velocity bound is at least one by the line at $-1/2$ in [RotationStep](RotationStep.md). On the second part, with the same gap restriction, the argument is at most
$$
                  A+d+\rho+e+\varepsilon/64+t'-Y_0(t')
                         <a_0+t'-Y_0(t'),\quad t'=t-d-\rho .
$$
Both assertions use $q-1+d=p$. The two subinterval errors and the initial allowance therefore give $\Psi-X\le\zeta+u+2E$ by the last-contact argument. This is less than $\varepsilon/64$ and keeps the signed chart valid. The omission is allowed since $d+\rho>u$ and the height on delayed entry is nonnegative. If a crossing of the junction needs an endpoint convention, split the comparison there, allowing the two separate errors. We have
$$
    X(1)\ge(1-d-\rho)Y_0(1)-\zeta-u-2E>G .
$$
For the strict comparison one can use the lower bound $3G$ on $Y_0(1)$. On every later period with the same cost bound, compare from $X(0)\ge G$ with $X(0)+Y_0(t)$. The argument only improves, so the period gains at least $G$ unless the top is reached. Up to $4/G$ periods suffice. The comparison can allow a different cost on each new period within the displayed range.

The use of the two signs at the same scale is important. The reverse comparison places the initial deficit within $d+\rho$, and the first segment of $\Psi$ removes this deficit before starting the ordinary positive reference.
