# The three-digit threshold for uniform phases

Let $\lambda$ be normalized length measure on $\mathbb R/\mathbb Z$. For the comparison threshold defined in [UnitRotation](UnitRotation.md), an interval calculation gives
$$
 \boxed{0.031400<\Theta(\lambda)<0.031408.} \tag{1}
$$
This note explains the [integer and rational calculation](verify_rotation_bound.py) proving (1). It is separate from the construction of the threshold and the [transfer to integer comparisons](CubeThreshold.md), which do not depend on this numerical certificate.

One consequence concerns any sequence of cycles whose empirical distributions tend to $\lambda$. For sufficiently large bases along it, $\delta/b\le0.031400$ gives passage through $b^3$ under the starting hypotheses of CubeThreshold, while $\delta/b\ge0.031408$ gives the bounded side. The inequalities in (1) are strict and the threshold is continuous. The two-digit threshold for this measure is $1/(\exp(1)-1)-1/2$, which is between $0.081$ and $0.083$. A three-digit passage still need not imply all further passages.

## 1. The two time-one maps

Here $V(z)=z+1/2$. In one time period $0<t<1$ the velocity at a noninteger state is
$$
 \dot y=\{y\}+1/2-a-t .
$$
At an integer state both limiting values and the interval between them are allowed. The solutions are unique. Indeed at two heights $y_1>y_2$ any allowed velocities satisfy $\dot y_1-\dot y_2\le y_1-y_2$, also at the integer endpoints. Applying this inequality to the positive part of the difference gives ordering and uniqueness. The time-one map is nondecreasing and commutes with translation by one. All its orbits have the same rotation number since shifting one starting point between two adjacent integer translates of another bounds their separation at all times.

We use the following two parameter intervals.

* On $0.03\le a\le0.09$ keep $y$, put $u=a+1/2$ and $\sigma=-1$.
* On $0.95\le a\le1.04$ use the reflected coordinate $-y$, put $u=a-1/2$ and $\sigma=1$. Negate the rotation number obtained in this coordinate.

For $0\le x<1$ the solution inside the open strip, before imposing either boundary, is
$$
 f_x(t)=(x+\sigma u)e^t-\sigma(t+u).
$$
Indeed reflection changes the velocity in the open unit strip to $x+t+u-1$. Define
$$
 s=1-u,\qquad c=\begin{cases}0&(\sigma=-1),\\ e^u-1-u&(\sigma=1).\end{cases}
$$
For $\sigma=-1$ the boundary at zero holds a trajectory reaching it after $s$. For $\sigma=1$ the boundary can hold it up to $s$, and release at $s$ gives endpoint $c$. The free lower-side endpoint is thus clamped below by $c$. In the reflected case a hit of zero occurs precisely for $f_x(s)\le0$, equivalent to $f_x(1)\le c$. In the unreflected case a fall to zero gives $f_x(1)\le0$, since the free trajectory has at most a maximum.

The time of hitting one is obtained by solving
$$
 x=R(t)=(1+\sigma u+\sigma t)e^{-t}-\sigma u .
$$
Take $t=1$ if $x<R(1)$, when there is no top crossing. The function $R$ decreases strictly from one, with $|R'|\ge1/10$ throughout the two tested ranges. Thus an earlier top crossing can occur only if $f_x(1)\ge1$. It cannot follow a hit of zero, whose released continuation ends below one.

Writing $z=\min(t,s)$ for $\sigma=-1$ and $z=\max(t,s)$ for $\sigma=1$, the lift on this strip is
$$
 H(x)=\min(1,\max(c,f_x(1)))+
         \max(0,\sigma((u+z)e^{1-z}-1-u)). \tag{2}
$$
For the first sign, a crossing before $s$ continues in the next strip until the end or a return to its lower boundary. A crossing after $s$ stays at one. For the second sign a crossing before $s$ stays at one until release, while a later crossing proceeds immediately. These are the two terms in (2) by the same exponential solution from the release time. There is no further top crossing in the time left, since the second term is bounded by the positive part of $1+u-u e$ for the first sign and by $c$ for the second. The formula extends by $H(x+j)=H(x)+j$.

## 2. Enclosing one evaluation

All real quantities in the calculation of (2) are in units of $1/Q$ with $Q=10^{36}$. For $0\le v\le Q$ integral the routine $\mathrm{ex}(v)$ approximates $Q\exp(v/Q)$ from below. The terms are computed by multiplying the preceding term by $v/(Qi)$ and rounding down at step $i$. Each single rounding error contributes less than $e$ to the error in the sum through term 48, by the factorial denominators. The remaining tail is at most $2Q/49!<1$. Thus 200 units cover the error, including when the rounded terms reach zero early.

The free endpoint and the test $f_x(s)-1$ incur less than 500 units of error each, since $|x+\sigma u|<2$. If the first is safely below one, (2) is already known within 500 units. If the second shows that the trajectory reaches the flat part of the upper boundary, the error allowance is 1000, including the error in $c$.

Otherwise the code proposes a clipped hit time by at most twelve Newton updates. **No convergence estimate is used.** For the proposed time $t$ the integer residual approximates
$$
 Q\big(1+\sigma u+\sigma t-(x+\sigma u)e^t\big)
$$
within 500 units. Dividing by $e^t\ge1$ gives an upper bound on $Q|R(t)-x|$ after adding the error allowance to the absolute residual. Hence ten times this enlarged residual bounds the error in the time, by the derivative bound, also for the clipped inverse. The second term of (2) has Lipschitz constant at most three in that time. The allowance of 1500 units plus three times the time error covers both terms, the exponentials and the products. Monotonicity propagates an interval by evaluating at the two endpoints.

## 3. Rotation and integral bounds

The calculation iterates each lift on a narrow rational interval for at most 94 periods. For any initial point in it let $x_i$ be its orbit. If $x_j-x_i$ is between integers $m$ and $n$ for $j>i$, then the rotation number is between $m/(j-i)$ and $n/(j-i)$ by ordering and integer translation on repeated blocks of $j-i$ steps. Use all pairs of computed enclosures. If the $k$-th image of the starting interval is contained in its translate by $n$, the exact rotation number is $n/k$. An early stop merely retains valid bounds. The initial interval $[-2,2]$ for the rotation follows from the velocity bound on the tested ranges.

Let $g(a)=\nu(a)/(1-\nu(a))$, a nonincreasing function in these ranges. The certificate verifies the following exact endpoint pairs, giving the same value throughout each interval:
$$
 \begin{array}{c|c}
 [0.0314,0.0315] & 2/5\\
 [0.09,0.95] & 0\\
 [1.0314,1.0315] & -1/4 .
 \end{array}
$$
The integral of $g$ on $[0.0314,1.0314]$ equals $B_\lambda(0.0314)-1$. Enclose the contributions of $[0.0314,0.09]$ and $[0.95,1.0314]$ by endpoint sums, bisecting each interval to depth 15 unless its bounds already agree. The script uses exact rational sums. On the first interval of the table, $B_\lambda(A)-1$ is affine of slope $-1/4-2/5=-13/20$. Its zero is therefore at
$$
 0.0314+\frac{20}{13}\int_{0.0314}^{1.0314}g(a)\,da .
$$
The computed bounds on this expression, rounded outwards in billionths, are $31400495$ and $31407699$ in those units. Both lie in the first interval of the table. This proves (1) using 1322 distinct evaluations of the rotation bounds.

## 4. Density over phases

When the odd part $m$ of $b-1$ tends to infinity these two comparisons hold, simultaneously, on cycles covering all but $O(m^{1-\kappa})$ of the residues for some $\kappa>0$. They also hold on every cycle with reduced denominator $r$ and period at least $C\sqrt r$ for a sufficiently large absolute $C$. Indeed the proofs in [TypicalCycles, Section 3](TypicalCycles.md) allow an arbitrarily small fixed discrepancy cutoff, at the expense of the constants. Use both signs if required in an application. A full period has length at most $b$, but dividing a discrepancy estimate normalized by $b$ by a short period could lose uniformity. Instead repeat the period for $b$ clocks with all possible starting rotations and average their empirical measures. The average is the cycle measure exactly and has the same interval discrepancy bound. By continuity at $\lambda$ a sufficiently small cutoff preserves strict separation from both numerical endpoints. Then apply CubeThreshold with one fixed positive margin.

The density assertion is about the comparison at the third digit. The growing conclusion for all powers at the more restrictive costs of TypicalCycles uses additional estimates. Section 5 below gives a separate application to all depths.

## 5. A separate bound for the threshold at all depths

[RotationIteration](RotationIteration.md) places $\Lambda(\lambda)$ in $[q_2-1,p_2]$. Here $p_2=\Theta(\lambda)$ but the lower endpoint is **different**. Put $A=0.0314$ and $I_+=\int_A^{0.09} g(a)\,da$. Since $B_\lambda(p_2)=1$, the two integrals of $g$ of opposite sign on $[p_2,p_2+1]$ cancel. Thus the descent area $m'$ in (2) of RotationIteration is the positive area
$$
 m'=I_+-\tfrac25(p_2-A),\qquad
 q_2-1=p_2-I_++\tfrac25(p_2-A).
$$
The zero interval between the two contributions contains $[0.09,0.95]$ by the endpoint certificates. Using the separate rational bounds for $I_+$ in the same script gives outward-rounded endpoints $16301939$ and $16312739$ in billionths for $q_2-1$. In particular
$$
 \boxed{0.016300<\Lambda(\lambda)<0.031408.} \tag{3}
$$

For sequences approaching uniform phases, [AllDepthThreshold](AllDepthThreshold.md) therefore gives passage through every power at normalized costs at most $0.016300$ under its starting hypotheses, and boundedness under its entry hypotheses at costs at least $0.031408$. The fixed-margin argument and the density qualifications of Section 4 apply to this pair of constants too. The lower endpoint $0.031400$ of (1) is not supplied as a lower bound in (3).
