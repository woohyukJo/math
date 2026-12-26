# Uniform margins for the rotation and the digit averages

Use $D=b-1$, a doubling cycle $(d_i)$ modulo $D$, $\alpha_i=d_i/D$, and its uniform measure $\mu_b$. The functions $f_j$ and sign endpoints $p_j,q_j$ are those of [RotationIteration](RotationIteration.md). We first work with any invariant measure $\mu$ and write $\Lambda=\Lambda(\mu)$. All logarithms without a base are natural.

## 1. Quantitative signs at every scale

For $0<\tau<1/100$ put $g_j=(\tau/32)^{j+1}$. Whenever $(j+2)\tau<1/32$,
$$
 f_j(\Lambda-(j+1)\tau)\ge g_j,\qquad
 f_j(\Lambda+1+(j+1)\tau)\le -g_j . \tag{1}
$$
The small shift at each step avoids asking for strictness at any of the endpoints.

**Initial signs.** We use $-1/8\le\Lambda\le1/6$ from [BroadRows, Section 2](../rivers/BroadRows.md), obtained just from the two integrals of [UnitRotation](UnitRotation.md). For $\mu=\delta_0$ use $f_0(s)=-\lfloor s\rfloor$ directly. Otherwise take $V=1-f_0$, $I(z)=\int_0^z1/V$, $\theta=p_1$ and $g=1-q_1$ as in UnitRotation. If $\Lambda<\tau/2$, then $f_0(\Lambda-\tau)\ge\tau/2$ since $f_0(s)\ge-s$. In the other case use the point $r$ with $I(1/2)-I(r)=1/2$ from the half-time inequality. We have $r\ge\theta\ge\Lambda$ and
$$
 r=\int_r^{1/2}\frac{f_0}{1-f_0}
   \le \frac{f_0(\Lambda-\tau)}{2(1-f_0(\Lambda-\tau))}.
$$
This suffices on the positive side.

If $\Lambda\ge-\tau/2$, use $f_0(s)\le1-s$ for the negative side. Otherwise $g\ge-\Lambda>\tau/2$. Now
$$
 g\le\int_{1/2}^1\frac{-f_0}{1-f_0}.
$$
On the last interval of length $g$ the integrand is at most $1/2$, since $f_0(s)\ge-s$. On the rest it is at most $-f_0(\Lambda+1+\tau)$ by monotonicity and $\Lambda+1\ge1-g$. This gives the required bound.

**A one-period lower estimate.** Use $f=f_j$, $\phi$ and $B$ of RotationIteration, $p'=p_{j+1}$, $q'=q_{j+1}$. Suppose (1) holds and put
$$
 A=\Lambda-(j+3/2)\tau.
$$
There is a Lipschitz comparison $Y$ on $[0,1]$ with $Y(0)=0$ and
$$
 \dot Y(t)\le f_-(A+t-Y(t)),\qquad
 \tau g_j t/4\le Y(t)\le t . \tag{2}
$$
If $f_-(A)\ge1$, use $Y=t$. Otherwise $B(A)$ is finite and
$$
 B(A)\ge B(A+\tau/2)+(\tau/2)g_j>1+(\tau/2)g_j .
$$
In fact on $[A,A+\tau/2]$ we have $f\ge g_j$ and on its translate by one we have $f\le0$, since $p_j\le1/2$ and $\Lambda\ge-1/8$. Also $A+\tau/2<p'$. Define $Z$ by $\int_A^{Z(t)}\phi=t$ and set $Y=A+t-Z$. It has (2) by the initial-interval average bound on $\phi$ from RotationIteration. The derivative estimate uses the inverse time change, and $Z$ stays between $A$ and $A+1$. All these comparison paths have an absolute Lipschitz bound by (2) of [GeometricThreshold](GeometricThreshold.md).

For parameters $a<A$ an integer height cannot be crossed downwards in the rotation rule. In a full period before reaching the next integer, compare with $Y$ shifted up by the starting fractional height, as in RotationIteration. Each such period gains at least $\tau g_j/4$. Thus it takes at most $2+4/(\tau g_j)$ periods per integer level, proving the next positive bound, also after taking a right limit at $\Lambda-(j+2)\tau$.

**The negative bound.** Let $a=\Lambda+1+(j+2)\tau$, $q=q_j$. In $0<y\le1$ write $z=a+t-y$ for one time period. Since $a>q'\ge q$, the top is an upper barrier. We show that after one seam the starting argument is at least $p'+(j+3/2)\tau$, unless zero has already been reached.

Take $t_0=1+q-a+\tau/4$. This is between zero and one since $q\ge1/2$, $a\le1+1/6+1/32$ and $a-q\ge(j+2)\tau$. At $t_0$ we have $z\ge q+\tau/4$. The time to reach $p'+1$ is at most
$$
 \int_q^{p'+1}\phi=q'-q
$$
by (2) of RotationIteration, and thereafter the speed of $z$ is at least one. The time left over is at least $a-q'-\tau/4\ge(j+7/4)\tau$, as required.

At a subsequent unit start $z\ge p'+(j+3/2)\tau$ we have
$$
 B(z)\le 1-\tau g_j/4 .
$$
Indeed integrate the difference $\phi(s)-\phi(s+1)$ over $p'+(j+1)\tau\le s\le p'+(j+3/2)\tau$. There $f(s)\ge0$ since $p'\le1/6$ and $q\ge1/2$, while $f(s+1)\le-g_j$. Thus the difference is at least $g_j/(1+g_j)\ge g_j/2$. The integral $B$ at the lower endpoint is at most one. During a unit the argument consequently increases by at least $1+\tau g_j/4$, using speed at least one after increasing by one since $p'+1\ge7/8>p_j$. No path can stay in the strip longer than $3+4/(\tau g_j)$ periods. This proves the next negative bound by the same integer-level count. Induction proves (1).

## 2. Finite sums on arbitrary cycles

For each fixed $\zeta>0$, any $n\le b$ consecutive indices and any real $z$ we have
$$
 \left|\sum_{i=i_0}^{i_0+n-1}
 \left(\lfloor2\alpha_i\rfloor-\lfloor z+\alpha_i\rfloor-f_0(z)\right)\right|
 \ll_\zeta b^{1/2+\zeta} , \tag{3}
$$
now with $f_0$ at the **actual** measure $\mu_b$. The constant is uniform over the period, starting rotation and argument. There is no replacement by Lebesgue measure.

Since $\lfloor2\alpha_i\rfloor=2\alpha_i-\alpha_{i+1}$, the first term can be replaced by $\alpha_i$ at total cost at most one. The resulting summand is a centered sawtooth. Full periods cost zero. We may restrict to fewer than one period. The zero cycle is immediate. Otherwise write the cycle as $a2^i/r\bmod1$ in lowest terms, with $r$ odd and period $l$, and let $e_N(t)=\exp(2\pi\mathrm i t/N)$.

For $1\le k<r$ and any integer $v$,
$$
 \left|\sum_{i=0}^{l-1}e_l(vi)e_r(ka2^i)\right|
 \le \sqrt{r\gcd(r,k)} . \tag{4}
$$
Average the expression over all cyclic shifts $j$ to obtain $l^{-1}\sum_{i,j}e_l(v(i+j))e_r(ka2^i 2^j)$. Apply Cauchy–Schwarz in $i$ and enlarge the outer sum of squared magnitudes by using all residues $x\bmod r$ in place of the distinct $2^i$. Orthogonality in $x$ leaves at most $l\gcd(r,k)$ pairs $j,j'$ with $r\mid k(2^j-2^{j'})$. This proves (4). Expanding a consecutive interval of indices into its finite Fourier series costs $O(\log(2l))$ in the sum of absolute normalized coefficients, by the finite geometric sum. Subtracting its length times the period average only removes the zero frequency. Therefore this factor times (4) bounds the centered interval sum of each character of the residue grid.

On the grid of denominator $r$, the function $\alpha-\lfloor z+\alpha\rfloor$ has bounded cyclic variation independently of $z$. Its normalized Fourier coefficients at $1\le k<r$ are $O(1/\min(k,r-k))$ by taking one cyclic difference. Finally
$$
 \sum_{k=1}^{r-1}\frac{\sqrt{\gcd(r,k)}}{\min(k,r-k)}
 \ll\log(2r)\sum_{d\mid r}d^{-1/2}
 \ll_\zeta r^{\zeta/2}\log(2r).
$$
For the last inequality bound the factor for each prime $p$ by $(1-p^{-1/2})^{-1}$. For large primes this is at most $p^{\zeta/2}$, and the finitely many others contribute a constant. The two logarithms fit in the remaining factor $O_\zeta(b^{\zeta/2})$. As $r\le b-1$, this proves (3).

The [quantitative transfer](ScaleError.md) uses only a fixed saving in the exponent of (3).
