# Shifting two trigonometric bounds by one mesh interval

**Status.** Analytic estimate for [LogarithmicDepth](../rivers/LogarithmicDepth.md). It has no frequency grid to compute. The whole time-dependent term uses the same mean-square primitive at every spatial frequency.

Use the notation of [PrimitiveAverage](PrimitiveAverage.md). Let $N\ge2$ be integral, put $D_0=P/\sqrt b$, and let $H$ bound the speed of the argument. Define
$$
        M_N=1.125+\log N,\qquad R_N=\frac{.792 HN}{\sqrt{3b}}.
$$

**Theorem.** If
$$
       2.125 ND_0<1,\qquad R_N+.567 D_0\le\frac1{2N},                \tag{1}
$$
there is a smooth decreasing field $f$ satisfying
$$
 \begin{gathered}
    f(z+1)=f(z)-1,\quad \int_0^1 f=0,\qquad
    \|f-f_{\rm u}\|_\infty\le M_N D_0/\pi,\\
    s=\frac1N,\qquad r=0,\qquad
    U=\frac{R_N}{4P}+\frac{2(2+\log b)M_N}{\pi^2\sqrt b}             \tag{2}
 \end{gathered}
$$
in the two path estimates of PrimitiveAverage, (1). Thus the mean error in (1) costs a constant times $D_0$ even though the bound on the distance to the affine function has a logarithm.

## 1. The two shifts

Use J. D. Vaaler's one-sided interpolation for the sawtooth function, [Some extremal functions in Fourier analysis](https://doi.org/10.1090/S0273-0979-1985-15349-2), *Bull. Amer. Math. Soc.* **12** (1985), 183–216. The elementary proof for the normalization here is [WeightedBand, Section 1](WeightedBand.md) with $N$ in place of 120. A [separate Lean development of the sawtooth estimates](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Analysis/SpecialFunctions/BeurlingSelbergVaaler/Sawtooth.html) uses degree $N-1$ for this mesh. We give the coefficient calculation needed for the additional translation.

The real polynomial $p$ of degree $N-1$ has $p(j/N)=j/N$ for $0\le j<N$ and $p'(j/N)=1$ at the interior grid points $1\le j<N$. It satisfies $p(x)\le\{x\}\le 1-p(-x)$ with both endpoint conventions. Write $a=1/N$ and set
$$
   L_i(z)=p(z-a+\alpha_i)-z+a,\qquad
   B_i(z)=1-p(-z-a-\alpha_i)-z-a .
$$
These are a lower bound on $F_i(z-a)$ and an upper bound on $F_{i,-}(z+a)$. Take $f$ to be the average over $i$ of $(L_i+B_i)/2$.

The constant coefficient of $p$ is $(N-1)/(2N)$. For $0<k<N$, $t=k/N$, its coefficient at $k$ is
$$
 c_k=\frac{(1-t)(-1+\mathrm i\cot(\pi t))}{2N}+\frac{\mathrm i}{2\pi N}.
$$
In $L_i$ the coefficient of $\mathrm e(k(z+\alpha_i))$ is $c_k\mathrm e(-t)$, and in $B_i$ it is the negative conjugate. The real part of the first coefficient is exactly
$$
           \frac{1-t+\sin(2\pi t)/\pi}{2N}.
$$
In particular the two half-differences after averaging are
$$
 \operatorname{avg}_i L_i(z)-f(z)=f(z)-\operatorname{avg}_i B_i(z)
      =\frac1{2N}+\frac1N\sum_{k=1}^{N-1}d(k/N)
                 \Re\left(\mathrm e(kz)\operatorname{avg}_i\mathrm e(k\alpha_i)\right),
 \quad d(t)=1-t+\sin(2\pi t)/\pi .                                   \tag{3}
$$
By [CosetEnergy, (2)](CosetEnergy.md) the sum of the first $l$ absolute phase means is at most $lD_0$. Use the following nonincreasing majorant of $|d(t)|$ on $(0,1)$ for partial summation. Take $1.11$ through $1/6$, $\max(d(t),.116)$ up to $.64$, and $.116$ thereafter. Indeed $.1145<d(.64)<.116$. The minimum of $d$ is at $5/6$ and exceeds $-.11$. Its derivative is at most $-2$ on $[.63,.64]$, and $d(.63)>.116$. Thus replacing $d$ by the maximum adds less than $.00002$ to the integral. The resulting integral is below $.567$, since
$$
 \frac{1.11}6+\left[t-t^2/2-\cos(2\pi t)/(2\pi^2)\right]_{1/6}^{.64}
                +.36\cdot.116<.5669 .
$$
These inequalities follow for example from $.770<\sin(.28\pi)<.771$ and $.637<\cos(.28\pi)<.638$ by the alternating series. The right sums are bounded by this integral. Thus (3) is at least $1/(2N)-.567D_0$.

## 2. A polynomial majorant for the other coefficients

We claim that
$$
             W(t)=2\pi k|c_k|
      = (1-t)\sqrt{\pi^2 t^2+
               \left(\frac{t}{1-t}+\pi t\cot(\pi t)\right)^2}
         \ \le\ (1-t)(1+5t/4+t^2).                                \tag{4}
$$
The term inside parentheses before squaring is nonnegative by $\cot x\le1/x$ for $0<x<\pi$ at $x=\pi(1-t)$. By the partial fractions of the cotangent it is
$$
     1+\frac{t}{1+t}-\sum_{j=2}^{\infty}\frac{2t^2}{j^2-t^2}
              \le 1+\frac{t}{1+t}-1.28t^2
$$
since $\pi^2/3-2>1.28$. Use $\pi^2<9.87$ and multiply the proposed difference of squares by $(1+t)^2/t$. It is bounded below by
$$
       .5-1.7475t+.065t^2+3.1741t^3+1.2232t^4-.6384t^5.
$$
This polynomial is convex on $[0,1]$, with positive slope and positive tangent intercept at $t=.4$. This proves (4).

The majorant $1+t(1-t)/4-t^3$ is at most $1.0625$, its integral is $19/24$ and its quotient by $t$ decreases. Summing the cubes, and using the harmonic sum for the second estimate, gives
$$
       \sum_{k=1}^{N-1} W(k/N)<.792N,\qquad
       \sum_{k=1}^{N-1}\frac{W(k/N)}{k}\le M_N .
$$
Indeed the first sum of the majorant is $19N/24-1/2-7/(24N)$, and the term $(1-t)/(4N)$ in the second contributes at most $1/8$. By partial summation with the decreasing majorant for $W(t)/t$, the affine error of $f$ is at most $M_ND_0/\pi$. The derivative error is at most $2\cdot1.0625ND_0<1$. This proves the claimed properties of $f$ since the affine part is $1/2-z$.

## 3. The moving term

For the difference between $L_i$ and its phase average, use [PrimitiveAverage, (5)](PrimitiveAverage.md) with paired multiplier $W(k/N)/(\pi k)$. The integrals of this difference are bounded in absolute value by $R_N T+U$ on an interval of duration $T$. The same holds for $B_i$ since the coefficient magnitudes agree. Equation (3) and (1) supply at least $R_N T$ on each side. Thus only $U$ remains, as asserted in (2). $\square$
