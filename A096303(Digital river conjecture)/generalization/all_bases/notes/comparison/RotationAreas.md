# Recovering the second rotation width from two areas

**Status.** Hand estimates with [rational checks](../rivers/verify_three_digits.py). These bounds use the entire phase cycle, independently of its starting point.

Put $B=2^{25}\le b<2B$. Use the centered field $f$ of [CenteredAverage](CenteredAverage.md) on a nonzero stable cycle of length $\ell$ with $P=b/\ell\le48$. Assume $|f(z)-(1/2-z)|\le d=.035$. This holds for the field of [JumpSpectrum](JumpSpectrum.md) by the full mean calculation there, which does not use any rotation estimates. Write $G=Rf$, $p_i,q_i,d_i=1+p_i-q_i$ as in [RotationIteration](RotationIteration.md). We prove
$$
 \begin{gathered}
  .077<p_1<.087,\qquad .118<d_1<.128,\\
  d_2<.0225,\qquad q_2-1>.0018,\qquad
  G(x)-G_-(x+1+\theta)\ge1/4\quad(\theta>0).
 \end{gathered}                                                     \tag{1}
$$

## 1. The primitive of the first field

Put $e(z)=f(z)-(1/2-z)$. This is periodic with mean zero. We have
$$
  \left|\int_I e\right|\le E=.211 P/\sqrt b,\qquad
                   \int_0^1e^2\le E_2=.191 P^2/b                  \tag{2}
$$
for any interval $I$. Indeed, let $m$ be the reduced odd denominator of the cycle. Its number of distinct prime divisors is at most six, since $\ell\le m/2^{r-1}$ with $r$ such divisors by the least common multiple of the prime-power unit group orders. At nonzero frequency $k$, [MovingArgument, (3)](MovingArgument.md) bounds the absolute Fourier coefficient by
$$
             \frac{P}{2\pi |k|\sqrt b}\sqrt{(k,m)} .
$$
The smoothing multiplier is at most one in modulus. Integrating each frequency over an interval costs at most $1/(\pi|k|)$, and the second assertion uses Parseval. The two constants to bound are therefore at most
$$
 \frac16\prod_{p\mid m}\left(1+\frac{\sqrt p-1}{p^2-\sqrt p}\right),
             \qquad \frac1{12}\prod_{p\mid m}(1+1/p).
$$
These follow by allowing all exponents at primes of $m$ in the factors of the sums over $k^{-2}$. Both products are largest with the first six odd primes.

Write $p=p_1$, $q=q_1$ and $\phi(z)=1/(1-f(z))$ wherever the denominator is positive. At $u=z+1/2>d$,
$$
       \phi(z)=\frac1u+\frac{e(z)}{u^2}
                      +\frac{e(z)^2}{u^2(u-e(z))}.
$$
On the interval of length one starting at $z$ the integral of the middle term has absolute value at most $E(u^{-2}-(u+1)^{-2})$ by integration by parts, since the primitive begun there vanishes at the other end. The last term integrates to at most $E_2/(u^2(u-d))$. With $u=.577,.587$, the resulting lower and upper estimates for the integral of $\phi$ are respectively above and below one. This proves the bounds for $p$, and $\int_p^{1+p}\phi=1$.

Put $D(x)=x-\log(1+x)$ and take $q_0$ to be the right endpoint of the zeros of $f$. Then
$$
 D(.577)-E-2E_2\ \le\ d_1=\int_{q_0}^{1+p}(1-\phi)
       \ \le\ D(.587)+E/(1-d)^2+d^2/(2(1-d)).
$$
For the lower bound start the integral at $1/2$, which can only decrease it. For the upper bound use the expansion from $q_0$, dropping the nonpositive quadratic contribution. The linear integral on any of these intervals costs at most $E$ times the starting weight, by integration by parts. The uniform integrand $1-1/u$ between $q_0$ and $1/2$ has integral of absolute value at most $d^2/(2(1-d))$. This proves the stated bounds on $d_1$.

## 2. Speeds and the time lost at the first seam

In [ReturnSeparation, Section 1](ReturnSeparation.md) we can use
$$
 L=1+\frac{1-2d}{.587+d},\qquad H=1+\frac{1+2d}{.577-d}.
$$
The proof there uses the two ratios with $p+1/2$ in place of $.587,.577$. For $0<s\le .1$, if $(L^k-1)s>1$, the positive speed at $p-s$ is at least $1/k$. Start at an integer at a time seam and repeat on blocks of $k$ full periods, since a reached integer cannot be lost. On the negative side at $q+s$ the analogous magnitude is at least $1/(k+1)$, with one preparatory period as in [SignedEntrance, Section 6](../rivers/SignedEntrance.md). These estimates use $p+.1<.5-d$ and $q+.1<1.5-d$. Since
$$
          (L^4-1)^{-1}+(L^3-1)^{-1}<.118,\qquad (L^3-1)^{-1}<.1,
$$
the opposite-sign argument of that section gives the drop in (1). For equal signs it gives at least $1/2-d$. We also have $G_-(p-s)\le 1/j$ if $H^j s+.128<1$ by ReturnSeparation.

For the descending speed we need an **upper** bound. For $0<s\le .128$ we claim
$$
 H^n(1.587+d)(\exp s-1)<1+s-.128
       \quad\Longrightarrow\quad -G(q+s)\le 1/(n+1)
                      \qquad(n\ge0).                               \tag{3}
$$
Consider a completed descent from one integer to the next. Translate these levels to one and zero and start at the last departure from one. Its time fraction $t_0$ is strictly positive since $q+s-1<.5-d$. The open-strip argument $\xi_0=q+s+t_0-1$ at departure satisfies $\xi_0\ge q_0$. In fact a smaller argument would force a positive velocity or keep the path at the upper boundary through an initial flat part. In the strip we have $\xi=q+s+t-y$, with local time $t$, and $\xi'=1-f(\xi)$. Extend this free equation up to the next time seam even if the lower boundary has already been reached. At the seam the left argument $\xi_1$ satisfies
$$
 \int_{1+p}^{\xi_1}\phi
   =1-t_0+\int_{q_0}^{\xi_0}\phi-(q-q_0)
   \le1-t_0+\xi_0-q=s .
$$
Here $\int_{q_0}^{1+p}\phi=q-q_0$. Thus $\xi_1\le1+p+u_1$, with $u_1=(1.587+d)(\exp s-1)$.

A subsequent full period starting at argument at most $p+u$ has final argument at most $1+p+Hu$, as long as the comparison is needed. Indeed the free solution from $p+u$ satisfies
$$
           \int_{1+p}^{1+p+u'}\phi=\int_p^{p+u}\phi .
$$
The lower and upper logarithmic bounds give $u'\le Hu$. Order in the free equation applies from any smaller starting value. At a time seam the argument in the same strip decreases by one. A hit of zero would force the free final argument to be at least $1+q+s=1+p+(1+s-d_1)$, since the free height continues decreasing after the hit. The strict inequality in (3) excludes a hit in the initial part and the next $n$ periods. Consequently at least $n+1$ interior time seams are used for each net descent of one. The same test holds at slightly larger $s$, giving (3) for the right-continuous velocity.

## 3. The area calculation

Set $X=p-p_2$, $Y=1+p_2-q=d_1-X$. By the sign rule and [LayeredProfile, (1)](LayeredProfile.md), $0\le X\le d_1$, $p_2<.031408+d<p$ and $G_-(p_2)<1$. Therefore
$$
 d_2=\int_0^X\frac{G(p-s)}{1-G(p-s)}\,ds
     =\int_0^Y\frac{-G(q+s)}{1-G(q+s)}\,ds .                       \tag{4}
$$
Use step $h=10^{-4}$ on $[0,.128]$. All the bounds below are nondecreasing in $s$.

* Bound the first integrand below by $1/(k-1)$ for the first $k\ge2$ with $(L^k-1)\min(s,.1)>1$, and by zero at zero.
* Bound it above by $v/(1-v)$ with $v=.5+d-.077+s$ from the geometric bound. Also take the minimum with $1/(j-1)$ when $j\ge2$ and $H^js+.128<1$.
* Bound the second integrand above by $1/(n+2)$ using (3), replacing $\exp s-1$ by $s+s^2/(2(1-s/3))$. The quotient of this upper bound for the exponential difference by $1+s-.128$ increases. Use the largest passing $0\le n\le24$.

For $ih\le X\le(i+1)h$, the lower sum for the first area through $ih$ cannot exceed the upper sum for the second through $.128-ih$. Discard intervals violating this. On the remaining intervals take the minimum $U_i$ of that second upper sum and the first upper sum through $(i+1)h$. The checks give $U_i\le .022340$ and $.077-(i+1)h-U_i\ge .001826$. Since $q_2-1=p-X-d_2$, this proves (1). $\square$
