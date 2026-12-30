# A temporal primitive at the ends of a moving comparison

**Status.** Analytic estimate used in [LongPeriods](LongPeriods.md). The only scalar calculations in this note are for a polynomial of degree 119. The [driver](verify_long_periods.py) checks their rational bounds.

For a bounded function of period $1/P$, the nonconstant Fourier modes can be integrated at a fixed spatial point by convolution with the periodic sawtooth. In a moving integral the endpoint multipliers still have this leading term. We approximate the **kernel of the primitive** in $L^1$ and sum the error against the original bounded function at each end. Only an absolutely summable reciprocal difference then needs a bound at high frequencies.

## 1. The fixed-point bound

Write $\mathrm e(s)=\exp(2\pi\mathrm i s)$ and let $B(s)=\{s\}-1/2$ away from integers, with $B(0)=0$ and period one. For each $n\ge1$ there is a real odd trigonometric polynomial $B_n$ of degree at most $n-1$ with
$$
 \begin{aligned}
 \widehat B_n(v)&=\frac{-\omega_v}{2\pi\mathrm i v}\qquad(v\ne0),\\
 \omega_v&=
 \begin{cases}
 z\cot z,\quad z=\pi|v|/(2n),&0<|v|<n,\\
 0,&|v|\ge n,
 \end{cases}
 &\qquad \|B-B_n\|_1&=\frac1{4n}.                                  \tag{1}
 \end{aligned}
$$
This is the sawtooth case of the sharp approximation theorem of J. D. Vaaler, [Some extremal functions in Fourier analysis](https://doi.org/10.1090/S0273-0979-1985-15349-2). See also E. Carneiro, [Sharp approximations to the Bernoulli periodic functions by trigonometric polynomials, Theorem 2](https://arxiv.org/pdf/0809.4049#page=4). We give the short argument to specify the signs and degree.

Interpolate $B$ at $j/(2n)$, $0\le j<2n$. The discrete coefficients at 0 and $n$ vanish by oddness. For $0<|v|<n$ the geometric sum and its derivative give $\mathrm i\cot(\pi v/(2n))/(4n)$, as in (1). Between the $2n-1$ interior contacts, $1-B_n'$ has at least $2n-2$ distinct zeros. This exhausts the degree bound, since the derivative difference has mean one. All interior contacts are crossings and there are no others in $(0,1)$. The sign of $B-B_n$ there is $-\operatorname{sgn}(\sin 2\pi n s)$ off the grid, by its initial value. This sign is orthogonal to the polynomial. Integrating the linear function $s-1/2$ against it gives $1/(4n)$.

For $0<|v|\le n$ we use
$$
                  .822(v/n)^2\le1-\omega_v\le(v/n)^2 .             \tag{2}
$$
Indeed $(1-z\cot z)/z^2=\int_0^1 t\sin(tz)/\sin z\,dt$. The integrand increases for $0<z\le\pi/2$ since $z\cot z$ decreases. The two endpoint values of the integral are $1/3$ and $4/\pi^2$.

At fixed $z$, let $W(s,z)$ be real and one-periodic in $s$, with oscillation at most $M$ there. The mean-zero primitive of $W(Pt,z)-\int_0^1 W(s,z)\,ds$ in $t$ is $-(B*W)(Pt,z)/P$, with convolution in the first variable. Replacing $B$ by $B_n$ costs at most $M/(8nP)$ at any one endpoint. Subtract the midpoint of the range of $W$ and use (1). This works for any two endpoint arguments, even if they differ.

## 2. The oscillation of the spatial polynomial

Let $N=120$ and take the one-sided polynomial $p$ of [WeightedBand, Section 1](WeightedBand.md). We claim
$$
                            -1/6\le p(x)\le1 .                       \tag{3}
$$
Only the lower bound requires work. For $t=k/N$ put $b_k=\pi t(1-t)\cot(\pi t)+t$, $1\le k<N$. These are positive, using $z\cot z<1$ on the complementary half, and $b_k+b_{N-k}=1$. The Fourier formula there gives
$$
 p(x)=\frac{1-K(x)}2-\sum_{k=1}^{N-1}\frac{b_k}{\pi k}\sin(2\pi kx),
 \qquad K(x)=\left(\frac{\sin(\pi Nx)}{N\sin(\pi x)}\right)^2 .
$$
In particular $1-p(-x)-p(x)=K(x)$. Thus $p(x)\ge x-K(x)$ on $[0,1)$. On $[.8/N,1-.8/N]$, $K(x)\le(N\sin(.8\pi/N))^{-2}<1/6$. On the remaining interval next to one, use $K\le1$.

For $x=u/N$, $0\le u\le.8$, the sine upper polynomial through degree five gives
$$
       p(x)\ge \frac{1-K(x)}2-u+.885u^3-.569u^5 .
$$
Indeed $\sin y\le y-y^3/6+y^5/120$ for $y\ge0$ by successive integration from $\cos y\le1$. The bounds used for the two sums are
$$
 \frac{4\pi^2}{3N}\sum b_k t^2>.885,\qquad
 \frac{4\pi^4}{15N}\sum b_k t^4<.569 .
$$
The same upper polynomial and the cubic lower bound for the denominator give $\sqrt K\le1-1.644u^2+.815u^4$ by multiplication. To check positivity of
$$
 \frac16+\frac{1-(1-1.644u^2+.815u^4)^2}2-u+.885u^3-.569u^5
$$
put $u=a+.4v$ at $a=0,.4$. If the coefficients of $v^j$ are $c_j$, then $\sum_{j\le i}c_j\binom ij/\binom8j>.015$ for $0\le i\le8$ in both cases. These are the coefficients in the nonnegative basis $\binom8i v^i(1-v)^{8-i}$, by the binomial identity. The driver uses $3.14159<\pi<3.14160$ and the first twelve terms for sine and cosine on the nearer half, with the next term and angular error bounded outwards. This proves (3).

## 3. The moving endpoint formula

Take a periodic list $\alpha_i$ of length $\ell$. The two actual time functions, up to a term independent of time at fixed $z$, are
$$
 W(s,z)=p(z-1/240+\alpha_{\lfloor\ell s\rfloor})
 \quad\text{or}\quad
 W(s,z)=1-p(-z-1/240-\alpha_{\lfloor\ell s\rfloor}).
$$
An arbitrary cyclic shift of the list is allowed. Use $s=Pt$ and let the spatial input $z=z(t)$ be absolutely continuous with slope $u$ as in [CoherentSpectrum](CoherentSpectrum.md). For $k>0$, $v\ne0$ the exponential $\mathrm e(kz-vPt)$ there gives the endpoint multiplier $G_{kv}(u)/(2\pi\mathrm i)$, where
$$
             G_{kv}(u)=\frac1{\sqrt k}L\left(\frac{ku-vP}{\sqrt k}\right).
$$
Here $L$ is the real odd multiplier of [PhaseEnergy, (5)](PhaseEnergy.md). The negative spatial indices are included by conjugation. At each endpoint freeze $z$ at its value there. Split
$$
 G_{kv}(u)=
 \left[G_{kv}(u)+\frac{1-\omega_v}{vP}\right]
                         -\frac{1-\omega_v}{vP}.                    \tag{4}
$$
After restoring the factor $1/(2\pi\mathrm i)$ and summing the last term against the time coefficients, it is exactly $-((B-B_n)*W)(Pt,z)/P$. There is no spatial constant with nonzero time frequency. By (1) and (3) the total cost of this term at both ends is at most
$$
                        \frac{7}{24nP}\le\frac{7}{24\cdot680}
                          \quad\text{if }nP\ge680 .                  \tag{5}
$$
For the bracket in (4), replace the kernel $J$ in PhaseEnergy by
$$
                 J^\sharp_{kv}(u)=\frac1\pi
                   \left|G_{kv}(u)+\frac{1-\omega_v}{vP}\right| .   \tag{6}
$$
It already accounts for both endpoints. The residual, derivative and jump kernels are unchanged. In particular (4) is applied only at the outer endpoints, after summing all slope jumps.

For $|v|>n$, $|u|\le4.65$, $k\le119$, $c\le2.7$, the multiplier is reciprocal because $680-4.65k>2.7\sqrt k$. Thus the bracket is $1/(ku-vP)+1/(vP)$, of order $1/v^2$. To justify the integration with a discontinuous time function first take Fejér means in time. These finite sums have multipliers in $[0,1]$. The oscillation in (3) is preserved by this averaging, so (5) holds uniformly. Away from the finitely many time jumps on a bounded interval the means converge coefficientwise in the finite spatial polynomial, and bounded convergence applies along $z(t)$. The reciprocal differences and the derivative tails are absolutely summable. This proves the estimates with no translation of $z(t)$ in time. $\square$
