# One-sided interpolation and a weighted band of time frequencies

**Status.** Hand estimate with [rational checks](verify_weighted_band.py). The interpolation uses the classical one-sided trigonometric approximation to the sawtooth function. See J. D. Vaaler, [Some extremal functions in Fourier analysis](https://doi.org/10.1090/S0273-0979-1985-15349-2), *Bull. Amer. Math. Soc.* **12** (1985), 183–216. We give the derivation and the subsequent estimates for this application.

Put $B=2^{23}\le b<3\cdot2^{22}$ and consider a stable doubling cycle of fractions $\alpha_i$ of period $\ell$ and reduced denominator $m=b-1$. Suppose $P=b/\ell\le3$. Write
$$
 F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\qquad f_0=\operatorname{avg}_iF_i .
$$

**Theorem.** There is a smooth nonincreasing field $f$ with $f(x+1)=f(x)-1$ and $\int_0^1 f=0$ such that
$$
 \begin{split}
      |f(x)-(1/2-x)|&\le .0011,\qquad |f_0(x)-(1/2-x)|\le.0016,\\
      \|1+f'\|_\infty&\le .081,\qquad \|1+f'\|_2\le .0062 .
 \end{split}                                                       \tag{1}
$$
For $|A|\le3.07$ use the rules of [ClockMatching, (1)](ClockMatching.md) with costs $A-\eta_2$ on the lower side and $A+\eta_2$ on the upper. For every initial rotation and every positive integer $n$,
$$
 \begin{gathered}
     X_{nb}-X_0\ge n(Rf)(A)-1.013,\qquad
                  X_{nb}-X_0\le n(Rf)_-(A)+1.013\\
     \text{respectively},\qquad
                  \eta_2=1/240+32.74/\sqrt b+260/b .               \tag{2}
 \end{gathered}
$$
We use a polynomial of degree 119 in the spatial frequency. In the time frequency, each mode may contribute partly to a squared norm and partly to an integration by parts.

## 1. Interpolation at 120 points

Write $\mathrm e(x)=\exp(2\pi\mathrm i x)$ and $N=120$. There is a real trigonometric polynomial $p$ of degree at most $N-1$ satisfying
$$
      p(j/N)=j/N\quad(0\le j<N),\qquad
                 p'(j/N)=1\quad(1\le j<N).
$$
Its constant coefficient is $(N-1)/(2N)$. For $0<k<N$ put $t=k/N$. Its coefficient at $k$ is
$$
           c_k=\frac{(1-t)(-1+\mathrm i\cot(\pi t))}{2N}
                                    +\frac{\mathrm i}{2\pi N}.
$$
Indeed on the grid $c_k+c_{k-N}$ is the discrete coefficient of the values, $(-1+\mathrm i\cot(\pi t))/(2N)$. The grid derivative coefficients at $k\ne0\bmod N$ equal $-1$, by taking $p'(0)=1-N$. This gives the formula and verifies both conditions by inversion. The negative coefficients are complex conjugates.

On $[0,1]$ the function $p(x)-x$ is nonpositive. Its derivative has a zero in each open interval between the first $N$ consecutive grid points and at the $N-1$ interior contacts with prescribed derivative one. These $2N-2$ zeros exhaust the degree bound counting multiplicities, so they are simple. The derivative starts negative. Thus the contacts away from zero are maxima, and the function decreases from the last contact to one. Periodicity gives
$$
                    p(x)\le\{x\}\le 1-p(-x) .
$$
The upper bound allows the left limit at an integer.

Let $a=1/(2N)$. Bound $F_i(z-a)$ from below by $p(z-a+\alpha_i)-z+a$ and $F_{i,-}(z+a)$ from above by $1-p(-z-a-\alpha_i)-z-a$. Both bounds have affine part $1/2-z$. The coefficients on $\mathrm e(k(z+\alpha_i))$ are
$$
 \frac{\mathrm i}{2\pi k}(A_k\mp\mathrm i D_k),\qquad
 A_k=\frac{\pi t(1-t)}{\sin(\pi t)}+t\cos(\pi t),
             \qquad D_k=t\sin(\pi t) .
$$
Take $f$ to be the average of the two full phase means. The spatial charge for the two frequency signs combined is
$$
                 w_k=\frac{\sqrt{A_k^2+D_k^2}}{\pi k}.
$$

## 2. Controlling the full means

Let $t_0=\varphi(m)/\ell$. Then $t_0<P$ and $t_0\le2$. At $t_0=1$ the modulus is an odd prime power. At $t_0=2$ it has at most two prime factors, since $2^{\omega(m)-1}\mid t_0$ by the least common multiple of the local unit orders. In the second case it cannot be divisible by three because that gives $P>3$. Use the following bounds $p_+$ on $P$, by $P=t_0(b/(b-1))\prod_{p\mid m}p/(p-1)$.
$$
\begin{array}{l|c|rr}
 \text{case}& p_+ &\text{directed charge}&\text{middle charge}\\\hline
 t_0=1&1.501&27.565&27.200\\
 t_0=2,\ 35\mid m&2.917&32.538&32.729\\
 t_0=2,\ 5\mid m,\ 7\nmid m&2.751&32.358&32.579\\
 t_0=2,\ 7\mid m,\ 5\nmid m&2.567&31.681&31.788\\
 t_0=2,\ (35,m)=1&2.384&31.300&31.233
\end{array}                                                        \tag{3}
$$
The last two columns round the estimates from Section 5 upwards.

For $C_k=\operatorname{avg}_i\mathrm e(k\alpha_i)$ write $C_k=C_k^*+C_k^0$ with $C_k^0$ the transform of uniform measure on the units. By [CosetEnergy, (1)–(2)](CosetEnergy.md), for every positive integer $n$,
$$
  \sum_{k\le n}|C_k^*|^2\le n\Gamma^2,\qquad
  \sum_{k\le n}|C_k^*|\le n\Gamma,\qquad
  \sum_{k\le n}|C_k^0|\le n\delta_0,\qquad
       \Gamma=\frac{P}{2\sqrt b},\quad\delta_0=\frac{2P}b .
$$
The last inequality follows by summing the Ramanujan majorant $\sum_{d\mid(m,k)}d|\mu(m/d)|/\varphi(m)$, with the Möbius function $\mu$. The first two use $1-1/t_0\le1/2$.

Take $U_k=\max_{k\le j<N}|A_j|$. The rational bounds give $\max U_k<1.04$, $\sum U_k<.66N$ and $\sum U_k^2<.57N$. Thus for $e=f-(1/2-x)$, partial summation and Parseval give
$$
 \begin{split}
    \|e\|_\infty&\le1.04(\Gamma+\delta_0)H_{N-1}/\pi,\\
    \|e'\|_\infty&\le 2\Gamma\sum U_k+2.08 N\delta_0,\\
    \|e'\|_2&\le \Gamma\sqrt{2\sum U_k^2}+2.08 N\delta_0 .
 \end{split}                                                       \tag{4}
$$
Here $H_j$ denotes a harmonic number. Use also the discrepancy bound of CosetEnergy, (3), with $h=2000$ for $f_0$. This gives (1). The remaining difference between either full mean of Section 1 and $f$ is at most
$$
 \sum_{k=1}^{N-1}\frac{\sin(\pi k/N)}{\pi N}|C_k|
      \le \frac{\Gamma}{\pi\sqrt2}+\frac{\delta_0}{\pi}
      \le\frac{.226\,p_+/2+.0007}{\sqrt b}.                         \tag{5}
$$
Use Cauchy–Schwarz on $C_k^*$ and the sum of the squared sines.

## 3. Time integration

Take a reference $Y$ as in [JumpSpectrum, Section 1](JumpSpectrum.md) for the field $f$ at $A$, with no shift of the clock. Write $\xi=A+t-Y$, $u=\xi'$. Use an angular separation $\theta\ge0$ in addition to $a$ and the time-centering cost. Compare over any interval of length $T$ on which the adverse height gap is between $20/b$ and a proposed ceiling. The unwrapped comparison argument is $z=\xi-\theta$ on the lower side and $\xi+\theta$ on the upper. Let $|u|\le H$. Use the same centered time convolution with radius $L_0=\beta/\sqrt b$ as in JumpSpectrum, the sum of two independent uniforms on $[-L_0/2,L_0/2]$. Extend $z$ constantly beyond the two ends. The angle $HL_0$ covers the change of $z$ on every such shift, and the two ends cost at most $L_0/3+HL_0^2$.

In detail, on the lower side use $F_t(z(t)-a-HL_0)$ with $F_t=F_{\lfloor bt\rfloor+l}$ at any initial phase $l$. Shift time by the convolution variable $s$ and bound $F_{t+s}(z(t+s)-a-HL_0)$ below by $F_{t+s}(z(t)-a)$ before using the polynomial. The upper side is reversed. Thus no monotonicity of the interpolating polynomial is required. Restore both integer staircases by translation. As in JumpSpectrum, the discrete rate correction costs at most $12T/b$. The constant time mode costs (5) times $T$, apart from the reference value and its angular surplus.

For $k>0$ with $g=(k,m)$ write $n_g=\operatorname{ord}_{m/g}(2)$, $R=b/n_g$. The nonconstant time coefficients of $\mathrm e(k\alpha_{\lfloor bt\rfloor+l})$ have magnitudes at most $\sqrt{m/g}/n_g$, including all aliases, by the reduced-period calculation of JumpSpectrum. In units of $1/\sqrt b$ take the bound $R/\sqrt g$. The time smoothing uses multipliers at most $\min(1,M^2/(vR)^2)$ for $v\ne0$ and $M\ge1/(\pi L_0)$. We must sum the magnitudes of
$$
              Z_v=\int_I\mathrm e(kz(t)-vRt)\,dt
$$
with these weights and the spatial weight $w_k$ over $1\le k<N$.

## 4. Dividing the same modes between two estimates

Let $d=.0011$ and let $I_k=k[A+1/2-1-d,A+1/2+1+d]$, containing the possible values of $ku$. Let $r_v$ be the distance from $vR$ to $I_k$. For $h>0$ assign fraction
$$
          \omega_v=\min(1,h^2/r_v^2)
$$
to a squared-norm estimate, using one at distance zero. Then
$$
 R\sum_{v\ne0}\omega_v|Z_v|
        \le\sqrt{1+\Lambda/R}\,(RT+1/4),\qquad
          \Lambda=2(1+d)k+8h/3 .                                    \tag{6}
$$
Indeed $\sum\omega_v^2\le1+\Lambda/R$ by integrating the lengths of the superlevel intervals. For the other factor fold the time integral modulo $1/R$. If $RT=q+\tau$ with $q$ integral and $0\le\tau<1$, each point on the folded interval sees $q$ or $q+1$ terms, the latter on a proportion $\tau$. Parseval gives
$$
        R^2\sum_v |Z_v|^2\le q^2+(2q+1)\tau\le(RT+1/4)^2 .
$$
This is the integral version of [BlockSpectrum, (5)](BlockSpectrum.md).

On the remaining fraction integrate by parts with reciprocal $1/(2\pi\mathrm i(ku-vR))$. For a fixed slope, on either side of $I_k$ let $y$ be the distance of $ku$ to the corresponding end of $I_k$. Write $T_0=M+Hk$, and for $x>h$ let $D(x)$ be one through $T_0$ and $M^2/(x-Hk)^2$ afterwards. This majorizes the time multiplier at distance $x$. The two functions to sum on that side are
$$
     \frac{(1-h^2/x^2)D(x)}{x+y},\qquad
     \frac{1-h^2/x^2}{(x+y)^2}.
$$
The first is used at the endpoints, the second along each change of slope, including the intervening segment at a jump. The sums are decreasing and convex in $y$. For the two sides together we may therefore use $y=0,2k$ for upper bounds, since the two actual distances sum to $2(1+d)k$.

For either function the lattice sum multiplied by $R$ is at most its integral plus $R$ times its maximum. Indeed each superlevel set is an interval. Without $D$ the derivative sign for either power $j=1,2$ is the sign of $2h^2(x+y)-jx(x^2-h^2)$, changing once. For $x>T_0>2h$ the multiplier makes the first product decreasing, as is seen by taking the logarithmic derivative. Write $t=h+2k$. The resulting bounds for the two functions, **already summed over both sides**, are $J+Rj$ and $V+Rv$, where
$$
\begin{split}
 J&=\log(T_0/h)+\log((T_0+2k)/t)+1
              -(1+h/t)(1-(h/T_0)^2)/2,\\
 j&=.385/h+\min(.385/h,1/t),\\
 V&=2/(3h)+\min\{2/(3h),\,1/t-h/(3t^2)\},\\
 v&=1/(4h^2)+\min\{1/(4h^2),\,1/t^2\}.
\end{split}                                                        \tag{7}
$$
For the first integral the tail above $T_0$ costs at most $1/2$ on each side. In the subtracted part below $T_0$ use $x/(x+y)\ge h/(h+y)$. For the second integral the exact value at zero is $2/(3h)$. Use the same fraction squared for the subtracted part at $2k$. The two maxima at $y=0$ are $2/(3\sqrt3 h)<.385/h$ and $1/(4h^2)$.

## 5. Total cost

The two sectors used in (3) have the following parameters. Take $h=\alpha\lfloor2^{32}\sqrt k\rfloor/2^{32}$.
$$
 \begin{array}{c|rrrrrr}
 \text{sector}&\alpha&\beta&M&H&\rho&\mathcal V\\\hline
 \text{directed}&2.50&.20&5700&4.6&1.015&9.80\\
 \text{middle}&2.25&.36&3150&2.4&1.089&7.60
 \end{array}
$$
The middle sector uses $-1.80\le A\le .09$. The directed sector covers $[-3.07,-1.80]$ and $[.93,3.07]$. The open interval $(.09,.93)$ is inside the sign plateau of $Rf$ by [LayeredProfile, Section 1](LayeredProfile.md) and (1). Monotonicity at the two boundary cells suffices there.

Use the variation estimate of [SeamVariation, Section 2](SeamVariation.md) on cost cells of length $.01$. With at most $T+1$ time seams this gives $\operatorname{Var}u\le v_0 T+e_0$ where $\rho v_0+e_0\le\mathcal V$. An error rate $R_0$ before applying the angular surplus costs at most $\rho R_0$ in total angle plus height. In the middle this uses $1/(1-.081)<1.089$. On the directed intervals use the reciprocal and mean-square choices of [CoherentSpectrum, Section 4](CoherentSpectrum.md) at (1), retaining the smaller bound. The checks give at most $1.015$. The option requiring feedback from spatial crossings has factor at least $1.48$ and is never needed here.

Combining (6)–(7), the normalized charge in (2) is at most
$$
 \begin{split}
 \beta(H+1/3)+.001
  +\rho\left(.226\,p_+/2+.0007+12/2896\right)
  +\sum_{k=1}^{N-1}\frac{w_k}{\sqrt g}
  \left[(\rho R+1/4)\sqrt{1+\Lambda/R}
       +\frac{J+Rj}{\pi}+\mathcal V\frac{k(V+Rv)}{2\pi}\right].
 \end{split}                                                       \tag{8}
$$
Indeed $\sqrt b\,HL_0^2<.001$. The two endpoints of the integral account for $1/\pi$ and the derivative along the slope for $k/(2\pi)$. We first sum the actual rates and fixed errors, then use the single bound on their combination. In particular the first expression in brackets is increasing for $R\ge1$ by differentiation. Thus use $R\le p_+ g$ everywhere in (8).

The bracket after this substitution divided by $\sqrt g$ is convex in $\sqrt g>0$. For the first part split the two terms of $\rho R+1/4$. They give multiples of the Euclidean norms of $(\sqrt g,\sqrt{\Lambda/p_+})$ and $(1/\sqrt g,\sqrt{\Lambda/p_+}/g)$. The other terms are positive multiples of $\sqrt g$ or its reciprocal. At each $k$ it therefore suffices to check two endpoints. The lower one is the gcd of $k$ with the forced prime product $1,35,5,7,1$ in the five rows of (3). For the upper one remove all factors of the primes excluded in the row, including two. In the second row retain only factors 5 and 7, since these are all the prime divisors of $m$. These tests give (3).

Finally $32.74/2896+260/B<.013$. The adverse strip and the displacement comparison of [ShiftedSeams](ShiftedSeams.md) therefore give (2), allowing the same partial-step reserves as in JumpSpectrum. $\square$
