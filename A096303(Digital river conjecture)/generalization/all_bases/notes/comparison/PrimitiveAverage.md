# A mean-square bound for moving digit averages

**Status.** Hand proof. The estimate is uniform in the period, the denominator and the initial phase. It applies to every Lipschitz path, including paths with arbitrarily many changes of direction. The only arithmetic input for the moving part is a complete sum at the reduced denominator of each frequency.

Let $b\ge 3$ and $\alpha_i=\{u2^i/m\}$ with $m>1$ odd, $m\mid b-1$ and $(u,m)=1$. Extend the list periodically with period $\ell=\operatorname{ord}_m(2)$ and put $P=b/\ell$. Write
$$
 F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\quad
 f_0=\operatorname{avg}_i F_i,\quad f_{\rm u}(z)=1/2-z .
$$
A subscript $-$ on a decreasing function denotes the left limit. For $0<h\le1/16$ write $K_h(x)=(1-|x|/h)_+/h$ and $f_h=K_h*f_0$ on the real line.

## 1. A path inequality

Let $I$ be any interval of length $T$ and $z$ any real $H$-Lipschitz function on $I$. With $i=\lfloor bt\rfloor+l$ for any integer $l$, use the two estimates
$$
 \begin{aligned}
 \int_I F_i(z(t)-s)\,dt&\ge\int_I f_-(z(t))\,dt-rT-U,\\
 \int_I F_{i,-}(z(t)+s)\,dt&\le\int_I f(z(t))\,dt+rT+U.
 \end{aligned}                                                     \tag{1}
$$
**Theorem.** For the continuous, nonincreasing field $f=f_h$, the following values suffice.
$$
 \begin{aligned}
 s&=h,\qquad r=\frac{H(1/h-1)}{2\sqrt{3b}},\\
 U&=\frac{r}{4P}+
     \frac{2(2+\log b)(1+\log(1/h))}{\pi^2\sqrt b}.
 \end{aligned}                                                     \tag{2}
$$
In particular $s+2r+U=O(\sqrt H\, b^{-1/4}+(1+\log b)^2/\sqrt b)$ with $h=\sqrt{H/\sqrt{3b}}$ whenever $H\ge1$ and this radius fits. The same estimates hold with $f=f_0$ on replacing $s$ by $2h$.

For discrete samples with $|z_{i+1}-z_i|\le H/b$ use $s+H/b$ in place of $s$, sums over $n$ inputs and error $rn+bU$. Indeed interpolate the samples at cell centers, extending constantly to the outside endpoints. Raise this interpolant by $H/(2b)$ for the upper bound. It lies between the sample and that sample plus $H/b$ on each cell. Monotonicity gives the assertion. Lower the interpolant for the lower bound.

Two useful estimates for the fields are
$$
 \|f_h-f_{\rm u}\|_\infty\le
       \frac{P(1+\log(1/h))}{\pi\sqrt b},\qquad
 \|f_0-f_{\rm u}\|_\infty\le
       \frac{P(2+\log(\pi\sqrt b))}{\pi\sqrt b}\quad(b\ge 32).        \tag{3}
$$
All estimates include both values at jumps. For the alternative $f=f_{\rm u}$ one may keep $U$ of (2), set $r$ to zero and take $s=h+r_{\rm old}+\|f_h-f_{\rm u}\|_\infty$ by the constant slope of that field.

## 2. Removing the mean in time

Write $\mathrm e(x)=\exp(2\pi\mathrm i x)$. For $k\ge1$ put
$$
 E_k(t)=\mathrm e(k\alpha_{\lfloor bt\rfloor+l})
                         -\operatorname{avg}_j\mathrm e(k\alpha_j).
$$
Reduce the denominator of $ku/m$ to $m_k=m/(k,m)$. When $m_k=1$ the function is zero. Otherwise put $n=\operatorname{ord}_{m_k}(2)$ and $p=b/n\ge P$. The time period is $1/p$. For nonzero integer $v$ the normalized Fourier coefficient at frequency $vp$ satisfies
$$
 |\widehat E_k(v)|\le \frac{\sqrt{m_k}}{n}
                           \min(1,n/(\pi|v|)).
$$
In fact integration on each clock cell gives the last factor. The remaining normalized discrete sum uses coprime numerator at modulus $m_k$, so [MovingArgument, (3)](MovingArgument.md) gives the first factor. Equivalently, average the complete sum over cyclic translations, apply Cauchy–Schwarz and enlarge the sum of squares from the $n$ distinct powers to all residues of $m_k$. Orthogonality leaves $m_k n$ in the sum of squares before normalization.

Let $W_k$ be the periodic primitive of $E_k$ with mean zero. Its Fourier series converges absolutely. With normalized norms on a period, Parseval gives
$$
 \|W_k\|_2^2\le\frac{m_k}{4\pi^2 b^2}\sum_{v\ne0}v^{-2}
                   =\frac{m_k}{12 b^2}\le\frac1{12 b},\qquad
 \|W_k\|_\infty\le\frac{2+\log b}{\pi\sqrt b}.                       \tag{4}
$$
For the second inequality sum $1/v$ through $n$ and $n/(\pi v^2)$ thereafter for positive $v$, including the negative frequencies by symmetry. The reduced period in the primitive cancels the factor $1/n$ of the complete sum. This cancellation is the reason no divisor count occurs in (4).

Take whole periods from the start of $I$, leaving a fraction $x\in[0,1)$ of a period. By Cauchy–Schwarz on that last part,
$$
 \int_I |W_k|\le\|W_k\|_2(T+(\sqrt{x}-x)/p)
                 \le\frac{T+1/(4P)}{\sqrt{12b}} .
$$
Integrating by parts for the absolutely continuous function $\mathrm e(kz(t))$ therefore gives
$$
 \left|\int_I E_k(t)\mathrm e(kz(t))\,dt\right|
 \le\frac{2(2+\log b)}{\pi\sqrt b}
         +\frac{2\pi kH}{\sqrt{12b}}(T+1/(4P)).                     \tag{5}
$$

## 3. Recovering the order at jumps

For $w_k=(\sin(\pi kh)/(\pi kh))^2$ we have
$$
 \sum_{k\ge1}w_k=\tfrac12(1/h-1),\qquad
 \sum_{k\ge1}\frac{\min(1,(\pi kh)^{-2})}{k}\le 1+\log(1/h).
$$
The first identity evaluates the periodization of $K_h$ at zero. For the second, put $M=1/(\pi h)>5$. The harmonic sum through $\lfloor M\rfloor$ is at most $1+\log M$ and the tail at most $M^2/(2\lfloor M\rfloor^2)<\log\pi$.

The affine term cancels in $(K_h*F_i)(z)-f_h(z)$. The paired Fourier coefficients of the remaining sawtooth give a multiplier $w_k/(\pi k)$ on the absolute value in (5). Summation proves
$$
       \left|\int_I ((K_h*F_i)(z)-f_h(z))\,dt\right|\le rT+U.
$$
Monotonicity gives $F_{i,-}(z+h)\le(K_h*F_i)(z)\le F_i(z-h)$ because the kernel has no endpoint atoms. This proves (1). The same order for $f_0$ gives the assertion with shift $2h$ by moving the argument a further $h$ in each direction.

For (3) use [CosetEnergy, (2)](CosetEnergy.md) for the trivial character. The sum of the absolute values of the first $N$ spatial means is at most $NP/\sqrt b$. Partial summation with the decreasing majorant $\min(1,(\pi kh)^{-2})/k$ gives the first inequality. Apply it at $h=1/(\pi\sqrt b)$ and use monotonicity to pay at most $h$ for removing the convolution. This proves the second inequality. $\square$
