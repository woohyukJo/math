# Weighted energy of a multiplicative coset

**Status.** A hand estimate uniform in the factorization of the phase denominator. The [arithmetic checks](verify_coset_energy.py) include the local prime-power bounds and an application at $b\ge2^{24}$. No assertion about meeting at all those bases is needed.

Write $\mathrm e(x)=\exp(2\pi\mathrm i x)$. Let $H$ be a subgroup of the units modulo $m>1$, with $|H|=\ell$, $t=\varphi(m)/\ell$. For a unit $a$ and a character $\psi$ of $H$ let
$$
        B_\psi(k)=\frac1\ell\sum_{x\in H}\psi(x)\mathrm e(kax/m).
$$
In the digital river application $H=\langle2\rangle$, $m$ is the reduced denominator of a nonzero stable cycle, $m\mid b-1$ and $P=b/\ell$. All its time Fourier coefficients use such characters. The following bound is for a **fixed** character throughout the spatial sum.

**Theorem.** There are nonnegative weights $w_d$ on $d\mid m$, with $\sum w_d\le1$, such that
$$
     |B_\psi(k)|^2\le \frac m{\ell^2}
                     \sum_{d\mid m} w_d\,d\,\mathbf1_{d\mid k}.
                                                                    \tag{1}
$$
In particular for every $N\ge1$,
$$
 \boxed{\quad \sum_{k=1}^N|B_\psi(k)|^2\le \frac{Nm}{\ell^2},
          \qquad \sum_{k=1}^N|B_\psi(k)|\le\frac{N\sqrt m}{\ell} .\quad}       \tag{2}
$$
For the trivial character on $H$, subtract the transform of uniform measure on all the units from $B_1$. Then (1)–(2) hold with $\sqrt m/\ell$ replaced by $(1-1/t)\sqrt m/\ell$, with its square for the energy. The coefficients $w_d$ may change. The saving compared with a pointwise Gauss bound comes from counting where a large coefficient can occur.

## 1. The local calculation

Extend $\psi$ to the whole unit group in all $t$ possible ways. For completeness, upon adjoining a generator $u$ of order $j$ modulo the current subgroup choose one of the $j$ roots of the given value at $u^j$. This constructs all extensions, and their sum vanishes off $H$ by orthogonality on the quotient. Thus $B_\psi(k)$ is the sum of $t$ complete character sums divided by $\varphi(m)$. When $\psi=1$, deleting the principal extension subtracts precisely the uniform transform specified above.

For one character $\chi$ on the entire unit group, write
$$
                  T_\chi(k)=\sum_{x\bmod m}^{*}\chi(x)\mathrm e(kax/m)
$$
where the star denotes units. Split over prime powers by the Chinese remainder theorem. The additive frequencies at each factor differ from $k$ by unit multipliers. Write $q=p^a$ for a local modulus in this paragraph and $p^c$ for the least divisor through which the local character factors.

* If $c\ge1$, the sum is zero unless $p^{a-c}\mid k$, by summing on each fiber of reduction modulo $p^c$. After removal of this factor the new frequency must be a unit. Indeed for a multiple of $p$ the additive character is constant on fibers over $p^{c-1}$, where the primitive multiplicative character sums to zero. At unit frequencies the moduli of all primitive sums agree by substitution. Their squared modulus is $p^c$ by additive Parseval, since the sum of the squares over all frequencies is $p^c\varphi(p^c)$. Hence the local squared modulus divided by $q$ is at most $d\mathbf1_{d\mid k}$ with $d=p^{a-c}$.
* If $c=0$, subtracting the multiples of $p$ gives the local sum $q\mathbf1_{q\mid k}-(q/p)\mathbf1_{q/p\mid k}$. Its square divided by $q$ equals
$$
    \frac1p\frac qp\mathbf1_{q/p\mid k}
                   +\frac{p-2}{p}q\mathbf1_{q\mid k}.
$$
The two weights sum to less than one.

Multiplying these majorants gives (1) for $T_\chi/\sqrt m$ with prefactor one. For $B_\psi$ use the bound on the squared modulus of the mean by the mean squared modulus and average the weights. The factor is the number of extensions used times $\sqrt m/\varphi(m)$. This proves (1), including the zero remainder when $t=1$. Now $d\lfloor N/d\rfloor\le N$ and Cauchy–Schwarz give (2).

## 2. Four consequences for a cycle

Write $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$, $\alpha_i=\{2^ia/m\}$. Let $f$ be its centered convolution with the sum of two independent uniforms on $[-1/(2\pi K),1/(2\pi K)]$, $K\ge1$, as in [CenteredAverage](CenteredAverage.md). Define
$$
   \Gamma=\sqrt m/\ell\le P/\sqrt b,\quad
   \Gamma_0=(1-1/t)\Gamma\le(P-1)/\sqrt b,\quad
   \delta_0=2^{\omega(m)}/\varphi(m)\le 2P/b .
$$
Here $\omega(m)$ is the number of prime factors without multiplicity. The last bound uses $2^{\omega(m)-1}\mid t$ for an odd denominator, by the least common multiple of the local unit group orders. Let $e(z)=f(z)-(1/2-z)$. We have
$$
 \begin{split}
     \sup_I\left|\int_I e\right|&\le\Gamma/6,\qquad
           \int_0^1e^2\le\Gamma^2/12,\\
              \|1+f'\|_\infty&\le\pi K(\Gamma_0+\delta_0),\qquad
              \|1+f'\|_2\le\Gamma\sqrt{2\pi K/3},                  \tag{3}\\
 \max(\|e\|_\infty,\|f_0-(1/2-z)\|_\infty)
             &\le \delta_0+\frac1{\pi h}
                +\frac{\Gamma_0}{\pi}
                        \left(\log h+.81+\frac1{30h^2}\right)
                                   \qquad(h\ge1).
 \end{split}
$$
The norms are on one period and $I$ is any interval. In particular there is no product over the primes in these upper bounds after substituting $P,b$.

The first line applies (2) by partial summation with $k^{-2}$ to the two Fourier estimates in [RotationAreas, Section 1](RotationAreas.md). For the others, put $w(s)=(\sin s/s)^2$ with $w(0)=1$. For every $d>0$,
$$
 \sum_{j\ne0}w(dj/K)\le\pi K/d,\qquad
          \sum_{j\ne0}w(dj/K)^2\le 2\pi K/(3d).
$$
Indeed for $d/K\le\pi$ the first sum with zero included is the value at zero of a periodized triangular density of radius $d/(\pi K)$. For $d/K\le\pi/2$ the second is the corresponding value for its self-convolution, given by the integral of the squared density. For larger ratios use $2\zeta(2)(K/d)^2$ and $2\zeta(4)(K/d)^4$ respectively. Apply (1) with these nonnegative weights. For the supremum norm of the derivative use weighted Cauchy–Schwarz with the first weights after deleting the principal character. For the deleted term use the absolute majorant $\sum_{d\mid(m,k)}d\,|\mu(m/d)|$ for the Ramanujan sum, directly from the two local indicators in Section 1, with $\mu$ the Möbius function. This adds at most $\pi K\delta_0$. For the second moment retain all characters and use Parseval. This proves the second line.

For the last line smooth at $h$ with a translation by $\pm1/(\pi h)$ as in CenteredAverage. The mean error on all units is at most $\delta_0$ by inclusion-exclusion on intervals and integration of the translated fractional part. The remainder is bounded by applying (1) and Cauchy–Schwarz with weights $w(k/h)/k$, $k\ge1$. We give the weight estimate explicitly:
$$
       \sum_{j\ge1}\frac{w(jx)}j\le
                \log h+.81+1/(30h^2)\quad (x=d/h,\ d\ge1).
$$
For $x\le\pi/2$ this sum equals
$$
               -2\int_0^1(1-t)\log(2\sin(xt))\,dt .
$$
Use the logarithm series with a factor tending up to one before integration. The integrable logarithmic singularity at zero permits the limit. This expression decreases up to $\pi/2$. At $x=1/h$, use $\sin u\ge u(1-u^2/6)$ and $-\log(1-u^2/6)\le u^2/5$ for $0\le u\le1$. The constant is $3/2-\log 2<.81$. For $x\ge\pi/2$ use $\zeta(3)/x^2<.8$. Thus each term $d\mathbf1_{d\mid k}$ of (1) costs at most the displayed bound. The two translated smoothings bound $f_0$ on both sides, including at its jumps. Centering preserves the result for $f$.

## 3. The cost of an angular separation

Let $d$ and $\epsilon$ bound $\|e\|_\infty,\|e'\|_2$ respectively. For $\theta>0$ put $a_\theta(x)=(f(x)-f(x+\theta))/\theta$ or use its translate by $-\theta$. This is the angular surplus in one direction of [JumpSpectrum, Section 4](JumpSpectrum.md) divided by the separation. It is nonnegative, of mean one, and
$$
        \|a_\theta-1\|_2\le\epsilon,\qquad
              \left|\int_I(a_\theta-1)\right|\le2d.
$$
Indeed $a_\theta-1$ is the average of $-e'$ on a segment.

Suppose the unwrapped argument $\xi$ has a fixed direction and speed $p=|\xi'|$ bounded away from zero. Over any interval of duration $T$ assume
$$
        \int p\le vT+e_0,\qquad \int 1/p\le HT+w
$$
with positive $v,H$. For each $\kappa>0$,
$$
        \int a_\theta(\xi(t))\,dt\ge (1-\delta)T-E,                \tag{4}
$$
where
$$
 \delta=\frac\epsilon2\left(\kappa v+\frac{H-1/v}{\kappa}\right),
 \qquad E=\frac{2d}v+\frac\epsilon2\left(
       \kappa(1+e_0)+\frac{w+e_0/v^2}{\kappa}\right).
$$
In the integral of $1-a_\theta$ in the $\xi$ variable, split $1/p=1/v+(1/p-1/v)$. The first term costs $2d/v$. For the rest use Cauchy–Schwarz. The squared integral of $1-a_\theta$ over the traversed segment is at most $\epsilon^2(\int p+1)$ by periodicity. The integral of $(1/p-1/v)^2$ in that variable is $\int(1/p-2/v+p/v^2)\,dt$. The arithmetic and geometric mean inequality with parameter $\kappa$ proves (4).

In particular if the error before taking this surplus is $R T+J$, choose $\theta=R/(1-\delta)$ when $\delta<1$. The angular shift and the fixed error then cost at most $qR+J$, with
$$
                             q=(1+E)/(1-\delta).
$$
The benefit here is that a rough bound on the reciprocal near a slow endpoint is multiplied by the root mean square deviation of the density.

## 4. An explicit range

For $b\ge2^{24}$, $K=88$, the following bounds hold if $P$ is at most the first entry. All four numerical columns have been multiplied by $10^6$ and rounded upwards. The last column is for a rotation at every $A\in[.93,1.54]$.
$$
\begin{array}{r|r|r|r|r}
 P&d&\|1+f'\|_\infty&\epsilon&q\\\hline
 4&2106&202618&13259&1023471\\
 8&4452&472730&26518&1048042\\
 16&8651&1012955&53036&1099145\\
 24&12501&1553180&79553&1153472\\
 32&16130&2093405&106071&1211539\\
 40&19597&2633630&132588&1273852\\
 48&22935&3173855&159106&1340966
\end{array}
$$
In (3) use $h=\lfloor4096/(P_{\max}-1)\rfloor$ and the bounds on the parameters there. Use the unrounded bounds for $d,\epsilon$ in the last column, with $d$ rounded up at precision $2^{-40}$ in the checks.

For a cost interval $[a,b']$ of length $.01$ put $M=b'+.5+d$, $m_1=a-.5-d$. For a reference solution $Y$ with clock $t'$ differing from $t$ by a constant, $\xi=A+t'-Y$. We have $p=\xi'\ge m_1+\{t'\}>0$ even allowing integer waits. Use
$$
  v=1+\frac{b'+d}{1+1/(2M)},\qquad e_0=.16,\qquad
  H=\log(1+1/m_1),\qquad w=-\log(m_1H)-1+m_1H .
$$
The speed bound follows from [SeamVariation, Section 2](SeamVariation.md) by integrating $-Y'$ with the spatial fractional part retained. The reciprocal bound integrates $1/(m_1+\{t'\})$, whose centered primitive attains its maximum at $1/H-m_1$ on $[0,1]$. The check takes the smallest bound using $\kappa=n/20$ for $3\le n\le40$. This proves the table. $\square$
