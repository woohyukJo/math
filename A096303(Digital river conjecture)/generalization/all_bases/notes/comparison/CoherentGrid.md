# Enclosing the coherent Fourier multipliers

This is the finite calculation for [CoherentSpectrum](CoherentSpectrum.md). The two source files are [coherent_spectrum.c](coherent_spectrum.c) and [verify_coherent_spectrum.py](verify_coherent_spectrum.py). Run `python -B verify_coherent_spectrum.py --grid --jobs 12` here. A smaller positive worker count gives the same bounds. The default invocation checks the analytic tails. The `--masks` option also runs the two exclusion tests in C.

## 1. Functions and sums

Keep the frequency and slope notation $k,v,g,B_g,A_k,u$ of CoherentSpectrum. Sum over $k\ge1$ and $v\ne0$ with weight $A_kB_g/\sqrt g$. Let $s$ denote an absolute slope, or the absolute midpoint slope in the unit jump estimate. Use the following kernels at $x=(ks-vB_g)/\sqrt k$:
$$
 \left|1-xL(x)+\frac{\mathrm i w}{2\pi}L'(x)\right|,\quad
 \frac{|L'(x)|}{2\pi},\quad
 \frac{|L(x+\sqrt k/2)-L(x-\sqrt k/2)|}{2\pi\sqrt k},\quad
                  W_v\frac{|L(x)|}{\pi\sqrt k}.                    \tag{1}
$$
Use five values $w=0,1,2,13/4,19/4$ in the first kernel, making eight sums. The parameter $w$ is held fixed even as $s$ changes. The first kernel at each fixed detuning $x$ is convex in $w$.

Through $k\le N=832$ we use three choices. Write $L(x)=W(x/c)/c$.
For $c=1.55,1.83$ use the real function
$$
 W(y)=\operatorname{sgn}(y)\min(3|y|,1,1/|y|),\qquad W(0)=0.
$$
For $c=2.08$ use a complex odd $W$, with $W(y)=1/y$ at $|y|\ge2$. Interpolate linearly on $[0,2]$ at $i/12$, $i=0,\dots,24$. The real and imaginary parts at these points, in thousandths, are
$$
 \begin{array}{r|rrrrrrrrrrrrr}
 i&0&1&2&3&4&5&6&7&8&9&10&11&12\\\hline
 \Re&0&264&565&866&1118&1274&1331&1333&1319&1280&1220&1154&1051\\
 \Im&0&102&155&148&88&20&-13&-14&-21&-45&-76&-108&-150\\\hline
 i&13&14&15&16&17&18&19&20&21&22&23&24\\\hline
 \Re&920&800&744&699&664&640&623&607&574&535&508&500\\
 \Im&-164&-130&-103&-76&-52&-32&-22&-23&-30&-27&-10&0
 \end{array}
$$
This choice was obtained by numerical optimization. Its verification uses only the displayed rationals, with no optimality assumption. The complex choice is used only for strictly directed slopes with no waits. The symmetry for negative slopes is as in CoherentSpectrum.

## 2. The spatial tail

For $k>N$ always use the real function with $c=2$. Put
$$
      W_0=\sum_{k>N} A_k,\qquad W_1=\sum_{k>N} \sqrt k A_k,\qquad
             V=P_{\max}\sum_{k>N}\sqrt{(k,m)}A_k ,
$$
where $m$ is the reduced odd denominator. We have $W_0<.00092$, $W_1<.03724$. The following upper bounds are used for $V$.
$$
 \begin{array}{c|rrrrrrrrrr}
 P_{\max}&3&4&6&8&12&16&24&32&40&48\\\hline
 10^4 V&65&98&163&244&400&600&980&1430&2000&2400
 \end{array}
$$
Take the next upper endpoint as needed. For the first two moments sum through $N_0=4096$ using the squared sine bound of [FrequencyGrid](FrequencyGrid.md) through degree 160. The two remainders are at most $K^2/(2\pi N_0^2)$ and $2K^2/(3\pi N_0^{3/2})$, with $K=88$.

For the third expand $\sqrt{(k,m)}$ by divisors using
$$
       c(d)=\sqrt d\prod_{p\mid d}(1-1/\sqrt p),\qquad c(1)=1 .
$$
At each $d\le N_0$ use
$$
 c(d)\left(\sum_{\substack{N<k\le N_0\\d\mid k}} A_k+
       \frac{K^2}{2\pi d^3(\lfloor N_0/d\rfloor+1/2)^2}\right).
$$
The last term uses the centered integral of $x^{-3}$. Above $N_0$ the entire sum of contributions is bounded by
$$
             \frac{5K^2}{4\pi N_0^2}
                       \prod_{p\mid m}(1+1/\sqrt p).
$$
Indeed $\sum_{j\ge1}j^{-3}<5/4$, and $\sum_{d\mid m}c(d)/d$ is bounded by the product. The product can use the smaller representatives in Section 3. For the finite part maximize at each representative over every original divisor in its list there.

For an integrable, nonnegative even function decreasing on the positive axis, a sum on a lattice of spacing $s$ costs at most the integral divided by $s$ plus the maximum. This follows by counting lattice points on each superlevel interval. Apply this to the two majorants at $y=x/2$,
$$
    1-\min(3y^2,|y|,1),\qquad
       \min(1,1/y^2)+2\mathbf1_{|y|\le1/3}.
$$
Their integrals in $y$ are $28/27$ and $16/3$. The second bounds $|W'|$. Since $B_g\le gP$ and the spacing in $x$ is $B_g/\sqrt k$, the tail charges for the four kernels of (1) are bounded by
$$
       .078+V+wD_t,\quad D_t,\quad D_t,\quad .036,
                \qquad D_t=\frac{.398+3V}{8\pi}.
$$
Here $2(28/27)W_1<.078$, $2(16/3)W_1<.398$, and the unit jump uses the derivative integrated over one unit of slope. The endpoint estimate uses $(25W_0+2.375 W_1)/\pi$ by the nearest-frequency calculation of [JumpSpectrum, Section 2](JumpSpectrum.md).

## 3. Divisors and exclusion masks

The calculation uses the prime sets and exponent vectors of JumpSpectrum, Section 5, allowing $m\le2^{26}$ even here. At most six distinct primes can occur since $2^{r-1}\le P<48$ for $r$ primes. Retain membership of $3,5,7,11,13$. Replace the larger primes of $m$ in order by the first $r'$ primes above 13, where $r'$ of them occur. Use the representative of a divisor only to organize the maximum. For every actual odd integer $g$ up to the cutoff form the list of possible representatives by keeping its small prime powers and assigning its larger prime powers to increasing positions among the first six primes above 13. Each replacement must be no larger than its original prime. This includes every permitted assignment. Maximize over actual $g$ separately at every representative, then sum over representatives and maximize over the 122 possible prime sets. In particular the argument does not assume that a complex kernel is monotone in $g$.

Write $k=gj$ with $g=(k,m)$. If a small prime divides $m$ but not $g$, $j$ cannot be a multiple of that prime. Use the same exclusions as in JumpSpectrum, retaining at most the first $5,4,3,2,1,0$ positions for actual $g$ through $1,3,7,17,45,832$ in the successive ranges. On the representative side the cutoffs are those of JumpSpectrum. Intersecting these two lists only discards restrictions. With the divisibility mask of $j$ and a prescribed exclusion mask, include a term precisely when the two masks are disjoint. Sum over subsets of the complement for both the central table and the tails. Each C invocation checks all 1365 pairs of masks across the six sizes on each of these two sums.

For fixed $g$, let $r=B_g/g$. By the period projection and local unit orders in JumpSpectrum,
$$
       \max(P_{\min}/g,\,2^{\max(0,r_m-1-\omega(g))})
                      \le r\le P_{\max},
$$
where $r_m$ counts the distinct primes of $m$. These estimates concern the actual divisor. A larger representative interval is always permitted.

## 4. A table of translates on the angular mesh

Let $D=1024$ in the calculation and
$$
      \kappa=1+1/256+1/D,\qquad d\le Dr\le d',\quad
                       d'=\lceil257d/256\rceil .
$$
Begin at $d=D$ and use successive upper endpoints as lower endpoints, covering $1\le r\le48$ in 963 intervals. Store the maxima in bins $\min(47,\lfloor d'/D\rfloor)$, using all bins from the floor of the lower bound for $r$ through the floor of $\kappa$ times its upper bound, capped at 47. This includes the last interval even if its upper endpoint exceeds 48.

Multiply $r,s$ by $d/(Dr)$, with restoration factor in $[1,\kappa]$. If $n$ is the mesh index for the contracted absolute slope, its product with $D$ lies in $[n,n+1]$. At a fixed frequency $v$ set
$$
                     l_v=\lfloor vd/j\rfloor,\qquad i=|n-l_v|.
$$
Since $x=\sqrt k(s-vr/j)$, the original absolute detuning belongs to
$$
 \left[\frac{\sqrt k\,(i-1)_+}{D},
              \frac{\sqrt k\,(i+1)\kappa}{D}\right].                \tag{2}
$$
Here we have used evenness of all kernels of (1) in the detuning. Divide the contracted slopes into bands $[h/16,(h+1)/16]$, $0\le h<76$. For one frequency the upper bounds indexed by $i$ can be used for every translate $l_v$.

Let $x_*$ be the beginning of the positive reciprocal part of $L$, either $c$ or $2c$. Take
$$
  L_k=D/2+\left\lceil \frac{D x_*}{\lfloor H\sqrt k\rfloor/H}\right\rceil+1,
                               \qquad H=600000 .
$$
Precompute bounds on (2) for $0\le i\le L_k$ with $W_v$ replaced by one. For each nonzero $v$ with $-L_k\le l_v<76D/16+L_k$ add this list, reflected about its first term, to the mesh indices within $L_k$ of $l_v$. The output is clipped at the ends of the mesh. This is the function called `wave` in the code. It gives the exact sum of the tabulated upper bounds for each mesh interval, with each frequency used once. Take the maximum on each band after summing over the allowed $j$.

For $i>L_k$ the arguments $|x|$, $|x\pm\sqrt k/2|$ are all beyond $x_*$. The remaining tails can therefore be bounded simultaneously over the band. Write $n_0=hD/16,\ n_1=(h+1)D/16$, $p=Dj$. On the right, include every frequency beginning at $\lceil(n_0+L_k+1)j/d\rceil$ and moving up. On the left, begin at $\lceil(n_1-1-L_k)j/d\rceil-1$ and move down. These lists include every omitted frequency on its respective side. For the omitted terms $|x|$ is at least $\sqrt k\,a/p$ with
$$
          a=\max(L_k j,vd-n_1j)\quad\text{or}\quad
          a=\max(L_k j,n_0j-vd)
$$
on the right and left respectively. Use these bounds even for terms included twice when passing from one mesh interval to an entire band. Beyond the constant part, $a$ increases in steps of $d$. The derivative, jump and endpoint kernels are bounded respectively by
$$
 \frac1{2\pi}\frac{p^2}{ka^2},\qquad
 \frac1{2\pi}\frac{4p^2}{k(4a^2-p^2)},\qquad
             \frac{1}{\pi}\frac{p}{ka} .
$$
The first kernel in (1) costs $w$ times the derivative kernel. For the endpoint, after the constant part one can multiply by $\min(1,(U/a)^2)$, $U=\lceil3500D/g\rceil+n_1j$. Indeed $|v|d\ge a-n_1j$, and $B_g\ge gd/D$.

Take the constant part and the next two terms without this last weight, skipping frequency zero. If $a$ is now the next distance, use centered integrals from $a-d/2$ for the two convex kernels. Before the factor $1/(2\pi)$ their charges, with $y=2a-d$, are at most
$$
             \frac{2p^2}{kdy},\qquad
             \frac{p}{kd}\log\frac{y+p}{y-p}.
$$
Use the decreasing integral from $a-d$ for the endpoint, at most $p(\log^+(U/(a-d))+1/2)/(kd)$ before the factor $1/\pi$. Additional terms for a skipped zero in the integral bounds only enlarge them.

## 5. Integer enclosures

The following gives rounding details for independent reproduction.

* The weights $A_k$ use the upper sine squares of Section 2 and $3.14159<\pi$. Round them up in units $2^{-32}$. The mesh arrays use units $2^{-24}$ after multiplying by these weights. The outside factor $B_g/\sqrt g$ is at most $(d'/D)\sqrt g$. Use the upper root in units $2^{-20}$, round up in the two multiplications, and then round up in millionths.
* Use $H=600000$ for the detuning coordinate and $F=2000000$ for values. The knots of $L$ are exact on the $H$ grid. Round both ends of (2) outwards using consecutive integers around $H\sqrt k$. On a linear piece of $L$ each component of the value and derivative is computed by one exact integer quotient truncated towards zero in $F$ units. Their norm errors are less than two units. For $1/(2\pi)$ use $15915494$ and $15915495$ in units $10^{-8}$.
* The first complex expression of (1) on a linear piece has quadratic coefficient $-L'$. On any subinterval of length $l$, its modulus is at most the larger endpoint modulus plus $|L'|l^2/4$ by linear interpolation. The code adds 64 units before this last allowance. In fact $|x|\le24$, $|w|\le4.75$, $|L'|\le4$. The truncation in $L$ costs at most 24 units per component after multiplication, that in $L'$ less than one, the reciprocal of $2\pi$ less than one, and the two final quotients at most two. This gives norm error below 64. For the second and last kernels use the derivative norm and the larger endpoint norm of $L$ on each linear piece. On the reciprocal part the maxima are immediate at the nearer endpoint.
* In the jump kernel take the lower rounded midpoint of (2) after outward rounding and the lower rounded half root. Their sum and difference differ from the required arguments by at most half the interval length plus $2/H$. Add the corresponding Lipschitz bounds on each shifted interval to the norm of the sampled difference, with four $F$ units for the two truncated values. The lower root is used in every denominator. All claims about square roots use the checked integer inequalities for consecutive squares. A floating value is used only to propose a candidate.
* For the logarithm ratios use the integer lower bound and correction 1450 in units $2^{-17}$ of [JumpSpectrum, Section 5](JumpSpectrum.md). The arguments are checked positive by the tail formulas and are below $2^{28}$. Division in upper estimates is rounded up.

Here are bounds on the ranges of the intermediate operations. In a central table the widths are checked to be at most $H/2$. The quadratic correction numerator is at most $(4F+2)(H/2)^2$. Norm arguments in the central calculation have components below $10^8$ in absolute value. Products for the linear values are at most $2H\cdot 1400 F$ and the slope products at most $1400 HF$. The input weight is below $2^{31}$, each kernel entry checked below $10F$ and the product below $2^{56}$. Before the vector addition the maximum contribution at each $j$ is multiplied by $\lceil(2L_k+1)j/D\rceil$, an upper bound on the number of central frequencies at a mesh point. The sum is checked below $2^{32}$ in every component. The exclusion sums combine disjoint sets only.

For the tails $p\le1024\cdot832$, so $4Fp^2<2^{63}$. The distance after leaving the constant part and taking two terms is below $L_kj+6d+2jD/16<2^{24}$. All inverse-square denominators fit in 64 bits. At most $2+2j/16$ terms per side need the constant part. Each of the three rational kernels before its $\pi$ factor is bounded there by one, using $|x|\ge x_*+\sqrt k/2$ and $x_*\ge1.55$. The two explicit terms and three integrals have ample room in 64 bits, with logarithm products at most $Fp\cdot 2^{23}$. The combined tail entries before the factors are checked below $2^{34}$, so even the largest subsequent weighted product, with the factor $1/\pi$, is below $2^{64}$. The sums are checked below $2^{38}$ before multiplying by $d'<2^{16}$ and below $2^{37}$ after division by $D$. The root factor is below $2^{25}$ before division by $2^{20}$. The last multiplication by a million is then below $2^{62}$.

## 6. Combining the interval bounds

For a prescribed absolute slope interval $[l,h]$, use every band from $\lfloor16l/\kappa\rfloor$ through $\lfloor16h\rfloor$. For the midpoint of a full unit jump use the interval beginning at $l+1/2$ for a directed range, or zero for a mixed one, and ending at $h-1/2$. For the first kernel in (1) enclose $w$ on the whole expanded band $[i/16,(i+1)\kappa/16]$. Interpolate between the two adjacent anchor values at both ends. Subtract $k_0w+\Phi(w)$ of CoherentSpectrum, (5), rounding the subtracted value down in millionths. Taking the larger endpoint suffices since for every fixed choice of detunings the first sum is convex in $w$ and $\Phi$ is concave. The detunings may be frozen at the actual slope when applying this argument. Take the maximum over bands and zero for $r_0$.

The check uses $\tau=\beta=0$ with $k_0=0,1/2,\dots,7$. On mixed ranges it also uses $\tau=6,8,10$, $\beta=20,40,80$ and $k_0=0,1,2$. It takes the best upper estimate and rounds the final operations upwards in millionths, including the coefficients of the two nonnegative quantities in (6) of CoherentSpectrum. Increasing the coefficient of $\int|u|$ before splitting the middle branch is valid even if the resulting coefficient of $\Delta Y$ is negative. The arrays have 76 angular bands and three choices of multiplier. The calculation covers all 416 odd divisors up to 832, in 427 independent pieces per multiplier. This yields (2) of CoherentSpectrum. $\square$
