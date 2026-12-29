# A block estimate for the longest doubling periods

**Status.** Hand estimate with [rational checks](verify_block_spectrum.py). All initial rotations are allowed. The two block estimates below keep one common index in each squared norm. Summing the absolute values of the entries first would lose the saving.

Let $b$ be an integer, $D=b-1$ and $\alpha_i=\{2^i u/m\}$ a nonzero stable cycle, in lowest terms with $m>1$ odd dividing $D$. Write $\ell$ for its length and $P=b/\ell$. Use the order-two rules of [ClockMatching, (1)](ClockMatching.md) and the centered field of [CenteredAverage](CenteredAverage.md) with $K=104$. That is, with $a=1/(\pi K)$,
$$
 f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor),
 \qquad f(x)=\mathbb E f_0(x+Z),
$$
where $Z$ is the sum of two independent uniforms on $[-a/2,a/2]$. Let $G=Rf$ be its first rotation.

**Theorem.** Suppose $b<2^{26}$, with the other parameters in either row.
$$
\begin{array}{c|c|c|c|c|c}
 b\text{ at least}& P & [p_0,p_1]\text{ used}&\delta&\beta&C\\\hline
 2^{24}&[1,2)&[1,1.501]&10^{-6}&1.001&36\\
 2^{25}&[2,3.01]&[2,3.01]&0.006&1.25&52.2
\end{array}                                                        \tag{1}
$$
We have $|f_0(x)-(1/2-x)|,|f(x)-(1/2-x)|\le\delta$. For every $|A|\le4.27$, the displacement inequalities (2) of ClockMatching hold with velocity $G$, allowance $1.01$ and cost tolerance
$$
                   \eta_2=\frac1{\pi K}+\frac{C}{\sqrt b}+\frac{260}b .       \tag{2}
$$
For comparison, the corresponding first two coefficients in [ClippedFrequencies](ClippedFrequencies.md) were $76$ and $77.5$ on a higher range of bases. [BlockEntrance](../rivers/BlockEntrance.md) applies the estimates to the actual rivers.

## 1. The constant frequency and a lower bound on the slope

Write $U=(\mathbb Z/m\mathbb Z)^\times$, $H=\langle2\rangle$, $t=[U:H]$ and let $r$ be the number of prime divisors of $m$. Then $2^{r-1}\mid t$ by the least common multiple of the orders on the prime powers. Also $t<P$, and $P<2$ forces $m=D$ and $t=1$, so $m$ is a prime power and $P\le(3/2)b/(b-1)<1.501$.

For the uniform measure on $U$ the error on any circular interval relative to arc length is at most $2^r/\varphi(m)$. Apply inclusion-exclusion to the multiples of the primes, with absolute error at most one per term. Integration over intervals gives the same bound for the mean of a translated fractional part relative to $1/2$. This gives $\delta$ in the first row. Use [CenteredAverage, (3)](CenteredAverage.md) with $h=170$ for the second. Centering preserves the bounds.

We will use the extra property
$$
              f(x)-f(x+\theta)\ge\theta/\beta\qquad(\theta>0).     \tag{3}
$$
The function $-f'$ is a translate and reflection of the convolution of the phase measure with the periodized triangular density of $Z$. On the units alone the error from one is at most $2\pi K\,2^r/\varphi(m)$ by the variation of the density. For the additional error let $w=\mathbf1_{uH}-\mathbf1_U/t$ on the additive residues modulo $m$. Put $\widehat w(k)=\sum_x w(x)\exp(2\pi\mathrm i kx/m)$. For $g=(k,m)$ let $n_g$ be the order of two modulo $m/g$, with $n_m=1$. We claim
$$
          |\widehat w(k)|\le (1-1/t)\sqrt{mg}.                       \tag{4}
$$
Indeed by orthogonality the energy of the transform is $m\ell(1-1/t)$. At indices with this $g$ there are $t'\le t$ orbits, each of length $n_g$, obtained by projecting the cosets of $H$. The values are constant on each orbit, and sum to zero across the $t'$ orbits since $w$ has sum zero on the units. Cauchy–Schwarz on the remaining $t'-1$ values bounds a single squared modulus by $1-1/t'$ times the sum of squares of the $t'$ values. This includes $t'=1$ by vanishing. Now $\ell\le g n_g$ by counting lifts, proving (4).

For every positive integer $d$,
$$
 \sum_{j\ne0}\left(\frac{\sin(dj/K)}{dj/K}\right)^2\le\frac{\pi K}{d}.
$$
For $d\le\pi K$, average the absolutely convergent Fourier series of the triangular density over the $d$ equally spaced points including zero. Only the origin contributes, with value $\pi K$, and omitting the constant subtracts one. For $d>\pi K$ use $\sum_{j\ne0}1/j^2=\pi^2/3$. Expanding $\sqrt{(k,m)}$ by divisors with the multiplicative coefficients $c(p^e)=p^{e/2}-p^{(e-1)/2}$, $c(1)=1$, gives the bound
$$
 \left|1+f'(x)\right|\le
    \frac{2\pi K\,2^r}{\varphi(m)}
      +\frac{\pi K P}{\sqrt b}(1-1/t)
                          \prod_{p\mid m}(1+1/\sqrt p).
$$
Here $\sum_{e\ge0}c(p^e)/p^e=1+1/\sqrt p$. In the first row use $t=1$, and in the second use $r\le2$ at $t=2$ and $r=1$ at $t=3$. The upper bounds are less than $1-1/\beta$, proving (3).

## 2. A block of time frequencies

In the step from integer sums to integrals use [CenteredAverage, Section 2](CenteredAverage.md) with $L_0=\lfloor\sqrt b/3\rfloor$ as in [SeamVariation](SeamVariation.md). Put $B_g=b/n_g$, and write $\mathrm e(x)=\exp(2\pi\mathrm i x)$. At spatial frequency $k>0$ use
$$
  a_k=\frac1{\pi k}\left(\frac{\sin(k/K)}{k/K}\right)^2,\qquad
  p_0\le P\le B_g\le gP\le gp_1 .
$$
The coefficient $a_k$ includes both spatial signs. The time expansion of $\mathrm e(k\alpha_i)$ uses the reduced period $n_g$. Its nonconstant coefficients have modulus at most $\sqrt{m/g}/n_g$, by [MovingArgument, (3)](MovingArgument.md) at the reduced denominator. In units of $1/\sqrt b$ the factor is at most $B_g/\sqrt g$. The time weights satisfy
$$
           W_v\le\min(1,M^2/(vB_g)^2),\qquad M=12300 ,
$$
for centered time indices $v$ of nonzero residue modulo $n_g$, since $b/(2L_0)\le M$.

Let $z$ be the unwrapped reference argument plus a constant. On an interval with $bT$ samples put $X_i=\mathrm e(k z(i/b))$ and
$$
             A_v=\frac1b\sum_i X_i\,\mathrm e(-vi/n_g).
$$
For any set $S$ of different time residues we have
$$
             \boxed{\quad B_g\sum_{v\in S} W_v|A_v|
                        \le\sqrt{|S|}\,(B_g T+1/4).\quad}          \tag{5}
$$
To prove this, group the samples by $i\bmod n_g$. Each group has $q$ or $q+1$ terms, where $B_gT=q+\tau$ with $0\le\tau<1$. The fraction with $q+1$ terms is $\tau$. Parseval on these groups gives
$$
           B_g^2\sum_v |A_v|^2\le q^2+(2q+1)\tau
                      \le (q+\tau+1/4)^2.
$$
The last difference is $q/2+(\tau-1/4)^2$. Apply Cauchy–Schwarz to the entire set $S$. The constant $1/4$ is sharp for this norm estimate, by taking $q=0,\tau=1/4$ and all time frequencies in the squared norm. No independence of phases is used.

Equivalently, the matrix with rows indexed by $v$ and columns by input times has entries $\mathrm e(-vi/n_g)$. Its Gram matrix on the time side is $n_g$ times the indicator of equal residues. The analogous shared index in (4) is the multiplicative coset. These two identities are the block structure used here.

## 3. Separating the frequency intervals

Use $k\le b/128$. As in SeamVariation the possible slopes of $z$ are in $[A+1/2-1-\delta,A+1/2+1+\delta]$, hence of magnitude at most six. Denote that interval multiplied by $k$ by $I$. Put
$$
 h=\tfrac92\sqrt k,\quad u=h+2k,\quad L=2(k(1+\delta)+h),
 \qquad s=1/h+1/u,\qquad d=1/h^2+1/u^2 .
$$
Use (5) for the entire block of time frequencies with $vB_g$ within distance $h$ of $I$. Their number is at most $1+L/B_g$, including a possible count for zero. With the coefficient factor of Section 2 the block costs at most
$$
 R_k T+J_k^0,\qquad
 R_k=\sqrt{p_1(L+p_1g)},\qquad J_k^0=\frac{\sqrt{1+L/p_0}}{4\sqrt g}.
                                                                    \tag{6}
$$
These are before multiplying by $a_k$. Notice that $R_k$ involves the **length** of the slope interval, independently of its center.

For the other frequencies use the multiplier in [VariationAverage, Section 3](VariationAverage.md) with weight one. For $d'=kz'-vB_g$ on the slope interval the size of the multiplier and that of its derivative in $d'$ are bounded by
$$
     \frac1{2\pi|d'|}+\frac1b,\qquad
                         \frac1{2\pi |d'|^2}+\frac{10}{b^2}.
$$
These follow from the cotangent formula there since $|d'|\le0.55b$. At any fixed slope, let the two distances to the outside edges of the enlarged interval be $x,y$. Both are at least $h$, and $x+y=L$. For the inverse squares on the side with distance $x$ use
$$
                B_g\sum_{j\ge0}(x+j B_g)^{-2}\le B_g/x^2+1/x .
$$
For the reciprocals keep the time weights. At distance $x+jB_g$ or beyond on that side, $|vB_g|\ge j B_g-6k$. The decreasing integral bound gives
$$
 B_g\sum_{j\ge0}\frac{W_{v_j}}{x+jB_g}
   \le \frac{B_g}x+\log\left(1+\frac{M+6k}x\right)+\tfrac12 .
$$
Indeed start the integral at zero with weight one and use $M^2/(t-6k)^2$ for $t>M+6k$. That tail is at most $1/2$. These bounds on either side are convex decreasing functions of the distance, so the sum is bounded by using $h,u$ in place of $x,y$. This uses $L\ge h+u$. The estimates apply pointwise to each endpoint and to every intermediate slope when the multiplier changes. Consequently the cost from the two ends together and the cost per unit of slope variation are bounded respectively by
$$
  J_k^1=\frac{p_1g s+1+\log(1+(M+6k)/h)+\log(1+(M+6k)/u)}
                       {\pi\sqrt g},
   \qquad D_k=\frac{k(s+p_1g d)}{2\pi\sqrt g}.                      \tag{7}
$$
Here and below the regular terms $1/b,10/b^2$ are accounted for separately.

## 4. Total charge and comparison

For a duration $T$ and total variation $V$ of the argument slope, the argument allowance and displacement error are
$$
 \begin{split}
   s_* &=a+2/\sqrt b+10/b,\\
   E_* &= b^{-1/2}\left[(0.01+\sum a_k R_k)T+
           (0.002+\sum a_k D_k)V+0.18+\sum a_k(J_k^0+J_k^1)\right].
 \end{split}                                                       \tag{8}
$$
The sums here may run to $b/128$. As usual discard the last sample for the multiplier calculation before the frequency expansion and bound it directly. The shorter sample duration in (5) may be enlarged to the given duration. In the conversion to the integer displacement, restore both stairs using the integer translation of $f$. The restored integrands have magnitude below eleven. The following checks give the allowances used in (8).

* For $k>b/128$ and the conversion rate use $4\cdot128^2 K^2/(\pi b^{3/2})+12/\sqrt b<0.01$ by CenteredAverage. For the regular derivative term $10\sum k a_k/b\le20K/b<0.002$.
* The two regular endpoint terms use $\sum W_v\le n_g/L_0$ and $\sum a_k<1.74$ as in [ClippedFrequencies](ClippedFrequencies.md). With the two time centering errors and partial steps the charge is at most $1/9+6/(36\sqrt b)+220/\sqrt b+3.48/L_0<0.18$.

Write $V\le vT+e$ on the given arc, using Section 2 of SeamVariation with its number of seams bounded by $T+1$. The [checks](verify_block_spectrum.py) give $v\le9.8$ and $v+e\le12.1$ on every arc of length $0.01$ in the cost variable. Thus $E_*\le(R T+J)/\sqrt b$ by substituting these affine bounds in (8), retaining each pair $v,e$ together.

Use no shift of the time origin. On an excursion with adverse height gap between $20/b$ and $(J/\sqrt b+21/b)$ the integer floor ordering holds throughout each whole step. With cost tolerance at least
$$
       s_*+(\beta R+J)/\sqrt b+30/b
$$
the unwrapped lower argument is below the reference argument by at least $s_*+\beta R/\sqrt b$, with the opposite inequality on the upper side. Equation (3) pays the entire rate $RT/\sqrt b$ after restoring the floors. Thus the gap can grow by at most $J/\sqrt b$ on this excursion, preventing a crossing. Starting at equal height and using the one-unit displacement estimate for rotations gives the theorem, since the gap is below $0.01$. This is the bottom comparison of [ShiftedSeams](ShiftedSeams.md) using the slope bound in place of a mismatch of clocks.

## 5. Verifying the numbers

The sum to check is
$$
  \sum_k a_k\big[\beta R_k+J_k^0+J_k^1+(12.1+9.8(\beta-1))D_k\big].
$$
For each $k$ the bracket is convex in $\sqrt g>0$. Indeed the first term is a positive multiple of the Euclidean norm of a constant and a linear term, and the other terms are sums of nonnegative multiples of $\sqrt g$ and its reciprocal. Use the larger endpoint at $g=1$ and the odd part of $k$. For $k\le4096$ the checks round square roots, reciprocals and logarithms outwards and use the sine bound of [FrequencyGrid](FrequencyGrid.md). The two sums are below $33.576538$ and $49.782328$ respectively.

For $k>4096$ one has $L<2.16 k$. In units of $\sqrt k$ the four quantities $R_k,J_k^0,J_k^1,D_k$ are at most $4,0.37,0.07,0.12$ respectively. Use $g\le k$ and $\log(1+2.01\sqrt k)\le0.077\sqrt k$. Thus $15\sqrt k$ suffices for the bracket, and the tail costs at most $15\cdot 2K^2/(3\pi\cdot4096^{3/2})<0.14$. Add $2+0.18+0.01\beta+15\cdot0.002$ to obtain the bounds $35.936548$ and $52.144828$ for the coefficient in (2). This proves (1)–(2). $\square$

**Relation to arithmetic tensor geometry.** The motivation was to keep shared indices through a contraction. The [mean-width law, Theorem 3.4](https://arxiv.org/abs/2612.39031) assigns a geometric value to a shared diagonal. The [simultaneous adelic comparison, Theorem 1.3](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L197-L220) compares local losses to a height. Our quantity is a modulus of a finite sum for every initial phase. For example the all-ones matrix of order two and the matrix with its bottom right entry negated have the same entry magnitudes and different contractions against all-ones vectors. Even the two unitary diagonal sign choices $\operatorname{diag}(1,1)$ and $\operatorname{diag}(1,-1)$ have equal rank, singular values and integral elementary divisors while giving contractions two and zero. Thus the rank and integral data alone do not determine the relevant cancellation. Equations (4) and (5) are finite Hilbert space inequalities and the argument makes no use of the validity of any recent conjectural application of the adelic comparison.
