# A continuous Fourier estimate with separate charges for jumps

**Status.** Hand proof with an [integer lattice sum](jump_spectrum.c) and [rational bounds](verify_jump_spectrum.py). No particular radix or phase list is sampled. This note, [RotationAreas](RotationAreas.md) and [SpatialFeedback](SpatialFeedback.md) supply the order-two comparison in [ThreeDigits](../rivers/ThreeDigits.md).

Let $B=2^{25}\le b<2B$, and use any stable nonzero phase cycle of period $\ell$ with $3\le P=b/\ell<48$. Use $F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor$ and its full mean $f_0$. Define $f$ as in [CenteredAverage](CenteredAverage.md) with $K=88$. Thus $f$ is the convolution of $f_0$ with the sum of two independent uniforms on $[-a/2,a/2]$, $a=1/(\pi K)$. Put $G=Rf$.

**Theorem.** Both inequalities (2) of [ClockMatching](ClockMatching.md) hold for $|A|\le3.08$, with common velocity $G$, displacement allowance $1.012$ and cost tolerance
$$
                   \eta_2=a+C/\sqrt b+260/b .                      \tag{1}
$$
In the table the left endpoint is included. The two full means differ from $1/2-z$ by at most $d$. This follows first, using (3) of CenteredAverage with smoothing parameter $h$ at the right endpoint of each row. In particular this part of the calculation is independent of RotationAreas.
$$
\begin{array}{c|r|r|r|r}
 P&h&10^3d&C&\text{charge rounded up}\\\hline
 [3,4)&140&7&55.5&55.073\\
 [4,6)&100&9&55.5&55.133\\
 [6,8)&90&11&55&54.164\\
 [8,10)&70&13&54.5&53.828\\
 [10,12)&70&15&54.1&54.002\\
 [12,16)&50&18&53.7&53.630\\
 [16,20)&45&20&53.9&53.814\\
 [20,24)&40&23&54&53.409\\
 [24,32)&35&27&55&54.569\\
 [32,40)&30&31&54&53.454\\
 [40,48)&26&35&53.3&53.244
\end{array}                                                         \tag{2}
$$

## 1. From steps to a time integral

Linearly interpolate a path $X$ of [ClockMatching, (1)](ClockMatching.md), and set $F_t=F_{\lfloor bt\rfloor+l}$ with arbitrary initial phase $l$, extended periodically to all real $t$. Use a rotation solution $Y$ with input $f$, at $A$ and clock $t'=t-\rho$ in the lower comparison or $t'=t+\rho$ in the upper, with $\rho\ge0$. Write
$$
       \xi=A+t'-Y,\qquad \zeta=\xi',\qquad
          H=1+|A+1/2|+d .
$$
Then $|\zeta|\le H$ and $|Y'|<5$. Put $L_0=1/(3\sqrt b)$.

Here is the centering estimate used over any interval of duration $T$. For $z=\xi$ plus a constant, compare the integrals of $F_t(z(t)-a-HL_0)$ and $f(z(t))$ from below, or $F_t(z(t)+a+HL_0)$ and $f(z(t))$ from above. Extend $z$ constantly outside the interval. Average the first integrand with time translated by the sum $v$ of two independent uniforms on $[-L_0/2,L_0/2]$. On writing $F_t(u)=\{u+\alpha_{\lfloor bt\rfloor+l}\}-u$, the endpoint error for the fractional part is at most $\mathbb E|v|=L_0/3$. For the real term the symmetric shifts have error at most $HL_0^2$, by pairing the two end integrals at each endpoint and using the Lipschitz bound. By monotonicity and the support of the spatial smoothing the shifted value in the lower comparison is at least $\mathbb E_Z F_{t+v}(z(t)+Z)$, where $Z$ is the spatial shift defining $f$. The reverse holds in the upper comparison. The two end errors together cost less than $.12/\sqrt b$.

It remains to bound the integral of
$$
              \mathbb E_{v,Z} F_{t+v}(z(t)+Z)-f(z(t)).
$$
At positive spatial frequency $k$, combining the two signs, the weight is
$$
 a_k=\frac1{\pi k}\left(\frac{\sin(k/K)}{k/K}\right)^2 .
$$
Let $m$ be the reduced odd denominator, $g=(k,m)$, $n_g=\operatorname{ord}_{m/g}(2)$ with order one for denominator one, and $B_g=b/n_g$. The time coefficient on this reduced period at frequency $-vB_g$ for nonzero integer $v$ has modulus at most
$$
 \frac{\sqrt{m/g}}{n_g} W_v,\qquad
 W_v=\min(1,M^2/(vB_g)^2),\qquad M=3\sqrt b/\pi .
$$
Indeed integrating the step function gives the discrete coefficient from [MovingArgument, (3)](MovingArgument.md) times the normalized integral of a unit complex exponential over one step. This bound includes every alias of the discrete coefficient. The triangular time smoothing supplies the squared sine quotient bounded by $W_v$. The constant time coefficient cancels. The expansions after smoothing are absolutely summable for each fixed radix.

For the integer comparison, on an interval with adverse gap $B'=Y-X$ or $X-Y$ between $20/b$ and a proposed ceiling $w$, the sampled height floor is at most $\lceil Y\rceil-1$ or at least $\lfloor Y\rfloor$, respectively. This follows from $|X(t)-X_{\lfloor bt\rfloor}|\le11/b$ in the step notation of ClockMatching. The sampled $t-X$ differs from its interpolated value by at most $12/b$. Thus for the lower rule at $A-\eta_2$ the unwrapped argument at the input is at most
$$
               \xi-\eta_2+\rho+w+12/b ,
$$
and the upper rule has the reverse bound at $\xi+\eta_2-\rho-w-12/b$. In particular if
$$
               \eta_2\ge a+HL_0+\rho+w+\theta+20/b,               \tag{3}
$$
we may use the preceding estimate with $z=\xi-\theta$ or $\xi+\theta$, $\theta\ge0$. Pull the integer clock and height floors outside $F_t$ by its exact translation law. In the interpolated derivative the factor $(b-1)/b$ and the term $1/b$ cost at most $12/b$ per time unit since the original argument with both fractions is bounded by five. These comparisons hold on partial steps as well. Restoring the floors gives the reference velocity, the angular surplus at separation $\theta$, and the gains from any additional integer floor differences. We use this last fact in Section 4.

## 2. Integral and jump bounds

Use $11/8\le c\le3$ and $H/c\le3$. For a time frequency $v\ne0$, at slope $u$ write
$$
 x=\frac{ku-vB_g}{c\sqrt k},\quad
 L(x)=\operatorname{sgn}(x)\min(3|x|,1,1/|x|),\quad L(0)=0 .
$$
Use the primitive multiplier $L(x)/(2\pi\mathrm i c\sqrt k)$ on $\exp(2\pi\mathrm i(kz(t)-vB_gt))$. The residual in integration by parts is $Q_1(x)=1-xL(x)$ and $|L'|$ is bounded almost everywhere by
$$
 Q_2(x)=\begin{cases}
  3&|x|\le1/3,\\
  0&1/3<|x|<1,\\
  1/x^2&|x|\ge1 .
 \end{cases}
$$
At a jump of $\zeta$ one may integrate this derivative along the interval between the slopes. For unit jumps at $k\ge25$ another estimate will be useful. Put $s=\sqrt k/c\ge1$ and
$$
 K_s(x)=\begin{cases}
     1/\max(1,|x|)&|x|\le s,\\
     s/(|x|(|x|+s))&|x|>s .
   \end{cases}
$$
Then $|L(x+s)-L(x)|\le K_s(x)+K_s(x+s)$. If the arguments straddle zero, both are in the first part. Otherwise use the nearer argument, by the bound on $|L|$ in the first part and the exact reciprocal difference in the second. This gain is available at each full crossing even if the spacing of the time frequencies is small.

For a kernel $Q$ let its sum mean
$$
       \frac1c\sum_{k=1}^{4096}\frac{a_k B_g}{\sqrt g}
                \sum_{v\ne0} Q(x;k,v).                            \tag{4}
$$
Take upper bounds for all $|u|\le H$. The six quantities in the grid are the sums for
$$
 Q_1,\quad Q_2,\quad \mathbf1_{k<25} Q_2,\quad
 \frac{W_v}{\sqrt k\max(1,|x|)},\quad
 \frac{\mathbf1_{k\ge25}}{\sqrt k}K_{\sqrt k/c_0}(x)
                 \quad(c_0=11/8,\ 2).
$$
Write these bounds as $F,L_2,L_0',J,Z_1,Z_2$ respectively. The last two use $c_0\le c$, keeping the actual $x$. The splitting at 25 may instead use the smaller representative of $k$ in Section 5. Use $Z=Z_2$ when $c\ge2$ and $Z=Z_1$ otherwise. Define
$$
 \begin{split}
 R_0&=c(F+.09)+12/\sqrt B,\qquad D_0=(L_2+.33)/(2\pi c),\\
 J_0&=J/\pi+.025+.12,\qquad
       \beta=\min\left(1,\frac{L_0'+2cZ+.33}{L_2+.33}\right).
 \end{split}                                                       \tag{5}
$$
For any reference interval of duration $T$ charge the variation of $\zeta$ at weight one, allowing weight $\beta$ on the unit jumps specified in Section 3. Denote this total by $\mathcal V$. The error including centering and the step conversion is bounded by
$$
                (R_0 T+D_0\mathcal V+J_0)/\sqrt b .                \tag{6}
$$
Indeed $\sqrt b\sqrt{m/g}/n_g\le B_g/\sqrt g$. The residual gives $cF$, and differentiating the multiplier in $u$ costs $Q_2/(2\pi c^2)$. The two ends give $J/\pi$. The alternative estimate on the two sides of a jump costs $2Z/(2\pi)$ in addition to the restricted derivative. One can apply integration by parts on the open arcs and sum the boundary differences, or use the chain rule for a Lipschitz multiplier on a function of bounded variation. The reference is piecewise absolutely continuous in slope with one-sided limits, by the open-strip equation and the contact counts of [SeamVariation, Section 2](SeamVariation.md).

For the tail $k>N=4096$, take $A_*\beta_*+F_*|u|$ for the band of radius $\beta_*\sqrt k$ in [FrequencyGrid, Section 2](FrequencyGrid.md) with the current $K$ and at most six distinct primes. As in [ClippedFrequencies, Section 3](ClippedFrequencies.md), the tail charges for $Q_1,Q_2$ are at most
$$
          2A_*/3+3F_*<.09,\qquad 8A_*/3+9F_*<.33 .
$$
Use the derivative charge on this entire tail at jumps. For the endpoints use the nearest integer and ordered harmonic estimate of CenteredAverage, Section 2, with $M\le8192$ and $6.01+2\log(8192)<25$. The cost including both endpoints is at most
$$
             \sum_{k>N}a_k(25+3\sqrt k)/\pi<.025 .
$$
This proves (6) with the constants in (5).

## 3. Variation at the different costs

Write $n$ for the number of interior reference clock seams and $z_0$ for a zero of $f$. We need bounds $\mathcal V\le vT+jn+e$. In the open strips
$$
 \zeta=U+\lfloor Y\rfloor-\lfloor t'\rfloor,\qquad U=1-f(\xi).
$$
Use [SeamVariation, Section 2](SeamVariation.md) for contacts, in particular for waits where $\zeta=1$. When $A\le-.5-d$ or $A>1.5+d$ there are no waits. All the spatial and time jumps then have magnitude one and can use weight $\beta$. Coincident events either cancel or make a jump of two which splits into two jumps of one with intermediate slope still in $[-H,H]$.

For $A\le-.5-d$ put
$$
  M_1=1.5-A+d,\quad l=\min(1,(1.5+A+d)_+),\quad
  r=\frac{1-A+d}{1+1/(2M_1)},\qquad e_1=\frac{1+1/M_1}{8(1+1/(2M_1))}.
$$
The increasing height satisfies $\Delta Y\le rT+e_1$ by integrating
$Y'\le1.5-A+d-\{t'\}-(1-\{Y\})$ and using
$\int(1-\{Y\})\ge(\Delta Y/2-1/8)/M_1$. Also
$$
 \int|\zeta|=\Delta Y-T+2\int\zeta_+
       \le\Delta Y-T+l^2 T+1/4
$$
since $\zeta_+\le(.5+A+d+\{t'\})_+$, a function of the clock with mean $l^2/2$ and centered primitive of oscillation at most $1/8$. The latter fact holds for a monotone one-Lipschitz function on $[0,1]$ repeated periodically, by integrating its difference from the mean on either side of the mean crossing. The variation of $U$ is bounded by $\int|\zeta|+4d(n+1)$ on the two monotone parts per period. At $l=0$ the slope $\zeta$ is nonpositive, so use $\Delta Y-T+2d$ instead. There are at most $n+\Delta Y+1$ unit jumps. Thus use
$$
 \begin{split}
 v&=(1+\beta)r-1+l^2,\qquad
 j=\beta+4d\mathbf1_{l>0},\\
 e&=(1+\beta)e_1+\beta+
     \begin{cases}1/4+4d&l>0,\\2d&l=0.\end{cases}
 \end{split}
$$

For $-.5-d\le A\le z_0$, take $l=.5+d-A$. The integral of $(-\zeta)_+$ is at most that of $(l-\{t'\})_+$. Keeping its exact mean in the corresponding estimate of SeamVariation gives
$$
     v=1+\begin{cases}l^2&l\le1,\\2l-1&l>1,\end{cases}
         \quad j=1+4d,\qquad e=2.25+4d .
$$

For $A\ge z_0$ put $M_1=A+.5+d$, $r=(A+d)/(1+1/(2M_1))$ and take $e_1$ as above at this $M_1$. Now $-\Delta Y\le rT+e_1$. Up to $A=1.5+d$ use $v=1+2r$, $j=1$, $e=2+2d+2e_1$ including all waits. Above this threshold the variation of $U$ costs at most $T-\Delta Y+2d$ and there are at most $n-\Delta Y+1$ unit jumps. Thus
$$
            v=1+(1+\beta)r,\qquad j=\beta,\qquad
                   e=\beta+2d+(1+\beta)e_1 .
$$

## 4. Keeping the gap bounded

Set $R=R_0+D_0v$, $S=D_0j$, $J_1=J_0+D_0e$. Three ways of using (6) give the following charge in units of $1/\sqrt b$ in (1):
$$
        H/3+\min\{2R+S+J_1,\ q(R+S)+J_1+S\}.                      \tag{7}
$$

**Moving the clock.** Use $\rho=(R+S)/\sqrt b$, $\theta=0$. Each full mismatch interval supplies a unit gain per unit time by the clock floor difference in Section 1. As in [SeamVariation, Section 3](SeamVariation.md), trim partial mismatch intervals at the ends. On them the adverse gap cannot increase, apart from an allowance $100/b$ covering endpoint steps. In detail the sampled and reference fields both lie between $-z$ and $1-z$. The unit floor difference covers their difference at the same argument and the extra angular allowance in (3) covers the step change and multiplier error. After trimming, every interior reference seam has a full mismatch interval, and the remaining duration is at most $n+1$. Thus the increase of the adverse gap is at most
$$
       (RT+Sn+J_1)/\sqrt b-n\rho+100/b
                      \le(R+J_1)/\sqrt b+100/b .
$$
Starting at $20/b$, take the ceiling $w=121/b+(R+J_1)/\sqrt b$. Substitution in (3) gives the first charge in (7).

**Keeping the clock fixed.** Use $n\le T+1$ so the rate is $R'=(R+S)/\sqrt b$ and the fixed charge is $E'=(J_1+S)/\sqrt b$. For $A\le-.90$ one option is the $q$ of [SpatialFeedback](SpatialFeedback.md). Use $\theta=0$. On an excursion from the bottom of the strip write $D=B'-20/b$. On the lower side, whenever $\{Y\}<D$ the sampled floor is at least one unit below $\lfloor Y\rfloor$, since the interpolation costs at most $11/b$. On the upper side, $1-\{Y\}<D$ gives the opposite extra unit. Here $Y$ is strictly increasing and integer heights themselves occupy zero time. Thus (1) of SpatialFeedback holds with $R',E'$, including on every subinterval. The ceiling $w=21/b+E'+qR'$ suffices. The smallness conditions $R'<.01$, $qR'<.012$ follow whenever this method is selected with charge below $C$, since $C/\sqrt B<.01$.

For $A>.5+d$ or $A<-1.5-d$ there is also the reciprocal-slope option of [CenteredAverage, Section 4](CenteredAverage.md). Use respectively
$$
 (m_1,l,j_1)=(A-.5-d,1+A+d,4.125)
       \quad\text{or}\quad (-A-1.5-d,1-A+d,1.125).
$$
Here $|\zeta|\ge m_1>0$. The integration by parts of [DoubleAverage, Section 3](DoubleAverage.md) uses a primitive correction of oscillation at most $2d\theta$. On the positive-cost side only decreases of $\zeta$ matter. The contact count in SeamVariation bounds these by $n-\Delta Y+1$, each of size at most one per boundary, also for a wait and with two allowed at coincidence. This argument uses $A>z_0$ and $\zeta>0$, which hold throughout the stated range. Thus at most $lT+j_1$ charges are needed. On the negative side use only upward crossings. With $D_m=1/(m_1(m_1+1))$, take
$$
     q=\frac{1+2d(1/m_1+j_1D_m)}{1-2dlD_m}
$$
when the denominator is positive. The angular surplus at $\theta=R'/(1-2dlD_m)$ gives a ceiling $w=21/b+E'+2d\theta(1/m_1+j_1D_m)$, so $w+\theta=21/b+E'+qR'$. This proves the second charge in (7) for either option. When neither improves on two we may set $q=2$, since the first charge then dominates.

We bound (7) on intervals $[i/100,(i+1)/100]$ covering $[-3.08,3.08]$, using the applicable branches in Section 3 including every possible $z_0$. Cells strictly inside $(.082+d,.937)$ may be omitted. In fact $G$ vanishes on this open interval by [LayeredProfile, (1)](LayeredProfile.md) and [RotationAreas](RotationAreas.md). For any omitted cost the lower estimate follows from a larger cost still on the plateau in a checked boundary cell, and the upper from a smaller such cost. Use each $c=i/16$ for $22\le i\le48$ with $H/c\le3$, rounding $H/c$ up to the next eighth for the spectrum. The least available upper bound gives the last column of (2) after maximizing over the cost cells. When a cell straddles a change of variation formula, the gap argument is used on its actual branch. The ceilings stay below $C/\sqrt b+250/b<.011$ and (3) holds. The whole-period estimate (1) of [ShiftedSeams](ShiftedSeams.md) now proves the theorem with the stated displacement allowance, subject to the integer bounds below.

## 5. Enclosing the six sums

In (4) write $k=gj$, $r=B_g/(gc)$ and $t=|u|/c$. At this divisor the weights before the inner sum are
$$
    \frac r{\sqrt g}\frac1{\pi j}
       \left(\frac{\sin(gj/K)}{gj/K}\right)^2,\qquad
                     |x|=\sqrt{g/j}\,|jt-vr| .                     \tag{8}
$$
The last three sums have the additional factor $1/\sqrt{gj}$. Use [FrequencyGrid, Section 3](FrequencyGrid.md), retaining the primes $3,5,7,11,13$ dividing $m$ and replacing the larger primes by the first available primes above 13 in order. Use every exponent vector with $g\le4096$ and $(\prod p)g/\operatorname{rad}(g)\le2^{26}$ for the selected primes. With $r_0$ distinct primes we have
$$
  2^{r_0-1}\prod_{p\ \mathrm{retained}}p/(p-1)\le P,\qquad
   2^{\max(0,r_0-1-\nu(g))}\le cr\le P ,
$$
where $\nu(g)$ counts distinct prime factors. The lower bounds use unit group orders. The upper bound follows by projecting the full cycle to modulus $m/g$, where each residue has at most $g$ lifts. For unchanged $g$ supported on retained primes use also $cr\ge P/g$. Each divisor may maximize over its own interval independently.

The squared sine weight uses the Taylor polynomial of the sine quotient through degree 192 with the next term as an error, rounded up in units $2^{-40}$ as in FrequencyGrid. If $g$ contains a replaced prime, take the maximum of these bounds from $gj$ to 4096. The other factors can use the decreased $g$ while keeping the true $r,t$. In $Q_2$ replace the middle zero by one when the divisor can change. In the jump bound the ratio $s/|x|=j/(c_0|jt-vr|)$ is independent of $g$ while $1/|x|$ can only increase. The same replacement works for the endpoint weight since $B_g=gcr$. At $gj<25$ after replacement use only the derivative for this pair even if the original frequency was larger.

Whenever a retained prime divides $m$ but not $g$, $j$ cannot be a multiple of that prime. Keep these exclusions on the first $5,4,3,2,1,0$ retained-prime positions in the fixed list of five, respectively for $g$ through $11,21,49,81,143,4096$ in successive ranges. Forgetting some exclusions increases the sum. The code accumulates by the divisibility mask of $j$, then sums all masks disjoint from each exclusion mask.

**Lattice.** Write $D=4096$ only for the mesh denominator in this calculation. Cover $1/4\le r\le48$ with successive intervals $d_0\le Dr\le d_1$ beginning at $d_0=1024$, $d_1=\lceil129d_0/128\rceil$. There are 668 intervals. Contract both $r,t$ by $d_0/(Dr)$. The factor for expanding back is strictly below $\kappa=1+1/128+1/1024$. Use $d_1/D$ for the outside factor $r$. Store maxima in bins of $d_1$ whose lower boundaries start at 1024 and increase by taking the ceiling after multiplication by $9/8$. Include all bins from the stated lower bound for $Dr$ through $\kappa$ times the upper bound. At each angular endpoint $1/8,2/8,\ldots,3$ maximize over the mesh intervals $[a,a+4]/D$ up to that endpoint.

Let $y$ be the distance from $vd_0$ to $[ja,j(a+4)]$, and $h=\lfloor D\sqrt{j/g}\rfloor$. Bound $Q_1,Q_2$ by the following pairs as in [ClippedFrequencies, Section 4](ClippedFrequencies.md):
$$
 \begin{array}{c|cc}
    &Q_1&Q_2\\\hline
 3y\le h&1-3gy^2/(jD^2)&3\\
 3y>h,\ y\le h&1-y/(h+1)&1\\
 y>h&0&jD^2/(gy^2)
 \end{array}
$$
The middle right entry may be zero at an unchanged divisor if $y+4j\le h/\kappa$. In fact the true absolute argument is then strictly between $1/3$ and one. For the last row on each side use the first two inverse squares and the integral beginning half a spacing before the third point, by convexity.

For the endpoint sum the kernel before the factor $1/\sqrt{gj}$ is at most one through $h$, followed by $(h+1)/y$. Put $U=\lceil5800D/g\rceil+j(a+4)$. Beyond $U$ multiply this last bound by $(U/y)^2$, since $M/c\le5800$ and $|v|d_0\ge y-j(a+4)$. From the first distance $y>h$ take two explicit terms without the extra weight and for the rest the decreasing integral from $y+d_0$. This adds at most
$$
         \frac{h+1}{d_0}\left(\log^+\frac{U}{y+d_0}+\frac12\right).
$$

For the jump kernels put $\Gamma=\lceil Dj/c_0\rceil\ge h$ on their range. Use one through $h$, then $(h+1)/y$ through $\Gamma$, and $(h+1)\Gamma/(y(y+\Gamma))$ above it. Indeed these use upper bounds for $1/|x|$ and $s/|x|$, including the possible change of branch. From the first distance $y>h$ take one term and the decreasing integral from $y$. The latter is $(h+1)/d_0$ times $\log(2\Gamma/y)$ for $y\le\Gamma$ and $\log(1+\Gamma/y)$ otherwise. All sums include both sides and the points in the closed mesh interval. Remove $v=0$ by subtracting a lower rounding of the majorant already included there, before applying the time weight at any nonzero frequency.

**Arithmetic.** The code rounds the two spatial weights up in units $2^{-25}$ and kernel sums up in units $2^{-17}$. For $a\ge1$ write $a=2^j u$, $1\le u<2$, $l=\lfloor1024(u-1)\rfloor$. A lower bound on $2^{17}\log a$ is
$$
       90852j+\sum_{i=1}^l\lfloor 2^{17}/(1024+i)\rfloor .
$$
The error is below 1450 for the positive 32-bit arguments here, by the right Riemann sum, the missing last interval and the rounding errors. Use the lower difference plus 1450 for positive log ratios. The integer loop checks the weight ranges and a bound $2^{54}$ on each peak before the final upward rounding and multiplication by $d_1$. Its output unit is $2^{-19}$. The remaining sums and all tests of (7) use Python integers and fractions.

For unsigned range checks, $gh\le2^{18}$, $d_0<2^{18}$, $jD\le2^{24}$, and $U<2^{27}$. There are at most 17 central points and at most 257 points per side through $h$. The sum of their squares times $3g$ is at most $3\cdot257\cdot2^{36}$. The scaled inverse-square numerator is $j2^{41}\le2^{53}$. The first distance after $h$ is at most $h+d_0$ and the zero-frequency distance is at most $3jD$, so the inverse-square denominators fit in 64 bits. For the jump numerator $2^{17}(h+1)\Gamma$ use $\Gamma\le\lceil 2^{24}8/11\rceil$ and $h\le2^{18}$. Each side integral in kernel units before scaling is less than $257(1+\log(2^{27}))$, by the displayed formulas. Together with the central sums and the two inverse squares and their tail, each kernel sum is below $15000\cdot2^{17}$. The sum of the integer weights is below $\sum_{j\le4096}(2^{25}/j+2)<2^{29}$. These bounds suffice before the peak check. After it the multiplication uses at most $\lceil 2^{54}/2^{17}\rceil d_1<2^{56}$.

**Correction to the exclusion calculation.** The first version selected all patterns containing a requested mask instead of the patterns disjoint from it. The corrected calculation sums over the subsets of the complement. The C check now tests every basis vector for each of the six mask sizes, covering $1+4+16+64+256+1024=1365$ input and exclusion pairs, and the Python checks compare the encoding with the list of excluded primes. The charges in (2) have been recomputed. The allowances $C$ have been increased on $[10,12),[12,16),[16,20),[40,48)$ to $54.1,53.7,53.9,53.3$ respectively. The 44 tests of ThreeDigits pass with these allowances. Run `python -B verify_jump_spectrum.py --masks` to include the C mask tests without the full grid.

Run `python -B verify_jump_spectrum.py --grid --jobs 14` in this directory to reproduce (2) for 122 prime sets and 326 representative divisors. The default invocation omits the lattice sums and checks the means, tails, duration inequalities and error budgets. $\square$
