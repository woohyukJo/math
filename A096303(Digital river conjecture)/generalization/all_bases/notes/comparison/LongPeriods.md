# Long periods at the common clock of length $b^4$

**Status.** Hand proof candidate with a [finite integer and rational calculation](verify_long_periods.py). The calculation treats all lifts of one reduced denominator together. It never constructs a list of successive phase representatives of a river.

**Theorem.** Let $2^{23}\le b<2^{27}$ and let $\ell>b/40$ be the length of a nonzero doubling cycle modulo the odd part of $b-1$. At every fixed integer drift $e\ge0$, any two nonnegative starts whose shifted residues $x+e,y+e$ lie on that cycle meet under $n\mapsto n+s_b(n)+e$, allowing unequal iteration counts.

This supplies the remaining input to [MiddleDepth](../rivers/MiddleDepth.md). We use the same height $b^5$, clock length $b^4$, three fractional parts above a first velocity, and the same width criterion as in its matched comparison. No split at an intermediate power of two is needed.

## 1. A comparison at the lowest clock

Put $B=2^{23}$, $P=b/\ell$. On the negative stable lift the phases have the form $\alpha_i=\{2^i a/m\}$ with $(a,m)=1$, $m>1$ odd and
$$
              b=fm+1,\qquad \ell=\operatorname{ord}_m(2),
                        \qquad 1<P<40 .
$$
Write $f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor)$, $f_{\rm u}(x)=1/2-x$, and $\lambda=\min_x\operatorname{avg}_i\{x-\alpha_i\}$. As in MiddleDepth write $g_*$ for the least first coefficient of speed $b$ over the rotation orbits. Throughout the interval,
$$
                          g_*/b>\lambda-.0131 .                    \tag{1}
$$
Use [PrimitiveReward, (2)](PrimitiveReward.md) with $h=1/212$, $u=2/2896$, $t_0=1/5792$. Bound $U,V,V_2,Z$ there using $b\ge B$, $\sqrt b\ge2896$, $P\ge1$, then take $X/b=2U+Z$. The error is at most $h+Z+X/(b-1)+E/(1-E)$ with $E\le X/b+(10+\log B)/B$. This proves (1) by the scalar check, using $g_*\ge2$ if the parameter $\mu$ there is nonpositive.

The input to the rest of the proof is a nonincreasing right-continuous velocity $F$, a price $\eta_2$ and an allowance $C_0$. On the lower and upper rules in [ClockMatching, (1)](ClockMatching.md), respectively, we require
$$
 \begin{aligned}
  A_i\le A-\eta_2&\quad\Longrightarrow\quad X_{nb}-X_0\ge nF(A)-C_0,\\
  A_i\ge A+\eta_2&\quad\Longrightarrow\quad X_{nb}-X_0\le nF_-(A)+C_0
 \end{aligned}                                                       \tag{2}
$$
for every positive integer $n$ and every initial phase. The subscript minus denotes a left limit. We first describe the common consequence of (2).

### A single entrance test

Use [BandEntrance, Sections 3–4](../rivers/BandEntrance.md). The three needed sign data of $RF$ are
$$
 \bar p_2\le .031408+e_c,\qquad
 \bar q_2-1\ge .0163-e_c,\qquad \bar d_2<.066 ,
$$
with $0\le e_c\le.046$. The drop of $F$ over any interval longer than one must be at least $1/k$, $k=3$ or $4$. The comparison will have the geometric bounds used there with global translate at most $.067$. Let $M$ be a bound with $\lambda\ge1/2-M$.

The launch counts (9) there, evaluated at the four dyadic exponents, give $b(r_2,r_3,\tau)\le(u_2,u_3,u_*)$ coordinatewise, where
$$
 (u_2,u_3,u_*)=
 \begin{cases}
       (163,1007,1850)& k=3,\\
       (195,1160,2124)& k=4 .
 \end{cases}
$$
The cost after all reductions is above $-.05$. The upper cost is below $.078$. Hence the argument speed is at most $3.72$ including the geometric multiplier, since $3+.078+.5+.067<3.65$. Take $c_*=1.870$ in (10) there, with the same conditions on the shifts, and denote the resulting transfer error by $\eta$. The domain $|A|\le3.18$ suffices, and $|A|\le3.07$ suffices when the cost is positive, $\bar p_2<.047$ and $\rho<.003$. In the latter case use $3.047+\rho+3/b<3.07$ at a mismatch. On omitted blocks the same adverse rate $2.25-I/k$ applies by the linear bounds on the velocity.

With $N\le1700$ as in MiddleDepth, take
$$
 \begin{aligned}
       W&=2\eta+(u_*+1800)/b,\\
       G&=.5163-M-.0131-e_c-\eta-(u_2+u_3+u_*+120)/b .
 \end{aligned}                                                       \tag{3}
$$
The proof of (11) in BandEntrance gives its early exit and finite-peak estimates and (4) of MiddleDepth with $\nu=52/3$, $t_*=.0036$. In [AutomaticWeight](../rivers/AutomaticWeight.md) take the same $q=163840,\sigma=.966$ and auxiliary scalar 17 as in MiddleDepth. At $t=0,.0036$ it suffices to have
$$
 n=\max(q,b(W+t)/\sigma),\qquad
       n/b<1/20,\qquad (n/b)\log(1+n)<G+(52/3)t .                   \tag{4}
$$
The other size conditions hold even at $n/b=1/20$ since $b<2^{27}$. The test extends to the whole interval by convexity. This gives coalescence by [EntranceChain, Section 5](../rivers/EntranceChain.md).

## 2. Two ways to supply the lowest clock

The first calculation is inexpensive for a specified denominator. The second gives a bound independent of the denominator when $bf$ is large and a sharper joint estimate on the cases left by the first calculation.

### The discounted comparison

If $bf<2^{24}$ then $f=1$ and $B\le b<2B$. Use [OrbitAverages, Sections 1–4](OrbitAverages.md) with cofactor $f$ in place of $d$. The hypotheses on the parameters hold for $P<40$, $\lfloor\sqrt b\rfloor\ge2896$ and $f=1$. The only uses of the original range in those estimates are $m<b/f$, the time smoothing conditions and the cost and step bounds. In particular $Ph<1/2$ and $2\sigma N\le1/(\pi h)$ for the local parameters of that note. Use its $M$ in (3). Write
$$
               p_0=\delta+5.1h+h/3+5.1h^2+25/b .
$$
If $p_0\le.017$, try $F=Rf_{\rm u}$, $e_c=0$, $k=3$, $\eta_2=p_0$, $C_0=1.05$. The correction and displacement bounds in [DiscountedMotion](DiscountedMotion.md) apply, and (2) is needed only for $|A|\le3.07$.

For $p_0\le.062$ one can also take the velocity of [SignedClockShifts, (3)–(5)](../rivers/SignedClockShifts.md). For $0\le j\le64$ let $D_j$ be the largest cyclic gap of the residues $rb\bmod\ell$ for $-j\le r\le j$. Use
$$
     \eta_2=\max((D_j+40)/(2b),p_0-.046),\qquad
                          e_c=(p_0-\eta_2)_+ .
$$
Require $\eta_2\le.017$ and use the allowance of (3) there, including its smaller value for $j=0$. Take $k=3$ for $e_c\le.018$ and $k=4$ otherwise. These are exactly the two affine locations and the drop estimates of BandEntrance. Test (4) with (10) of that note at $h_*=\sqrt{(k+1)1.870 C_0/b}$ rounded up to millionths. Only successful tests are used.

### The four kernels

On every remaining case we establish (2) for $|A|\le3.07$ with
$$
   F=R\widetilde f,\qquad
   \eta_2=\frac1{240}+.00045+\frac{41.5}{\max(4096,\sqrt b)}+\frac{260}b,\qquad C_0=1.013 .                \tag{5}
$$
Here $\widetilde f$ is the modified full mean of Section 4. It uses the polynomials of [PhaseEnergy](PhaseEnergy.md) at order 120 but retains less of the higher spatial frequencies. We will prove
$$
 \|\widetilde f-f_{\rm u}\|_\infty\le d<.015,\qquad
 \|1+\widetilde f'\|_\infty\le d_s<1,\qquad
 \|f_0-f_{\rm u}\|_\infty<.021 .                                    \tag{6}
$$
Thus $\widetilde f$ is decreasing, with the unit translation law and zero integral on $[0,1]$. The sign bounds in Section 1 hold with $e_c=.015$ and $k=3$. Indeed the first width lies between $.111$ and $.135$ by the bounds at $.581-2d$ and $.582+2d$ in [AllPeriods23, Section 1](../rivers/AllPeriods23.md). Its two expansion radii $.096,.006$ give the drop, and $.135(1+2d)/4<.066$. That argument uses only the full means. The interval $(.082+d,.92)$ is inside the zero plateau. Also $-x\le F(x)\le F_-(x)\le1-x$ by [LayeredProfile, (2)](LayeredProfile.md). All reduced costs remain positive by $.0163-.015>(u_2+u_3+u_*+52)/B$.

Use $h_*=2.76/\sqrt b$. We have $D_*<26$, $\rho<.003$ and $g_0<.001$ in BandEntrance. We can therefore take
$$
                  \eta=\eta_2+5.51/\sqrt b+310/b<.017 .
$$
In (3) use $M=.021$. The three points $B,2B,16B$ suffice in (4) by convexity in $\log b$ on either side of $2B$ as proved in [MiddleDepth, Section 3](../rivers/MiddleDepth.md). The speed margin exceeds $.00571$.

## 3. A projection bound independent of the denominator

Here we prove the kernel bounds needed for (5). In [PhaseEnergy, (1)](PhaseEnergy.md) keep the gain $1/\sqrt f$ since $m<b/f$. In detail use
$$
 T_v(k)=\frac1\ell\sum_{i=0}^{\ell-1}
          \exp(2\pi\mathrm i(k\alpha_i-vi/\ell)),\quad
 g_k=(k,m),\quad r_k=\ell/\operatorname{ord}_{m/g_k}(2).
$$
If $v$ is not divisible by $r_k$ the term vanishes. Otherwise
$$
        |T_v(k)|\le \frac{P}{\sqrt{bf}}\frac{r_k}{\sqrt{g_k}},
                      \qquad 1\le r_k\le g_k .                      \tag{7}
$$
The absolute value and $r_k$ are unchanged by doubling $k$. The same $r_k$ applies to $-k$.

Use the four kernels $R,D,Z,J$ of (5) in PhaseEnergy, using scale $2.10$ and time smoothing radius $1/(3500\pi)$. The tail calculation there still applies since $680-4.65k>2.10\sqrt{k}$ through $k=119$. Write $a_{v,k}$ for the nonnegative weighted kernel at the current slope, including $w_{|k|}$ for $0<|k|<120$. Both time signs are represented by the signed spatial indices at $v>0$. Let $o(k)$ be the odd part of $|k|$. Define $g(j,r)$ as the smallest divisor of $j$ at least $r$. For each of the four sums and any $n$ we have
$$
 \boxed{\quad
 \frac{\sqrt{bf}}P\sum_{v=1}^n\sum_k a_{v,k}|T_v(k)|
 \ \le\
 \sum_{\substack{j<120\\ j\ {\rm odd},\,j>0}}
      \max_{1\le r\le j}\frac{r}{\sqrt{g(j,r)}}
        \sum_{\substack{1\le v\le n\\r\mid v}}
                 \ \sum_{o(k)=j} a_{v,k} .\quad}                    \tag{8}
$$
For a given $j$, apply (7) with its actual ratio. Since $m$ is odd, $g_k\mid j$. In particular $g_k\ge g(j,r_k)$. Use this before maximizing over $r_k$. The order of operations is important. All the time frequencies in a summand use **one** ratio. The loss from a large ratio is thus restricted to a sparse set of multiples.

### Applying (8)

For $bf\ge2^{24}$ multiply the errors by $E=\max(4096,\sqrt b)\le\sqrt{bf}$. Take $n$ large enough to include $vP\le680$. The right side of (8) times $P$ bounds the scaled finite sums. For the remaining terms use (6)–(7) of PhaseEnergy, replacing the first line on the right of (7) there by
$$
                \frac2\pi\sum_{k=1}^{119}w_k
                           \left(2.14+\frac{P\sqrt k}{680}\right).
$$
Indeed on either sign the part with denominator $vP$ is bounded by summing the decreasing function $\min(1,3500^2/x^2)/x$ at spacing $r_kP$ above 680. With (7) above, its integral costs at most $2.14/\sqrt{g_k}$ and its first value at most $P\sqrt k/680$. The remaining reciprocal difference and the derivative tail already use (7) above. In the residual tail retain the absolute slope multiplying the derivative tail.

### A sharper evaluation for specified moduli

If $bf<2^{24}$ and the discounted test does not suffice, put $E=\sqrt b$. Here $m=b-1$. For the finite sums use the joint norm of [PhaseEnergy, (1)](PhaseEnergy.md) over the actual signed doubling orbits. Its endpoint tail (7) uses the same orbits. The remaining tails use the same bounds as above. In both calculations
$$
                  2896\le E\le\sqrt{bf},\qquad E/b\le1/2048 .
$$

## 4. Integrating the error in the mean

The reference velocity depends on a *single* field $\widetilde f$ common to both sides of the comparison. We can reduce the derivative of this field if we include the resulting difference in the oscillatory calculation. A primitive of this difference is much smaller than its supremum. We give the details since this step removes all dependence on individual moduli for $bf\ge2^{24}$.

### The two norms of the error

At $1\le k<120$, put $t=k/120$ and use $A_k,D_k,w_k$ from [WeightedBand, Section 1](WeightedBand.md). The one-sided trigonometric bounds with angular shift $1/240$ give two full phase means with affine part $f_{\rm u}$ and coefficients
$$
             T_0(k)\,\frac{\mathrm i A_k\pm D_k}{2\pi k}
$$
at positive frequency $k$. Negative frequencies are conjugate. Use instead the reference field with the same affine part and coefficients $\mathrm i T_0(k)B_k/(2\pi k)$, where
$$
       B_k=(A_k-2tD_k)_+,\qquad
              h_k=\frac{\sqrt{D_k^2+(A_k-B_k)^2}}{\pi k}.
$$
The weights $w_k$ on **nonzero time frequencies** are unchanged. Denote either full mean minus the new field by $H_0$, and let $\mathcal H$ be its periodic primitive of mean zero. Write $\Delta=2P/b$. The bounds in (6), the quadratic norm of $1+\widetilde f'$ and the two new norms admit the simultaneous estimates below. Write $\epsilon$ for the upper bound on the quadratic norm.
$$
 \begin{aligned}
 d&=1.425(P-1)/E+1.8\Delta,&
 d_s&=100.3(P-1)/E+250\Delta,\\
 \epsilon&=9.27(P-1)/E+250\Delta,\\
 E\|H_0\|_\infty&\le U=.262(P-1)+.37E\Delta,&
 E\|\mathcal H\|_\infty&\le V=.00093(P-1+E\Delta).
 \end{aligned}                                                       \tag{9}
$$

For clarity, subtract the transform on all units from $T_0(k)$ and call the difference $T_0^*(k)$. By [CosetEnergy, (1)–(2)](CosetEnergy.md) its bound uses
$$
   \left(1-\frac{\ell}{\varphi(m)}\right)\frac{\sqrt m}{\ell}
                      \le \frac{P-1}{E}.
$$
For a list $a=(a_k)_{1\le k<120}$ of nonnegative weights let $a_k^*=\max_{j\ge k}a_j$. Then
$$
 E\sum_k a_k|T_0^*(k)|
 \le (P-1)\min\left(\sum_k a_k^*,\
       \sqrt{\left(\sum_k a_k\right)
                   \max_{d'\ {\rm odd},\ 1\le d'<120}
                        d'\!\!\sum_{d'\mid k}a_k}\right).
$$
The first estimate is partial summation. The second follows from Cauchy–Schwarz with weights $a_k$ and the divisor maximum in (1) of CosetEnergy. The unit transform contributes at most $\Delta\sum_k a_k^*$ before multiplication by $E$, by the Ramanujan sum estimate of PhaseEnergy.

Use the first estimate for $B_k/(\pi k)$ and $2B_k$. For the quadratic norm use Parseval and the squared-coefficient estimate with the decreasing envelope of $2B_k^2$. The three constants are the upper bounds for $\sum(B_k/(\pi k))^*$, $2\sum B_k^*$ and $(2\sum (B_k^*)^2)^{1/2}$. Apply the second estimate to $h_k$ and the first to $h_k/(2\pi k)$. These give (9). In the specified-modulus calculation also use [PhaseEnergy, (2)](PhaseEnergy.md) with the weights $B_k/(\pi k)/2$, $B_k$ and $h_k/2$ in its three signed sums. The bound for the quadratic norm there uses $M_2(B)$ in place of $M_2(A)$. Decrease each of the four bounds on the part off the units by taking the better estimate. In both calculations the original mean error is at most $d+1/240+U/E$ by the two translated polynomial inequalities.

### A single primitive for the zero time frequency

Use the unwrapped argument $\xi$ of [CoherentSpectrum](CoherentSpectrum.md), its slope $u$, and an arbitrary constant angular shift $z=\xi+\theta$. Set
$$
          \rho_0=.4,\qquad L_0(u)=\frac{u}{\max(\rho_0^2,u^2)} .
$$
On a free arc $u'=a_0(\xi)u$ with $a_0=-\widetilde f'$, and
$$
 H_0(z)=
     \frac{d}{dt}\big(L_0(u)\mathcal H(z)\big)
      +(1-uL_0(u))H_0(z)-L_0'(u)u'\mathcal H(z).                    \tag{10}
$$
This also holds on waits where $u=1,u'=0$, using the actual derivative in (10). At the two knots of $L_0$ use either derivative bound. On a level set of a knot the derivative of the slope vanishes almost everywhere.

Use the following additions to the four scaled kernel sums at absolute slope $x$, with the absolute midpoint slope in the third line
$$
 \begin{aligned}
 D_0(x)&= V/\max(\rho_0,x)^2,\\
 R_0(x)&= U(1-x^2/\rho_0^2)_+ + xD_0(x),\\
 Z_0(x)&= V\min(2/\rho_0,\,1/\max(\rho_0,x-1/2)^2),\\
 J_0(x)&=2V/\max(\rho_0,x).
 \end{aligned}                                                       \tag{11}
$$
Indeed the residual in (10) is bounded in scaled units by $R_0(x)+D_0(x)|1-a_0(\xi)|x$ on free arcs. On a wait the residual vanishes. At a slope jump the primitive is continuous in its spatial argument and the multiplier changes. Its derivative bound gives $D_0$ per unit of variation. A unit jump also permits the bound $Z_0$ by the two endpoint values or the derivative across that interval. The two end contributions cost $J_0$. Thus (10) has exactly the same form of estimates as the time-dependent terms. A uniform loss $U$ per unit of time would ignore the disappearance of its coefficient for $|u|\ge.4$.

## 5. Comparing the motion

Integrate the four kernel bounds in [CoherentSpectrum, Sections 2–4](CoherentSpectrum.md) at scale $E$. We spell out the normalization. The residual, derivative, jump and endpoint terms are all absolute upper sums in these units. In the argument surplus use $\tau/E$ in place of $\tau/\sqrt b$ for the local multiplier parameter $\tau$. The estimates involving $\epsilon$ are unchanged. The terms (11) cover the full mean. Add $12E/b$ to the time rate for step interpolation. The normalized quadratic endpoint charge is at most $.001$ by $4.65 E/(3500\pi)^2<.001$ since $E\le11586$. For the unshifted comparison accept only factors strictly below $1.48$, as in [PhaseGrid, Section 4](PhaseGrid.md). Thus the spatial feedback estimate with its extra size conditions is never required.

The open interval $(.082+d,.92)$ can be omitted by the zero plateau and monotonicity. The remaining directed and mixed motions obey the same rules as PhaseGrid. In particular an interval overlapping the cut at $.92$ may be restricted to the directed part there when the rest is strictly inside the plateau. The output $K$ of this calculation excludes the angular loss from time centering. That loss in the original units is bounded by
$$
              \frac{1+3.57+.015+1/3}{3500\pi}<.00045 .
$$
The shift in the polynomial argument is half a mesh interval, or $1/240$, from [WeightedBand, Section 1](WeightedBand.md). Thus the adverse strip argument of PhaseEnergy, Sections 3–5, gives (2) at price
$$
                \frac1{240}+\frac K E+.00045+\frac{260}b .         \tag{12}
$$
In both evaluations the calculation gives (6), and
$$
           K<41.5\quad(bf\ge2^{24}),\qquad
           K<29\quad(bf<2^{24}\text{ on specified moduli}).
$$
In particular $K/E+.00045+260/b<.013$, so the displacement allowance $1.013$ suffices. Formula (12) is bounded by (5), since $29/2896<41.5/4096$. This completes the mathematical reduction.

## 6. Finite checks and coverage

Run the following command here with assertions enabled and a C11 compiler available. The number of workers does not change the inequalities.

```text
python -B verify_long_periods.py --grid --jobs 10
```

The [driver](verify_long_periods.py) checks (1) and the launch, weight and transfer conditions separately from the grid. The [integer calculation](long_periods.c) has three parts.

1. **Projection.** In (8) use $p=\lfloor16P\rfloor$, $\kappa=16P/p$. For each $p=16,\ldots,639$ take $n=\lceil680\cdot16/p\rceil$ and all 75 cells of length $1/16$ for $|u|/\kappa$ starting at zero. The last cell extends beyond $4.65$. The [shared kernels](phase_kernels.h) use the intervals of [PhaseGrid, Section 3](PhaseGrid.md). After summing both signs at each odd part take the maximum in (8), using $r/\sqrt{g(j,r)}$ rounded up on a grid of step $1/300000$ with the square root rounded down on the same grid. Charge $(p+1)/16$ in place of $P$.
2. **Discounted test.** For $bf<2^{24}$ the only possibility is $m=b-1$. The program takes all odd $B-1\le m<2B-1$ in sixteen equal parts. The driver checks the total in each part. Compute the order by the [prime-power calculation](phase_orbits.h) and omit $40\ell\le b$, already covered by MiddleDepth. Use the [Poisson integral implementation](poisson_bound.h) of OrbitAverages with the rounding conventions of its Section 6. When computing the cyclic gaps the indices $0,\ldots,2j$ give the same gaps as $-j,\ldots,j$. The integer test of (4) rounds the width and logarithm up and the gap down in millionths. With $V=\max(W+t,q\sigma/b)$ it tests $20V<\sigma$ and $V\log(1+bV/\sigma)<\sigma(G+(52/3)t)$.
3. **Grouped sums.** For every pair left by the second part the program checks $8<P<40$ and $2\le\varphi(m)/\ell<40$ before using the full signed orbit tables of PhaseGrid. Use the same slope cells, spacing and tails as in part 1, now with the joint sums of Section 3. Within each integer band $i=\lfloor P\rfloor$ the static norms and the kernel bounds are rounded upwards and maximized. The static factors involving $P$ use $i+1$.

In both kernel estimates take maxima on the intervals with endpoints $1,6,14,26,40$, using the actual occupied integer bands. The jump midpoint and the derivative use the enlarged slope range $1\le\kappa\le 1+1/(16P_{\min})$. Use the least occupied integer band index for $P_{\min}$. The [motion calculation](verify_phase_energy.py) uses the same rational upper sums and angular surplus as PhaseGrid at cost intervals of length $.10$ starting at $-3.07$. Here the time-centering angle is charged separately in (12). The driver adds $12/2048$ to the shared rate bound. On a slope cell $[a,z]$ enlarged at its upper end it uses $D_0(a),Z_0(a),J_0(a)$ and $U(1-a^2/\rho_0^2)_++zD_0(a)$ in (11).

The trigonometric weights of PhaseGrid provide upper bounds on $A_k$ and $D_k$. To bound $B_k$ from above the driver also uses a lower bound on $\sin(\pi t)$ given by twelve terms of the alternating sine series at $3.14159\min(t,1-t)$. The value is rounded down to ten decimal places. The difference $A_k-B_k$ is bounded above by the smaller of the two upper bounds on $A_k,2tD_k$. These pointwise bounds suffice both for (9) and for the rounded weights of the orbit computation.

### Integer ranges

The ranges for the kernel calculation in PhaseGrid still apply with the following changes. The largest modulus is below $2^{24}$ and the product of the first twelve odd primes remains larger. Products modulo a prime power fit below $2^{48}$ and $40m<2^{32}$. In the projection there can be 680 time columns, but the raw detunings are still below $1300\cdot16^2$ and the enlarged slopes are below five. The column sum over both signs is below $2^{28}$ at scale $2^{25}$. The rounded ratio multiplier is below 11 because $r/\sqrt{g(j,r)}\le\sqrt{119}$ before rounding. The product before dividing by $300000$ is at most $680\cdot2^{28}\cdot11\cdot300000<2^{64}$. For each odd part there are at most $n/r$ terms. Thus after the ratio maximum the sum over odd parts is at most $n(2^{28}+1000)$, allowing rounding. With $n(p+1)/16<765$ the next upward rounding fits below $2^{42}$. Multiplying by a million is safe and the final conversion to 32 bits is checked. The sharper calculation has $P>8$ and uses the smaller column count of PhaseGrid.

In the discounted test $\lfloor\sqrt b\rfloor<4096$, $P<40$. The sums and node matrices retain the bounds of OrbitAverages since the mesh and the list of spatial frequencies are unchanged. Products by $b$ in the signed shifts use 64 bits. For (4) the logarithm routine sees a numerator below $50000\cdot4096^2+10^6<2^{42}$. The other products of the transfer test fit in 64 bits by $C_0\le34$ and the price and shift caps of BandEntrance. The integer square roots in the kernel calculation check their defining inequalities after a floating-point estimate.

### Results

For $bf<2^{24}$ the scan counts $4\,194\,304$ moduli, of which $1\,609\,283$ have $P\ge40$. Of the remaining $2\,585\,021$, the direct discounted estimate proves (4) for $2\,119\,236$ and the signed shifts for $388\,642$. The joint kernel calculation covers all $77\,143$ others.

Here are the upper bounds in millionths for $K$ before the separate time-centering angle. The grouped calculation needs only the occupied bands from 9 through 32.
$$
 \begin{array}{c|rrrr}
   & [1,6)&[6,14)&[14,26)&[26,40)\\\hline
   \text{projection}&41152413&40661095&41316060&41294445\\
   \text{grouped}&\text{empty}&26877160&24681565&21085427
 \end{array}
$$
The largest upper bounds for $d,d_s$ are $.01359,.9574$ and $.01225,.5887$ respectively. The original mean test in (6) passes on all seven nonempty intervals. This proves (5) on every case requiring the four kernels. Together with the discounted tests and Section 1 this proves the theorem. $\square$
