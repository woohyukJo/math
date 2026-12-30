# Shifting the clock in the digital river comparison

**Status.** Hand proof candidate with scalar certificates. The argument has not been formalized in Lean. Its estimates cover real parameter intervals without enumerating the individual cycles at any base.

**Theorem.** For every integer $b\ge2^{34}$ write $D=b-1=2^\alpha m$ with $m$ odd. For fixed integer $e\ge0$ put $T_e(x)=x+s_b(x)+e$ on the nonnegative integers satisfying $x+e>0$. Then
$$
        \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
                 \qquad}                                          \tag{1}
$$

Apply [LogarithmicDepth](LogarithmicDepth.md) for $b\ge2^{36}$. This note covers $2^{34}\le b<2^{36}$. In the comparison to a reference trajectory we change the origin of the periodic clock by a small amount. On a short part of each period the two clock digits then differ by nearly one, supplying the velocity gain needed to pay for that period. We also use the area of the penultimate return to bound the number of periods needed for the last passage.

## 1. Cost intervals

Fix a nonzero label. Use the stable lift of its negative, $P=b/\ell$ for inverse relative period, $f_0$ for the initial velocity, $p_j,q_j,d_j=1+p_j-q_j,\Lambda$ of [RotationIteration](../comparison/RotationIteration.md), and $\lambda=1-\sup_z\operatorname{avg}\{z+\alpha_i\}$ for the phase fractions. Let $c=\min c_i$ and $g_*=\min g_i$ be the least of the exact finite-peak thresholds and the least of the first fast coefficients. For a common early coefficient $C$ set $\Delta=C-c$.

As in Section 1 of OrbitComparison it suffices to prove the ordinary common early exit and upper peak bound, the size conditions of [OrbitWidth](OrbitWidth.md), and
$$
  1+b/u<\exp(u(g_*-C)/b),\qquad
  u(\Delta+N+3)/b<0.69,\qquad (\Delta+N+3)/b<0.02 .                 \tag{2}
$$
Use $N\le3\cdot36^2$ from CircularReturns and $u\ge52$. These give the two strict weight requirements at $\exp(-u/b)$, since $\exp(0.69)+0.001<2$. All bounds in (2) are verified in the [certificate](verify_shifted_comparison.py). The choices below have $C\le\lceil b/3\rceil$ and upper cost $\delta_+/b<0.174$, so $c\ge2-\delta_+$ gives $c+D-1\ge\lceil b/2\rceil+8$ and $\max g_i-c<0.68b$ by FastLines.

Use (2) of [TaperedComparison](TaperedComparison.md) with the listed error itself for the smoothing width. The following bounds hold on $|f_0(z)-(1/2-z)|$:
$$
 \begin{array}{c|rrrrrrrrrr}
 P\le&256&400&525&620&700&1024&1536&4096&16384&32768\\\hline
 10^3\delta&31&38&44&47&50&61&75&125&245&341 .
 \end{array}                                                       \tag{3}
$$

## 2. The profile on short cycles

Assume $P\ge1024$. Use the profile argument of Section 2 of OrbitComparison with lower bound $B_0=2^{34}$. For a row with lower endpoint $P_0$, use $r=0.9/P_0+0.00004$ and $\eta=4.06/P+600/b$. The other choices are
$$
 \begin{array}{c|ccc}
      &J&\omega_0&u\\\hline
 1024\le P<1536&6&0.30&74\\
 1536\le P<4096&6&0.25&95\\
 4096\le P<16384&6&0.13&180\\
 16384\le P<32768&6&0.034&610\\
 P\ge32768,\ d_1>0.04&6&0.04&520\\
 P\ge32768,\ d_1\le0.04&5&1/72&1500
 \end{array}                                                       \tag{4}
$$
For the lower bounds $\lambda+q_1-1\ge\omega_0$ use $0.375-\delta$ in the first four rows and the proof of [TransportComparison, (2)](TransportComparison.md) in the remaining two.

We specify the scalar checks for this application. In [DigitProfile](../comparison/DigitProfile.md) start at width $13/72$ for $J=6$ or $0.04$ for $J=5$. The two-hit tests work at $r-2/D$, $J(r+2621/B_0)<\omega_0$ and $(J-1)(r+2621/B_0)<0.005$. The global adverse error $g=1/(4P)+3/P^2+433/b$ of OrbitComparison satisfies $g<(r-2/D)/(2+r-2/D)$. In its direct first period take $\beta=r+1.3/P$ again. We have $\beta<0.003$, the charge $1/(4P)+200/b<\beta/(4(2+\beta))$, and the argument and gap still fit in $\eta$. The remaining passages and arbitrarily high carries follow at the same orders, since $16b^3+1<4b^{J-1}$ and $(100(J+1)+5)b<b^J/4$. The same full-period graph estimate costs less than $9/P+1280/b$. Thus (2) follows by the two bounds at the end of Section 2 of OrbitComparison, with 36 in place of 38 in the upper exponent and in the bound on $N$.

## 3. The cost and velocity on long cycles

Assume $P<1024$. We have
$$
                g_*/b+\Lambda>
             \begin{cases}
               0.401&P<700,\\
               0.38&700\le P<1024.
             \end{cases}                                          \tag{5}
$$
Indeed by the translation comparison with uniform phases in [VariationComparison, Section 1](VariationComparison.md), $\lambda+\Lambda>0.5163-2\delta$. For $P<256$ use the triangular estimate of [SlidingAverage, Section 3](../comparison/SlidingAverage.md) at $L=\lfloor b/500\rfloor$. Its loss from smoothing, discrepancy and motion is below $0.001+2.5\cdot501/\sqrt b+5b/(500D)<0.021$. The spatial weight costs below $0.001$ since its allowance divided by $b$ is at most $1/1500+50/b$. From $P=256$ on, use the upper endpoint for $\delta$ and the lower endpoint for $P$ in the graph loss $9/P+1280/b$ on every interval of (3) through 1024.

Take $k=5$ if $d_4\le0.0005$, otherwise $k=6$. Then $p=p_{k-1}$, $q=q_{k-1}$, $d=d_{k-1}$ satisfy $d\le0.0005$ by (8) of TaperedComparison, applicable because $\delta\le0.061<1/16$. The two costs are
$$
    \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\qquad
    \delta_+=\lceil b(p+\varepsilon)\rceil,\qquad C=1-\delta_- .
$$
Use $\tau=0.00048$ and the following allowances:
$$
  \begin{array}{l|ccc}
       &\varepsilon&\eta_2&u\\\hline
   P<700,\ b<2^{35}&0.00635&0.00525&52\\
   P<700,\ b\ge2^{35}&0.00530&0.00420&56\\
   700\le P<1024&0.00575&0.00453&57 .
  \end{array}                                                      \tag{6}
$$
Use (5) minus $d+\varepsilon+2/b$ to bound $(g_*-C)/b$ from below, and $d+2\varepsilon+(3\cdot36^2+4)/b$ to bound $(\Delta+N+3)/b$ from above. Use $2^{35}$ for $b$ on the left of (2) in the first row and $2^{36}$ in the other two. Thus it remains to prove the two comparisons.

## 4. Shifting the reference periods

The level-two estimate at the shifts $\eta_2$ in (6) follows from [DoubleAverage](../comparison/DoubleAverage.md) and (3). Its allowance is $1.01$ in the period displacement. Keep the domains in Section 3 of TransportComparison, with $|A|\le1.19+1.01(k-1-j)$ for unrestricted costs at order $j$ and $p-0.003\le A\le p+1+0.003$ at $j=k-1$. The additional lower case at $A=-0.55$ will be treated separately.

In Section 3 of [ShiftedSeams](../comparison/ShiftedSeams.md), set $\theta=1/b$ and $V=3.2+1.01(k-1-j)$. Use the following $(K,10^6 h)$ at step $j$:
$$
     \begin{array}{c|rrr}
           &j=3&j=4&j=5\\\hline
          k=5&(16,65)&(155,171)&\\
          k=6&(16,73)&(35,94)&(30,76).
     \end{array}
$$
These reciprocal drops follow from OrbitComparison, Section 4, with one modification for the unrestricted second drop. The two-negative case at index two in Section 4 of TaperedComparison has $\rho\ge\max(0.57,y-3/2)$ by the directed lower bound there at $15/8$. Since $V=y+1$ in that calculation, we have $\rho/(2V)\ge0.57/(2\cdot3.07)$. Subtracting $0.062$ leaves more than $1/35$. The other bounds there use (8) of TaperedComparison, the cutoff $d_4>0.0005$ when $k=6$, and the sign speeds at radii $2^{-5},2^{-11}$ just as in OrbitComparison. In particular the central cases require only $[p-1-0.004,p+1+0.004]$.

Use $R=(1.011V/h+2000)/b$, $\rho_*=K R$ for the time shift in that step and
$$
             \eta_j=\eta_{j-1}+h+\rho_*+R+3050/b .
$$
The sum of the increments is below $0.0005$, with $\rho_*+\theta<0.001$. Thus the arguments and preceding cost domains suffice. For the lower line at $A=-0.55$ use $V=3.2$, $\theta=2^{-30}$, $K=28000$ and $h=0.04$. Then $\rho_*+\theta<0.01$ and the new shift allowance including $\theta$ is below $0.25$. We obtain the period bounds, and for the ordinary shifts
$$
       \eta_*+\tau<\varepsilon,\qquad
            \eta_*+0.00007+\tau/4<\varepsilon,\qquad
                         \eta_*=\eta_{k-1}.                         \tag{7}
$$

## 5. Improving the gain before a whole strip is crossed

We use one more consequence of the area comparison (9) of TaperedComparison. Suppose $d_i>0$, let $\kappa=d_{i+1}/d_i$, and put $p'=p_{i+1}$. In the proof of [VelocityBounds, Section 1](../comparison/VelocityBounds.md), the one-period increase on either side at index $i+1$ may be taken to be at least
$$
                \frac{\kappa}{1+\kappa}\min(u,1-2^{-i}).           \tag{8}
$$
Here $i\ge1$ and $u$ is the current distance coordinate used in that proof, with the individual endpoints as in [PeriodBarrier, Section 1](../comparison/PeriodBarrier.md). Indeed for $0<x<1-2^{-i}$ the area bound gives $f_i(p'-x)\ge\kappa$ and $-f_{i,-}(p'+1+x)\ge\kappa$. On the positive side integrate the difference of the reciprocal velocities at $p'-x$ and $p'+1-x$ in the argument equation. The second is at most one since $p'+1-x\ge p_i$. The excess over one in the full integral is at least $\kappa\min(u,1-2^{-i})$, with the infinite case allowed. Converting this integral to gain proves (8). On the negative side the reciprocal velocity at $p'+x$ is at least one since $p'+x\le q_i$ and the one at $p'+1+x$ is at most $1/(1+\kappa)$. Integration gives (8) directly.

At $k=6$ the fourth sign speed at radius $2^{-15}$ is therefore at least $1/360$. Indeed $\kappa=d_4/d_3>1/30$ by (8) of TaperedComparison. Use increase $\min(u,7/8)/32$. From $u\ge2^{-15}$ at most 340 full steps bring the coordinate to $7/8$ and sixteen more to $1+2^{-15}$, including extra room for the two preparations within the 360. At the other indices keep the original certified rates at radius $2^{-15}\le\tau/8$. For $3\le j\le k$ write $v_j$ for the rate at index $j-2$ rounded down by rounding its reciprocal up as in TransportComparison, with $v_6=1/360$ when present. We have $v_j\ge1/1340$.

## 6. The full ascent and the returns

Use the implementation of Section 4 of VariationComparison with the following details. At order two take the reference at $p_1-\varepsilon/2$. By DoubleAverage the argument allowance is $s=0.0016+10/b$ and the error $E_2$ is $162/\sqrt b$ on the first two rows of (6) and $0.000365$ on the last. We have
$$
        s+E_2+70/b+0.00001+\tau/8<\varepsilon/2,\qquad
     \varepsilon/(4+\varepsilon)-E_2-70/b>\varepsilon/32 .
$$
Use a comparison gap up to $E_2+70/b+0.00001$ in each period. The first quarter of every needed period is protected by the count as in [ShortProfiles, Section 3](ShortProfiles.md). On the initial period the count is nonnegative by hypothesis. On subsequent periods the entering height is at least $(\varepsilon/32)b^2$, which gives nonnegative count at the translated origin. The prefix addition still leaves $i+\delta<b/2$ on the local first quarter. From then on the reference has height at least $\varepsilon/(4+\varepsilon)$ by the unit shift of the reciprocal-time integrand, the first-quarter speed $1/48$ and concavity. Thus there is no negative output and each period gains at least $\varepsilon/32$ unless the intermediate target intervenes.

Use $\xi_2=5\cdot10^{-6}$ and $\xi_j=(55+3(j-3))10^{-6}$ for the protective widths, $3\le j\le k$. At order two the fixed upper argument $0.2$ of TaperedComparison is still available. On any consecutive list use the triangular convolution of [SlidingAverage, (4)](../comparison/SlidingAverage.md), with the sign of the phase reversed there and $L=\lceil16\sqrt b\rceil$. Specifically the lower bound on the mean of $\alpha_i-\lfloor0.2+\alpha_i\rfloor$ after weighting is at least
$$
                 f_0(0.201)-2.5/16\ge7/16-0.201-2.5/16>0 .
$$
The translation is fixed, so the only unweighting cost is at most $L/3$ on the full list. Including conversion and edge steps the loss is at most $16/(3\sqrt b)+223/b<0.00005$. At higher preceding orders $322/b<3\cdot10^{-6}$ and (7) supplies the same positive comparisons as before.

Put $G_j=v_j\tau/32$, $G=\tau/(32\cdot1340)$, $r_0=\tau/4$, $\rho=\tau/32$. In (10) of [TransportCost](../comparison/TransportCost.md) we may use
$$
           E_j=\frac{1.01(d_{j-2}+r_0)/(r_0-3/b)+64}{b}<G_j ,
                  \qquad 64/b<G_j/2 .                              \tag{9}
$$
Indeed $4(11+3)+3\cdot1.01<64$ covers all omitted blocks and the three end groups, exactly as in OrbitComparison. This allowance suffices for each shifted return argument and the positive reference at $p_{j-1}-r_0$. The initial omission for $j\ge3$ is below $70/b^2<G/16$.

Here we use the following acceleration at all $3\le j<k$. At an ordinary period starting at height $x$ choose
$$
                 r=\min(0.1,\max(r_0,x))
$$
and take the inverse-time reference at $p_{j-1}-r$. Its argument stays within the unrestricted preceding domain. Indeed $f_{j-2,-}(p_{j-1}-r)\le U-p_{j-1}+r<1$ with $U=1-\lambda$, and the argument is nondecreasing with Lipschitz constant at most three. The slack in (11) of TransportComparison is unchanged since $r-x\le r_0$. The error using the same group allowance $r_0$ is now at most $(r/r_0)E_j<v_j r/8$ by the nonzero length bound in (9). Substituting $0.1$ in place of $r_0$ in the numerator only also bounds the absolute error by $\tau/128$. Thus the adverse strip of width $\tau/64$ suffices even in the final part of this acceleration. The reference gains at least $v_jr/(2+v_jr)$ by integrating over the first half of the added argument interval as in Section 4 of TransportComparison. Hence even with the initial omission each period gains at least $v_j r/4$ unless the target is hit. At the beginning of the first period the speed is at least $v_j$ through $\tau/16$, and the height of the reference from that time on is at least $v_j r_0/4$ by concavity. This and the error give the required protection from $\tau/16$ onwards. For a first period beginning with $x\ge r_0$ one can instead use the initial height itself against the error. All subsequent periods are protected by the preceding net gain or the height $x$.

Reaching $r_0$ from zero costs at most $\lceil4/v_j\rceil$ periods. Each subsequent doubling of height up to $0.1$ costs at most this same number, and ten doublings suffice. Reaching one thereafter costs at most $\lceil40/v_j\rceil$ more periods. Thus the entire stage takes fewer than $150/v_j<b\tau/16$ periods. At order two use $32/\varepsilon+2<b\tau/16$. These bounds justify the prefixes and protective strips in the same induction as VariationComparison.

At the last order no acceleration is needed. For the periodic upper and reversed returns of [PeriodBarrier, Section 2](../comparison/PeriodBarrier.md) use (9). The proof still works with $E_k<G_k$ in place of $G_k/2$. In fact $E_k<\tau/512$, the argument slack obeys $\tau/8+\rho+2E_k+2r_0<\tau$, and the full surplus $\tau v_k/24$ exceeds $G_k$. As in TransportComparison stop provisionally at an adverse distance $2E_k$ when applying the local comparison.

On a signed start the two portions cost $64/b$ and $E_k$, and the height adjustment and omission each cost at most $G_k/16$. The certificate gives
$$
        3G_k(1-d-\rho)-64/b-G_k/8-E_k>G_k,\qquad
                   2/b<G_k,\qquad 2G_k<\tau/64 .
$$
On an ordinary start the first net gain likewise exceeds $G_k$. The translation by the period index divided by $b$ therefore covers the subsequent prefixes as in Section 4 of VariationComparison. The bound $16\rho^{-1}b^2+1<(G/16)b^{k-1}$ covers the large-entry recovery. Together with $(100k+5)b<\rho b^k/4$ this gives the remaining requirements for the higher carries and for the upper-floor induction.

This proves the common early exit and the upper peak bound at the stated costs. Equation (2) gives meeting by OrbitWidth. For zero use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md), and for necessity reduce $T_e(x)+e$ modulo $m$. This proves (1). $\square$
