# Meeting in every integer base from $2^{42}$

**Status.** Hand proof candidate with scalar certificates. The estimates are uniform in all cycles and in the initial rotation of a cycle. The proof has not been formalized in Lean.

**Theorem.** Let $b\ge2^{42}$ be any integer, $b-1=D=2^\alpha m$ with $m$ odd. Fix an integer $e\ge0$. On $x\ge0$, $x+e>0$, let $T_e(x)=x+s_b(x)+e$. Then
$$
  \boxed{\quad
      \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
            \quad\Longleftrightarrow\quad
      \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
      \quad}                                                       \tag{1}
$$

Use [TransportComparison](TransportComparison.md) at $b\ge2^{48}$. We treat $2^{42}\le b<2^{48}$. For a nonzero label use the stable negative lift and write $P=b/\ell$ for its inverse relative period. At $P\ge2^{20}$ use [ShortProfiles](ShortProfiles.md). We extend the same argument down to $P=2^{14}$ in Section 2. Below this point we use the comparison with cost transport. Its last velocity drop comes from the area of a returning path.

## 1. Cycle averages

Use $f_0$, the thresholds $p_j,q_j$ of the rotations, $d_j=1+p_j-q_j$, and $\Lambda$ as in [RotationIteration](../comparison/RotationIteration.md), always at the actual measure. Write $\lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\}$ for the phase fractions $\alpha_i$. For all $s>0$ we have
$$
       |f_0(z)-(1/2-z)|\le s/2+2.28P/(\pi^2 s\sqrt b).               \tag{2}
$$
This is [CentralComparison, (3)](CentralComparison.md) with one refinement. In the spatial Fourier expansion the sum needed is $\sum_{k\ge1}\sqrt{\gcd(k,m')}/k^2$ at the reduced denominator $m'$. It is odd, so we may replace the gcd by the odd part of $k$, giving $(4/3)(1-2^{-3/2})\zeta(3/2)<2.28$. Use the first hundred terms and the integral of the tail for this last bound.

The [certificate](verify_tapered_comparison.py) gives the following upper bounds $\delta$ for (2) by taking $s=\delta$:
$$
 \begin{array}{c|rrrrrrr}
           P\le & 2^{10}&2^{13}&2^{14}&2^{15}&2^{17}&2^{18}&2^{19}\\
       \delta   &0.016&0.044&0.062&0.088&0.175&0.243&0.341 .
 \end{array}                                                       \tag{3}
$$
In particular $\lambda+q_1-1\ge0.375-\delta$ since $q_1\ge7/8$. For the first three columns we have the stronger lower bounds $0.42,0.37,0.33$, respectively. Indeed $p_1\ge0.08-\delta$ since the reciprocal-time integral beginning there is at least $\log(1.58/0.58)>1$. Hence $1-q_1\le1/2-\log(1.58/(1+\delta))$ by the negative-half integral as in [SlopeAverage, Section 2](../comparison/SlopeAverage.md).

## 2. Extending the profile comparison

Here $2^{14}\le P<2^{20}$. Use Section 1 of ShortProfiles with $B_0=2^{42}$, the following orders $J$, $r=15/2^p$ and weight exponents $u$. Each row covers the whole range in the first column. Write $\omega_0$ for a lower bound on $\lambda+q_1-1$.
$$
 \begin{array}{c|r|c|c|r}
        &p&J&\omega_0&u\\\hline
      2^{14}\le P<2^{15}&14&6&0.287&110\\
      2^{15}\le P<2^{17}&15&6&0.2&155\\
      2^{17}\le P<2^{18}&17&6&0.132&230\\
      2^{18}\le P<2^{19}&18&6&0.034&825\\
      2^{19}\le P<2^{20},\ d_1>0.04&19&6&0.04&720\\
      2^{19}\le P<2^{20},\ d_1\le0.04&19&5&1/96&2650
 \end{array}                                                       \tag{4}
$$
Use (3) for the first four bounds and (2) of TransportComparison for the last two, in its form with $q_1-1$ for $\Lambda$. Compute the widths with [DigitProfile, Sections 4–6](../comparison/DigitProfile.md). The repeated two-hit test and the condition $\omega_0>J(r+2621/B_0)$ hold throughout. Keep the same $\eta$ and the costs (4) of ShortProfiles.

We give the one change to the launch in that proof. Its global adverse error $g$ in the lowest units now satisfies
$$
       g<\frac{r-2/D}{2+r-2/D},\qquad
                    \frac{1}{4P}+\frac{200}b<
                               \frac{r-2/D}{4(2+r-2/D)} .          \tag{5}
$$
From the end of the first lowest period onwards the first bound suffices. Indeed the proof of (13) of DigitProfile gives this larger lower height there. The first prefix has the full gain on its endpoint and the next prefixes have at least two lower strips. Apply the minimum principle between them.

During that first period the exact count protects the first quarter as before. For the rest compare directly to the level-one reference at $p_1-(r-2/D)$ from zero. Its height is at most the local time and it gains at least the right side of the second inequality of (5) from the first quarter onwards. Use (8)–(9) of [TransportCost](../comparison/TransportCost.md) with $s=3/P$, $V=3$. To justify the single-strip calculation, write $X,Y$ now in lowest units. On the adverse interval
$$
         100/b\le Y-X\le100/b+2(1/(4P)+80/b)
$$
all chosen inputs are below the first spatial unit since $Y\le1$ and the adjustment is at most $9/b$. Until a possible negative output the inputs are nonnegative. The bottom cost $(\delta_-+t-X)/D$ in these units is at most $p_1-r-\eta$ by (4) of ShortProfiles and $a_J\le p_1$. Use the reference argument minus $s$ in (8) there. The displacement error on this interval is at most $1/(4P)+80/b$ by the accounting of [ProfileTransfer, Section 2](../comparison/ProfileTransfer.md). The initial clock omission is below $100/b$ and $\eta$ covers the argument allowance and the gap. Thus the adverse gap is at most $1/(4P)+180/b$. Equation (5) excludes a negative output. The global comparison to the full profile holds from the beginning as well, so needs no restart at the end of this first period.

All other comparisons of ShortProfiles only use $g<0.001$ and its negligible size in the top units. In particular (6)–(7) there hold unchanged. The same higher carries, last pivot and graph argument apply. The certificate tests the final width with
$$
 u\left(w_J+r+2\eta+29/b+1/P\right)<0.475
$$
and tests the first weight inequality with $2^{48}$ as upper endpoint, using (3) of ShortProfiles with (4) here. This proves (1) in the indicated range.

## 3. The two costs for longer cycles

Now $P<2^{14}$. Let $g_*$ be the minimum of the first fast coefficients on the rotation orbits. We have
$$
     g_*/b+\Lambda>
       \begin{cases}0.36 & P<2^{13},\\ 0.328 & 2^{13}\le P<2^{14}.\end{cases} \tag{6}
$$
For $P\ge2^{10}$ use the full-cycle argument of Section 5 of ShortProfiles and (3) here. For $P<2^{10}$ use the fixed-translate estimate of SlopeAverage, Section 3, valid also here. Its constant $112$ still applies since $1+\log b<40$. At $T=\lfloor b/400\rfloor$ the loss per input including translate motion is at most $1/2500+112\cdot401/\sqrt b+6/400<0.038$. Use the trial parameter $\lambda-0.038$ and spatial weight loss less than $2T/b$. This proves (6).

Choose the last order $k=5$ when $d_4\le0.00025$, and $k=6$ otherwise. Put
$$
       p=p_{k-1},\quad q=q_{k-1},\quad d=d_{k-1},\quad \tau=0.00025 .
$$
The parameters for TransportComparison are
$$
 \begin{array}{c|c|c|c}
       & \varepsilon&\eta_2\text{ at most}&u\\\hline
        P<2^{13},\ b<2^{44}&0.00295&0.00250&76\\
                       \text{otherwise}&0.00225&0.00155&92 .
 \end{array}                                                       \tag{7}
$$
Use the usual $\delta_-=\lfloor b(q-1-\varepsilon)\rfloor$, $\delta_+=\lceil b(p+\varepsilon)\rceil$, $C=1-\delta_-$ and the two comparisons of Section 2 of TransportComparison.

We first verify $d\le0.00025$ also when $k=6$. In [GeometricThreshold](../comparison/GeometricThreshold.md) use $L\ge7/16$, $U\le9/16$ from (3), giving contraction factor at most $9/32$. In [CentralCosts, (2)](../comparison/CentralCosts.md) we may start at $1/(7/4+x)$ for the lower bound on the descent integrand since $1+q_i-L\le7/4$, and keep the improved contraction also on later steps. Use initial width $13/72$. This gives
$$
 \begin{gathered}
     d_2\le(9/32)(13/72),\quad d_3<0.0143,\quad
                 d_4<0.00212,\quad d_5<0.000126,\\
      -f_2(q_2+d_2+0.004)\le1/2,\qquad
                 -f_3(q_3+d_3+0.004)\le1/5 .                       \tag{8}
 \end{gathered}
$$
These bounds and (6) give the two weight inequalities by TransportComparison, Section 2. Use $2^{44}$ in the first row, $2^{48}$ in the second, $N\le3\cdot48^2$ throughout, and $e^{-75}<0.001$ for the last strict comparison. The other bounds of [WiderGap](WiderGap.md) are unchanged since $p\le1/6$, $q\ge7/8$, $d+\varepsilon\le0.0032$. It remains to prove the two integer comparisons.

## 4. A drop controlled by two consecutive widths

Here is a general observation about the limiting rotations, applicable whenever $\lambda+\Lambda>0$. If $d_j>0$ and $w=d_{j+1}$, then
$$
         f_j(x)\ge w/d_j\quad(x<p_{j+1}),\qquad
     -f_{j,-}(x)\ge w/d_j\quad(x>p_{j+1}+1).                        \tag{9}
$$
Indeed put $p'=p_{j+1}$, $X=p_j-p'$, $Y=1+p'-q_j$, so $X+Y=d_j$. The reciprocal-time integral at $p'$ equals one because $f_{j,-}(p')<1$. Thus
$$
             w=\int_{p'}^{p_j}\frac{f_j}{1-f_j}
                        =\int_{q_j}^{p'+1}\frac{-f_j}{1-f_j}.
$$
For $w>0$ the first magnitude in (9) is at least $w/(X+w)$ by monotonicity, and the second at least $w/(Y-w)$. We have $w<Y$. This proves (9), with the zero case immediate by the sign thresholds.

We use the drop $f_j(x)-f_{j,-}(x+1+s)$ for $s>0$. If the velocities have opposite weak signs, (9) supplies the lower bound $w/d_j$. Another bound is the smaller sign magnitude at distance $d_j/2$ from the respective endpoints $p_j,q_j$, by considering $x\le p_j-d_j/2$ and its complement. We use the latter with [VelocityBounds](../comparison/VelocityBounds.md) and [PeriodBarrier, (2)](../comparison/PeriodBarrier.md). In fact
$$
                        d_1>0.07,\qquad d_2>2^{-10}.
$$
The first bound follows by integrating the negative part on $[9/16,1]$, giving at least $7/16-\log(1+7/16)>0.07$. For the second use the area identity above at $j=1$. Either $X$ or $Y$ is at least $d_1/2$. On its outer half, away from the corresponding threshold $p_1$ or $q_1$, the magnitude is at least $1/16$ by the radius $2^{-6}$ in VelocityBounds. The integrand giving the area is therefore at least $1/17$ there.

We obtain the following reciprocal upper bounds $K$ on the inverse drop, with the central restriction of Section 3 of TransportComparison at $j=k-3$:
$$
  \begin{array}{c|rrr}
        & j=1& j=2& j=3\\\hline
       k=5&20&200&\\
       k=6&20&80&64
  \end{array}                                                       \tag{10}
$$
For opposite signs use radius $2^{-5}$ at $j=1$ and $2^{-11}$ at $j=2$ if $k=5$. At $k=6$, $d_4>0.00025$ so $d_4/d_3>1/64$ and $d_3/d_2>1/80$ by (8) and the contraction. This is the reason for selecting the last order by $d_4$.

For same signs at a central comparison, the two positive velocities have drop at least $\min(1,\lambda+\Lambda-0.004)$ as in CentralCosts. For two negative velocities use (8) and the directed bounds at $15/8$ of CentralCosts, which exceed $1/2$ at index two and $3/8$ at index three. At index two we use the actual lower bound $0.57142857$ from that calculation.

It remains to check the two unrestricted indices for same signs. From [DirectionalDrop, (1)](../comparison/DirectionalDrop.md), $-x\le f_1(x)\le f_{1,-}(x)\le1-x$. At index one this and GeometricThreshold give drop at least $7/16$ for either common sign. For the positive case use $f_{1,-}(x+1+s)\le U-x-1-s$ when positive. For the negative case use $f_1(x)\ge L-x$ when negative.

At index two with both positive, $x<-5/6$. A path at $x$ using $f_1$ is nondecreasing, with asymptotic speed at least $\rho=\max(1,-x-1/2)$ and instantaneous speed at most $V=2-x$, as in DirectionalDrop. Its average fractional height is at least $\rho/(2V)$ in the lower limit. Indeed on each unit traversal integrate the fractional height against the directed differential, getting $1/2$, and divide by the upper speed bound. The inequality $f_1(z)\ge-z$ then gives
$$
                  f_2(x)\ge -x-1/2+\rho/(2V) .
$$
Here $\rho/(2V)\ge1/7$. Compare with the positive upper bound $U-x-1-s$.

With both negative use the nonincreasing path at $y=x+1+s>15/8$. Its magnitude is at least $\rho=\max(1/2,y-3/2)$ asymptotically and at most $V=y+1$ instantaneously. Integrate the distance to the next integer above on every descent, taking zero at an integer. The upper bound $f_{1,-}(z)\le1-z$ gives
$$
                 f_{2,-}(y)\le 3/2-y-\rho/(2V),\qquad
                            \rho/(2V)\ge1/12 .
$$
Both arguments pass to the indicated one-sided limits. Use $f_2(x)\ge L-x$. Thus the same-sign drops at this index exceed $1/12-1/16>1/80$ or have the stronger positive bound. This proves (10).

## 5. Integer transfer on the longer cycles

We give the remaining details of the application of Sections 3–6 of TransportComparison. Use its preceding-order domains, with $|A|\le1.19+1.01(k-1-j)$ at unrestricted orders and $p-0.003\le A\le p+1+0.003$ at the last one.

If $P<2^{13}$ apply [TaperedAverage, (9)](../comparison/TaperedAverage.md), whose hypothesis follows from (3). Otherwise use $12/P+20000/b$ from TransportCost, Section 4. This gives the shift in (7) and the common displacement allowance $1.003$. In the later steps use $1.003$ in place of $1.001$ throughout. In particular the grouped displacement error in (6) of TransportCost is bounded by $(1.006V/h+1000)/b$, since $1.003\cdot1250/1249<1.006$.

Use (10) at input index $j-2$ of each step. Keep $V=3.2+1.01(k-1-j)$, $h=3\theta$ and shift increment $6.02\theta+20/b$ from TransportComparison. Take the following $\theta$ in millionths:
$$
       \begin{array}{c|rrr}
         &j=3&j=4&j=5\\\hline
        k=5&6&14&\\
        k=6&8&12&8
       \end{array}
$$
The test (7) of TransportCost now holds directly, since (10) is valid at every positive separation. The central arguments are within $[p-1-0.004,p+1+0.004]$. For the negative line at a signed start use $A=-0.55,\theta=1/4096$ and the original global bound $1/28000$. This proves the required period assertions with
$$
         \eta_*<\eta_2+0.00017,\qquad
         \eta_*+\tau<\varepsilon,\qquad
         \eta_*+0.00009+\tau/4<\varepsilon .                        \tag{11}
$$

For the single-period bounds and ascent of Section 4 of TransportComparison, use the velocities at radius $2^{-15}\le\tau/8$ from VelocityBounds and $L_0=6200$. Use (8) for the widths and the displacement allowance $1.003$ above. The certificate verifies (9) and (12) of TransportComparison including the two stages, up to initial height $0.001$ and from there through one. In particular $G=\tau/(32L_0)$ and $150/b<G/16$. Every comparison has the required slack by (11).

For the initial passage change only the order-two calculation and the widths of its protective intervals. At order two use the inverse-time reference at $p_1-\varepsilon/3$. If $P<2^{13}$ the first column of TaperedAverage gives $s=1/2000+2/b$ and $E_2=335/\sqrt b+200/b$. Otherwise use $3/P$ and $1/(4P)+200/b$. Thus
$$
          s<0.000501,\quad E_2<0.00016,\quad
       E_2+70/b<\varepsilon/10,\quad
       \varepsilon/7-E_2-70/b>\max(E_2+70/b,\varepsilon/32).
$$
On the adverse strip up to $\varepsilon/10$ the same argument comparison applies since $\tau/8+\varepsilon/10+s<2\varepsilon/3$. The end gain of the reference is greater than $\varepsilon/7$. Its speed through the first quarter is at least $7/16-1/6-1/4=1/48$ by (3). By concavity this protects the whole part from the first quarter on. The one-digit argument again protects the first quarter itself.

Use widths $\xi_2=5\cdot10^{-6}$ and $\xi_j=(65+5(j-3))10^{-6}$ for $3\le j\le k$. During a possible fall through the protective interval of order two, keep the full unwrapped count (3) of TransportCost on the whole interval. The original clock here is below $b^2$, so its signed one-digit sum agrees with its ordinary digit sum. The relevant input floor is zero. The combined argument before adding the phase is at most
$$
                     1/6+0.00009+\tau/16+6/b<0.2 .
$$
Use that fixed upper argument through all intervening time seams. For any list of $T$ consecutive phases
$$
        \sum_i(\epsilon_i-\lfloor0.2+\alpha_i\rfloor)
                   \ge T f_0(0.2+1/2500)-112\sqrt b-1 .
$$
This is the fixed-translate proof in SlopeAverage, Section 3 with the other spatial sign and the telescoping term. It uses only $1+\log b<40$. The velocity is positive by (3). The total loss after the count conversion is at most $112/\sqrt b+200/b<54\cdot10^{-6}$, smaller than $\xi_3-\xi_2$ even with the two edge steps. All higher protective comparisons use the same constant-cost groups as TransportComparison, by (11) and $\xi_j<0.00009$. The two incomplete end periods and edge steps cost at most $322/b<5\cdot10^{-6}$. This excludes every early negative output.

Finally the two returns of Section 6 of TransportComparison use the same arguments shifted by $\pm\tau/4$ and the same radii in (11). The signed start and the recovery from an arbitrary higher carry require only the single-period and time bounds already checked, including $16(\tau/32)^{-1}b^2+1<(G/16)b^{k-1}$. The width $d$ is now at most $0.00025$. Thus the ordinary lower comparison has common early exit and the upper comparison has a linear peak bound. As in Section 3, WiderGap proves meeting on this label.

All possibilities for $P$ have now been covered. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for zero, and reduce $T_e(x)+e$ modulo $m$ for necessity. This completes (1). $\square$

The [checks](verify_tapered_comparison.py) use only inequalities over the listed parameter ranges. The last choice of order on a long cycle is a dichotomy on $d_4$. The value of $d_4$ need not be computed for any individual cycle.
