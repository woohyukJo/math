# The two outer ranges of periods from base $2^{23}$

**Status.** Hand proof candidate with [rational checks](verify_outer_periods.py). We use [one-sided interpolation](../comparison/WeightedBand.md) for the longest periods and a direct comparison after a clock shift in the other range.

**Theorem.** For an integer $b\ge2^{23}$ put $b-1=2^\alpha m$ with $m$ odd. Let $T_e(x)=x+s_b(x)+e$ at any fixed integer $e\ge0$, and take integers $x,y\ge0$ with $x+e,y+e>0$. Let $\ell$ be the period of $x+e$ under doubling modulo $m$. If
$$
                       \ell\le b/40\qquad\text{or}\qquad\ell\ge b/3 ,
$$
then
$$
       T_e^i(x)=T_e^j(y)\text{ for some }i,j\ge0
           \quad\Longleftrightarrow\quad
       x+e\equiv2^k(y+e)\pmod m\text{ for some }k\ge0 .
$$

Necessity follows by reduction modulo $m$. Use [ThreeQuarters](ThreeQuarters.md) at $b\ge3\cdot2^{22}$. In the remaining range $B=2^{23}\le b<3\cdot2^{22}$, [ReducedDenominators](ReducedDenominators.md) covers every reduced denominator smaller than $D=b-1$ and [CoupledRange](CoupledRange.md) covers $P=b/\ell\ge48$. Thus it suffices to treat the full denominator, in particular $b$ even, and the following two ranges.

## 1. The weight and the common order

Use the order-five construction and notation of ThreeQuarters, Section 1. In [OrbitWeights](OrbitWeights.md) we may replace the upper bound on $\lambda_0$ by $1/250000$ if we require $\lambda_0 U\le.970$. Indeed take $q=250000$, $j=1700$, so the auxiliary parameter $t$ of Section 1 there is greater than 370, $\lambda t<.11$, $\lambda W<.16$ and $1/L_y+2y^k<1$. The remaining checks are the same with these numbers. In Section 4 use $.970$ in place of $.973$ and separate the two affine bounds at $\mu=.520$. The four strict differences exceed $.0022$.

Consequently apply (1)–(2) of ThreeQuarters with $\sigma=.970$ and 250000 in the first test. Take the radix intervals with endpoints $B/32$ times
$$
                         32,\ 33,\ 34,\ 36,\ 40,\ 44,\ 48 .
$$
Use $b_-,b_+$ for their lower and upper endpoints. We give the parameters for
$$
            (g_*-C)/b\ge G+\nu t,\quad U/b\le W+t,\qquad 0\le t\le t_* .
$$
In the entrance tests we may increase the upper bound $W$ to $.029$ whenever smaller.

## 2. The first two subgroup indices

Suppose $P\le3$. Use the field $f$ of WeightedBand and its velocity $Rf$, with displacement allowance $1.013$ and
$$
                  \eta_2=1/240+32.74/\sqrt b+260/b .
$$
Use $d=.0011$ for the uniform error of $f$. The affine bounds of [LayeredProfile, Section 1](../comparison/LayeredProfile.md) give
$$
 \begin{gathered}
 .077<p_1<.087,\qquad .118<d_1<.128,\qquad
          d_2<.0322,\quad q_2-1>.0163-d,\quad p_2<.033 .
 \end{gathered}
$$
Indeed $d_1$ is between $x-\log(1+x)$ at $x=.581-2d,.582+2d$, and $d_2\le d_1(1+2d)/4$. The [one-third drop](../comparison/FirstDrop.md) follows from the displayed hypotheses on $p_1,d_1$ and its general lemma.

Take three higher fractional parts with reduction $r=.000178$ at both returns and the final launch. With depth 20 and eight subdivisions the two-hit numerators for the first gain $\min(z,1/2)/5$ are 173 and 1467 at denominator $B$. They suffice at $r-2/D$ before $1/10$ in the next units. For the width estimate follow [UniformEntrance, Section 1](UniformEntrance.md) with this larger seed. The same speed bounds $1/3$ through $.05$ and $1/2$ through $.165$ hold at the first level. On the 24-cell grid use their minimum with $.54+x$ where applicable. After subtracting $45/B$ each time the sixth lower time iterate from one exceeds $.0322+.0322/4+23/B$. Thus the next descending speed is at most $1/6$ through the second width.

With $\epsilon=23/B$ and $y_i=1+a_{i+1}-Q_i$ this yields
$$
         w_2\le(y_1)_+/4+\epsilon,\qquad
                    w_3\le(y_2)_+/7+\epsilon .
$$
For $t=(w_3-2\epsilon)_+$ we get $t\le.0322/28$ and $Q_3\ge q_2-2r-2\epsilon+27t$. Indeed if $t>0$, $w_2\ge y_2\ge7t+7\epsilon$ and $y_1\ge4(w_2-\epsilon)$ give the two gains $21t$ and $6t$. This is the calculation of [InverseSeams, Section 3](../comparison/InverseSeams.md). The lower cost is positive and $w_3+20/b<.01$.

Use the reflected windows and transfer of ThreeQuarters, Section 2, with the same $h=2.72/\sqrt b$, $R_*,\rho,g_0$. Here $bh/3.62>2000$ and $1.013\cdot4000/3997<1.014$, sufficient for that choice of $R_*$. We have $\rho<.003,g_0<.001$ and may use
$$
                         \eta=1/240+38.17/\sqrt b+2860/b .
$$
By [JoinedWindows, (3)](../comparison/JoinedWindows.md) and the original mean bound $.0016$ of WeightedBand we have $g_*/b>.5-.0016-.0244$. Thus take
$$
  G=.5163-.0016-.0011-3r-.0244-\eta-100/B,\quad
     W=\max(.029,r+2\eta+1500/B),\quad \nu=27,\quad t_*=.0322/28 .
$$
Evaluate the tolerance at $b_-$.

## 3. Matching for $40\le P<48$

Use the rows $[40,41),[41,43),[43,48)$ and write $P_0,P_1$ for the endpoints. Keep the argument and constants of ThreeQuarters, Section 3, with the following changes. In the mean estimate of [CosetEnergy, (3)](../comparison/CosetEnergy.md) use $\Gamma_0=(P_1-1)/2896$, $\delta_0=2P_1/B$ and $h_0=\lfloor2896/(P_1-1)\rfloor$. Denote the resulting bound by $\delta$.

Keep $C_0=1.026$, $k=5$ and
$$
 \eta_2=.5/P_0+20/B,\quad e_c=1.34/P_0+1000/B,\quad
                             e_g=2.84/P_0+1000/B .
$$
The location inequalities and the two-radius test of CoupledRange hold on these three rows with the new mean bounds. The first gain $\min(z,1/2)/7$ at depth 20 requires two-hit numerators 231 and 1903. Use $r=.000228$. The same seed $.066$ and intercept $.85$ are valid, hence the four-cell width estimate of CoupledRange holds with $26/B$ for rounding and time losses.

In the transfer put
$$
 \begin{split}
 h&=.00122,\qquad R_*=(1.027\cdot 2/h+520)/b_- ,\\
 \rho&=5R_*,\quad g_0=R_*+801/b_-,\qquad
            \eta=\eta_2+h+B(\rho+g_0)/(B-1)+2/b_- .
 \end{split}
$$
We have $Bh/4>2500$, $1.026\cdot5000/4997<1.027$, $\rho<.003$ and $g_0<.001$. In [RewardShift](../comparison/RewardShift.md) use its full-period bound at $K=104$, $H=\lceil2\sqrt b\rceil$, estimating $\sqrt b$ below by 2896. The resulting loss is less than $.00447$ throughout. Take
$$
 \begin{split}
   G&=.5163-2\delta-e_c-.00447-\eta-3r-120/B,\\
   W&=\max(.029,r+2\eta+1500/B),\qquad \nu=52/3,\quad t_*=.066\cdot3/55 .
 \end{split}
$$

## 4. Conclusion

The three order-five profiles on each row are the upper return, the reversed return and the signed launch of CoupledRange, Section 4. Their cost, initial, shortened period and unbounded-order hypotheses hold by the checks above, with $505b<b^4/4$ and $16b^3+1<20b^3$. In particular the common early exit and lower peak estimates hold, and $d_++10<.18b$ gives the size bounds in OrbitWeights. All 24 entrance tests pass with $\sigma G/W-\log(1+b_+W/\sigma)>.1129$. This proves the theorem. $\square$

The remaining full-denominator range below the cutoff in ThreeQuarters is $3<P<40$. The estimates here make no inference about that range.
