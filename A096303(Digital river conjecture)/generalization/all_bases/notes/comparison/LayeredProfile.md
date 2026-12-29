# A four-digit profile above the first rotation

**Status.** Hand argument with [scalar and identity checks](verify_layered_profile.py). A single moving-cost comparison at order two suffices for the whole profile. The phase field at that order can be the centered field of [CenteredAverage](CenteredAverage.md), whose zero need not be $1/2$.

Let $2^{30}\le b<2^{34}$, $D=b-1$, $P=b/\ell<1200$ for a nonzero stable cycle of length $\ell$. Write $f=f_0$ for its original field when $P\ge576$, and take $f$ to be the **centered** field there when $P<576$. In both cases
$$
  |f(z)-(1/2-z)|\le\delta\le0.09,\qquad
  f(z+1)=f(z)-1,\qquad \int_0^1 f=0 .
$$
Here and below $\delta$ is a bound on the error of the original field as well. Write $f_1=Rf$, $f_2=Rf_1$ for [RotationIteration](RotationIteration.md), and $p_i,q_i,d_i=1+p_i-q_i$ for the corresponding thresholds and widths, with index zero for $f$. Set $L=1/2-\delta$, $U=1/2+\delta$.

## 1. A uniform start at the second sign interval

The operator $R$ preserves order and commutes with translations in the argument, by comparing at strictly separated costs and taking one-sided limits. By the uniform field computation in [UniformRotation, Sections 1 and 5](UniformRotation.md),
$$
 \begin{split}
   0.081-\delta<p_1<0.082+\delta,\qquad
   0.0314-\delta<p_2<0.031408+\delta,\qquad
             q_2-1>0.0163-\delta .
 \end{split}                                                       \tag{1}
$$
Here $p_1$ in the uniform case is $1/(\exp(1)-1)-1/2$. The inequalities and the exponential proof of [GeometricThreshold](GeometricThreshold.md) require only the order and the bounds $L-z\le f(z)\le U-z$ with the sign rule of RotationIteration. In particular $-(z-L)_+\le f_j(z)\le(U-z)_+$ for $j\ge1$. Also
$$
                   -z\le f_1(z)\le f_{1,-}(z)\le1-z                \tag{2}
$$
by the integral comparison of [DirectionalDrop, (1)](DirectionalDrop.md), using $\int_z^{z+1}f=-z$. The line of slope one gives $f_1(z)\ge1$ for $z<-0.59$, since $f(z)>1$ there.

Set $D_0(x)=x-\log(1+x)$. The descent area defining $d_1$ lies between $D_0(0.581-2\delta)$ and $D_0(0.582+2\delta)$. Indeed integrate the negative part of $f$ with magnitude $v$ contributing $v/(1+v)$ through $1+p_1$, using the two affine bounds. Consequently
$$
 \begin{gathered}
       0.063<d_1<0.196,\quad d_2<0.058,\qquad
       d_1<0.172,\quad d_2<0.049\quad\text{if }\delta\le0.061 .
 \end{gathered}                                                     \tag{3}
$$
The second widths use the contraction $(1+2\delta)/4$ of GeometricThreshold, Section 2. The two applications are valid since $p_0,q_0$ lie in $[L,U]$.

For $s=0.001,0.008,0.030$ the two sign magnitudes
$$
                    f_1(p_1-s),\qquad -f_{1,-}(q_1+s)
$$
are at least $1/25,1/20,1/16$, respectively, with the same bound on both signs at each $s$. To check this use [VelocityBounds, Section 1](VelocityBounds.md) at the individual endpoints as in [PeriodBarrier, Section 1](PeriodBarrier.md). Take the initial radius cap $1/5$. Indeed $p_1+1/5<L$, so the difference of the two reciprocal integrands one unit apart through this radius is at least $1/2$ by $f(x+1)=f(x)-1$, allowing the infinite case. The negative preparation uses $q_1+1/5<1+L$. Starting at $u=s$, iterate the gain $\min(u,1/5)/(2+\min(u,1/5))$ until reaching $1+s$, with two extra periods. The certificate rounds each gain down.

We need the two consequences
$$
 \boxed{\quad p_1-p_2>0.0012,\qquad
               f_1(x)-f_{1,-}(x+1+\theta)\ge1/16
                   \quad(x\in\mathbb R,\ \theta>0).\quad}          \tag{4}
$$
For the first suppose $X=p_1-p_2\le0.0012$. Then $Y=1+p_2-q_1=d_1-X>0.0618$. In the area identity at $p_2$,
$$
            \int_{p_2}^{p_1}\frac{f_1}{1-f_1}
                   =\int_{q_1}^{p_2+1}\frac{-f_1}{1-f_1},
$$
the left side is at most $0.65 X/0.35$ by $U-p_2<0.65$. The right side is at least $(Y-0.008)/21$ by the sign bound. This is impossible. For the second claim with opposite weak signs, at least one argument is beyond the corresponding sign endpoint by at least $0.030$ by (3). With both positive use (2) and the upper bound $U-z$ at the second argument. With both negative use $L-z$ at the first and (2) at the second. This proves (4).

## 2. Four remaining fractional parts

Use [DigitProfile](DigitProfile.md) with input **$f_1$** and $J=4$. Write $a_j,Y_j,w_j,Q_j$ for its return cost, returning height, rounded maximum and upper threshold. Start at $a_1=p_2,w_1=d_2,Q_1=q_2$. Use $B_0=2^{30}$, $E=2620/B_0$ and
$$
                 r=0.00056,\qquad R=b^3,\qquad A_0=a_4 .
$$
With $Z_4$ the positive unwrapped profile at $A_0-r$, we obtain
$$
 \begin{split}
       A_0-w_4&>0.0163-\delta-3(r+E+1/B_0),\qquad A_0<0.122,\\
       w_4&<0.00060\qquad (0.00040\ \text{if }\delta\le0.061),\\
       R Z_4(t/R)&>0.0000223\qquad (0.00065\le t\le R),\\
       Z_4(u)&\ge2/b\qquad (1/10\le u\le1).
 \end{split}                                                       \tag{5}
$$

Here are the modifications needed to the profile proof. The ordering, closure by smooth approximation, endpoint minimum and translations in Sections 1–3 there use only a nonincreasing field with the indicated growth bounds. Equation (2) above gives those bounds. The straight line is an upper comparison in the unwrapped equation at all our costs since $U-z<1$ there, using the positive-part bound when needed. At the first induction step we have $q_2-1>0.0163-\delta$. Throughout it suffices to keep the costs above $-0.08$ by the second inequality of DigitProfile, (10). The upper estimate $A_0\le p_2$ follows from (5) there. The sign cutoff used to protect a hit of an integer is now $p_1$, with $a_j\le p_2<p_1$.

In the first gain of that note use $\min(u,1/2)/25$. In fact $f_1(p_2-x)\ge1/25$ for $x>0$ by (4), whereas $f_1(p_2+1-x)\le0$ for $0<x<1/2$ by (3). The difference of the reciprocal integrands is at least $1/24$ until an infinite value occurs. Integration and the conversion $B\mapsto1-1/B$ in the positive-speed argument give the stated gain. This proves the initial step for counting the periods to the next integer. With that gain the [same integer recursion](verify_digit_profile.py) as in Section 6 there gives numerators $979,9863,65007$ in units $1/B_0$ for the three tests with two hits. All tests work at $r-2/D$ and have $2N_j/b<1/10$.

In the descent calculation use the starting bound $M_j(x)\le0.72+x$. Indeed the exponential lower bound on $f_1$ from GeometricThreshold is preserved by the periodic profile, by multiplying by the exponential of the spatial sum and using the identical mean for the clock sum as in DigitProfile, Section 1. Thus the bound at $Q_j+x$ follows from $Q_j\le1+p_2$ and $1+p_2-L<0.72$. The rest of Sections 4–6 there applies. In the two cases of (3) it gives upper bounds in millionths of $24862,5584,588$ and $20931,4189,397$ at indices two through four. These verify the width and lower cost in (5), inductively guaranteeing the straight-line comparison.

For the very first unit of time in the coordinates $t=Ru$, compare to the index-one launch at $p_2-(r-2/D)$ as in the proof of DigitProfile, (13). Its argument through time $0.00065$ is below $p_1-0.001$ by (4), since the height is nonnegative. Its speed there is at least $1/25$. The endpoint gain is at least $(r-2/D)/25$. The inverse-time path is concave, so the lower bound in (5) holds between those two times. For every longer aligned prefix take the two-hit estimate above. The endpoint minimum on consecutive children fills the intervals between prefixes. This proves (5).

## 3. One transfer for all four digits

Use height in units $b^3$ and time in units $b^2$, so the top period has length $R$ and the target height is $R$ in these units. Put
$$
 \gamma=\sum_{j=0}^3 b^{-j},\quad
 N(t)=\sum_{j=0}^3\lfloor t/b^j\rfloor,\quad
      \mathcal D_j(x)=x-D\sum_{l=1}^j\lfloor x/b^l\rfloor .
$$
For the spatial staircase $M$ take $N$ in the periodic case and $N(x)-\lfloor x/R\rfloor$ in the unwrapped case. Then $\gamma t-N(t)=S_4(t/R)$, and $\gamma y-M(y)$ is the corresponding spatial sum of DigitProfile. Use $M_-$ for its left limit as a staircase.

In a top period of the integer comparison use local clock $i$, $t=i/b^2$, $X(t)=x_i/b^3$ with linear interpolation, and integer cost $d$. Require the lower rule
$$
 x_{i+1}\ge w_i+\mathcal D_6(w_i)+1-d-\mathcal D_5(i),\quad
         w_i\ge x_i,\qquad w_i\equiv x_i\equiv i+d+d_i\pmod D ,
$$
where $d_i$ are the actual phase representatives, or the upper rule with reversed inequalities. Assume $|w_i-x_i|\le9b$, $|x_{i+1}-x_i|\le11b$ and $-R\le X<R$ at inputs. The unwrapped case is used only on the lower side with $w_i<b^6$. Set
$$
                H(t)=\frac{d+(t-X(t))/R}{D}.
$$
Then $|H-d/b|\le4/D$ for $|d|\le2b$.

**Exact identity.** On a group of whole blocks of $b$ steps starting at $i=Qb$ within a single integer time unit, use a fixed integer $m$ bounding
$$
                  \sum_{l=3}^6\lfloor w_i/b^l\rfloor
$$
from above in the lower rule and from below in the upper. The order-two rule at time $i-Qb$ holds with cost $d'=d+Q+D(m-N(t))$. Indeed expand the two digit sums and use $\mathcal D_1(i)=\mathcal D_1(i-Qb)+Q$. This also preserves the phase since $Qb\equiv Q\bmod D$. The moving cost in the order-two rule satisfies
$$
           H'=\frac{d'+bt-Q-bX}{D}
               =H+\gamma(t-X)-N(t)+m .                             \tag{6}
$$
This follows from $b/D=\gamma+1/(RD)$. No bound on $d'$ or on the translated starting height is required.

**Reference and time displacement.** Suppose the order-two displacement estimate (4) of TransportCost holds for the field $f_1$, $|A|\le4.25$, with allowance $1.01$ and tolerance $\eta_2$. Put
$$
 \begin{gathered}
 h=0.00029,\qquad R_*=(1.011\cdot5.2/h+2000)/b,\qquad
 \rho=16R_*,\qquad g=R_*+3021/b,\\
    \eta=\eta_2+\begin{cases}
                0.00062 & b<2^{31},\\
                0.00046 & b\ge2^{31}.
                    \end{cases}
 \end{gathered}                                                     \tag{7}
$$
Thus $\rho<0.00031$, $g<0.0000223$ and $\eta-\eta_2>h+\gamma(g+\rho)+1/b$.

Take $Y$ in the new units from an order-four profile at cost $A$, shifting its argument in time to $t-\rho$ on the lower side and $t+\rho$ on the upper side. In particular multiply the heights of Section 2 by $R$. We require respectively
$$
 \begin{split}
   Y'&\le f_{1,-}(z_+),\qquad z_+=A+\gamma(t-\rho-Y)-N(t-\rho)+M_-(Y),\\
   Y'&\ge f_1(z_-),\qquad z_-=A+\gamma(t+\rho-Y)-N(t+\rho)+M(Y).
 \end{split}                                                        \tag{8}
$$
For the profiles used below the arguments lie in $[-4.13,4.13]$. Indeed the two sums before translation lie between zero and four and the unshifted costs are in $[-0.13,0.13]$. Spatial translations by multiples of $1/b$ in top units cancel the matching change of cost for their intended spatial sum. At an endpoint of the translated strip use the one-sided value specified in (8). In particular the translations of the periodic returns are strictly inside the spatial strip. The additional signed line below has argument $A_0-r-1$. Thus $|Y'|,|1-Y'|\le5.15$ by (2) for these paths, including the line.

Assume $H\le A-\eta$ and initial $Y-X\le20/b$ on the lower side, or $H\ge A+\eta$ and initial $X-Y\le20/b$ on the upper. Then the respective adverse gap stays below $g$. This holds through the last allowed output, on arbitrarily many top periods when using continuous periodic references. Indeed the expression $\gamma t-N(t)$ is unchanged by a shift of $R$, so the local expression in (8) is consistent at all such periods.

**Proof of the gap assertion.** As in [ShiftedSeams, Section 3](ShiftedSeams.md), put $I_+=\mathbf1_{\{\{t\}<\rho\}}$, $I_-=\mathbf1_{\{\{t\}\ge1-\rho\}}$. Cut an excursion inside the strip $[20/b,g]$ at actual and shifted integer times. On a lower piece take $m=M_-(Y)$, using subgroups where this is constant. The gap suffices for the required floor ordering since the argument adjustment is at most $9b$ in the original units. The omitted top floor in the unwrapped lower case is nonpositive. We have $N(t)-N(t-\rho)\ge I_+$, including every higher seam. Therefore (6) gives
$$
                     H'\le z_+-I_+-1/b-h-\eta_2 .
$$
Use groups with at most $\lfloor bh/5.2\rfloor$ whole blocks, so the oscillation of $z_+$ is at most $h$ on each. Apply the order-two estimate at the infimum of $z_+-I_+-1/b$. This cost is in the required domain. Indeed when $I_+=1$ the lowest clock fraction in (8) is at least $1-\rho$, so removing one costs at most $\rho$ beyond the unshifted bounds on the lower side. The signed line has ample room as well. The delivered lower integrand is at least $f_{1,-}(z_+)+I_+/16$ by (4). On upper pieces use $m=M(Y)$ and the supremum of $z_-+I_-+1/b$. The lowest clock fraction is then at most $\rho$ when $I_-=1$. This gives the opposite estimate with the same gain.

Each piece has at most two monotone parts of the reference height by time translation in the smallest time cell of DigitProfile. Joins in the signed reference are shifted integer times. Since changes of $M$ occur only at integers, even at a higher seam, at most $5.15+2$ changes need to be counted, allowing both sides of a point contact. Omit partial ends and blocks meeting such changes as in TransportCost, Section 3. There are at most 22 omitted blocks of charge at most $30/b$ each and at most 23 remaining runs. The charge per complete group is $1.01/b$ in the current units. Since $bh\ge10000$, the total on a piece of length $T_0$ is at most $(1.011\cdot5.2T_0/h+1000)/b$. Hence on an excursion of duration $T$, using at most $2T+3$ pieces, the adverse increase is at most
$$
            R_*T+3000/b-\tfrac1{16}\int I_\pm
                       \le R_*+3000/b<g-20/b .
$$
This proves the assertion, including excursions crossing any number of top periods.

## 4. Protecting the first launch

For the ordinary launch use integer cost
$$
                  d=\lfloor b(A_0-w_4-r-\eta)-16\rfloor .           \tag{9}
$$
Suppose the initial clock is at most 40 with nonnegative input and nonnegative count in the notation of [ShortProfiles, Section 3](../rivers/ShortProfiles.md). The lower envelope is truncated at $b^6$. The initial period uses the unwrapped reference $R Z_4((t-\rho)/R)$ starting at $t=\rho$. In order to start this comparison and use (5), we must exclude a negative output through $t=\rho+0.00065<0.001$. We give details because the error $g$ alone gives no protection at time zero.

For $P<576$ suppose $\eta_2\ge0.00572$ when $b<2^{31}$ and $\eta_2\ge0.00500$ thereafter. For $576\le P<1200$ use the lower endpoints $P_0=576,640,768$ of the three intervals cut by $640,768$ and assume $\eta_2\ge0.00552,0.00497,0.00415$, respectively.

First reach $0.9b^2$ within 4000 periods of $b$ steps, unless already higher. Until this height the signed sums on adjusted inputs use just the lowest two positions. On period number $j$, beginning at zero in the first period, the local cost is $d+j$. In height units $b^2$ compare to the initial height in that period plus the inverse-time path at $p_1-\beta$ for input $f$. In the initial period use zero as initial lower height, allowing the omitted clocks. Take
$$
\begin{array}{c|ccc}
     &\beta&s&E_2\\\hline
 P<576 &0.0028&0.001682&58/\sqrt b+80/b\\
 P\ge576 &0.0016&2.2/(2P_0)+10/b&1/(4P_0)+3/P_0^2+280/b .
\end{array}
$$
Here $s$ covers the argument shift and $E_2$ covers the displacement error, an initial omission through 40 clocks and a strict comparison strip. For the first row the argument increases by at most one, with speed at most $1.8$ by (1) and $L\ge0.443$, and its derivative has variation at most $1+2\delta\le1.12$. Use Section 2 of CenteredAverage. The other row uses (1) of [SlidingAverage](SlidingAverage.md) as in [DoubleAverage, Section 5](DoubleAverage.md). The velocity of the argument is at most $2.2$ there. Both inverse-time arguments start with $f_-(p_1-\beta)<1$.

In each row
$$
              s+E_2+\beta+6000/b<\eta_2+r+0.0012 .
$$
Thus the actual cost at the inputs, including the period prefix, stays below the reference cost by at least the angular allowance and the full adverse distance $E_2$, by (4), (5), (9). Translating by a nonnegative initial height helps the argument inequality, since the actual height remains below $0.9$ in these units. More explicitly, when the reference is ahead by between $50/b$ and $E_2$, substitute its local argument minus $s$ for the upper bound on the actual argument in the count formula. The spatial input floor is zero. Equations (5)–(6) of CenteredAverage or the centered list estimate of SlidingAverage bound the increase in this gap by at most $E_2-80/b$. Hence the adverse crossing is impossible. This is a comparison through the first hit or first negative output, so the argument needs only nonnegative inputs.

The end gain of the inverse-time path is at least $0.8\beta/(1+0.8\beta)$ in the first row. Indeed on the added argument length $\beta$, $f\ge0.30$ by (1) and $\delta\le0.057$. The difference of the reciprocal integrands one unit apart is at least $1/(0.70\cdot1.70)>0.8$. In the second row the gain is at least $\beta/(2+\beta)$. Both gains exceed $E_2+0.0003$. The path is concave, and through local time $1/5$ the speed is at least $0.41-0.172-1/5>0.03$. Thus from the first quarter onwards the path stays above $E_2+0.0003$. The exact count argument of ShortProfiles protects the first quarter since the local clock plus $d+j$ stays below $b/2$ there. After the initial period the entering height of at least $0.0003b^2$ gives nonnegative count at every new local origin until the target. This proves the claimed initial ascent.

For the rest of the protection interval a fall from $0.90b^2$ to $0.80b^2$ is impossible. On this strip the argument in the order-two count is at most $0.14+1-0.80<0.35$, including the clock prefix, and the spatial floor is zero. For a bound on any consecutive portion use the triangular time average of [SlidingAverage, (4)](SlidingAverage.md) on the fixed argument $0.34$, with $L_0=\lceil64\sqrt b\rceil$ and the actual sign of the phase. Its lower bound is at least
$$
                f_0(0.341)-2.5/64\ge0.41-0.35-2.5/64>0 .
$$
The order-two count converts to height with positive factor $D/b$ on this fixed lower sum and positive extra increment. The cost of removing the weights and of endpoint steps is at most $64/(3\sqrt b)+225/b<0.001$ in units $b^2$. Thus there is no such fall, even after a prior excursion to greater heights. This proof also covers a start already at or above $0.90b^2$. The bound at $t=\rho$ now starts the shifted comparison with nonnegative actual height, and by (5) it stays positive after $t=\rho+0.00065$. In particular the end of the first top period has height at least $2R/b-g$ unless the target was reached earlier. $\square$
