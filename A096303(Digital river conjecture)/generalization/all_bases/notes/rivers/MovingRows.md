# A common test for all periods from base 257 to base 262143

**Status.** Hand proof candidate with finite integer checks. The same test covers every nonzero doubling cycle in this interval, including cycles of length two. The finite inputs are the endpoints of the radix interval. The program generates the phases, coefficients, delays and admissible weights.

**Theorem.** For $257\le b<2^{18}$, let $m$ be the odd part of $D=b-1$, fix an integer $e\ge0$ and put $T_e(x)=x+s_b(x)+e$. For nonnegative $x,y$ with $x+e,y+e>0$,
$$
  (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
    \quad\Longleftrightarrow\quad
  (\exists h\ge0)\ x+e\equiv2^h(y+e)\pmod m .
$$

The forward implication follows by reduction modulo $m$. For the reverse implication use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. On every other cycle take its negative stable lift, in doubling order $d_i$, and put $\alpha_i=d_i/D$, with period $\ell$.

## 1. What the test asks for

Write $c_i$ and $g_i$ for the first coefficients with unbounded peak relative to the entry bound and with speed $b$ on the respective rotation orbits. As in [WordEntrance](WordEntrance.md), let $c=\min c_i$, $g_*=\min g_i$ and let $L$ be the greatest phase representative below $D/2$. We seek a common early exit at $C$, a lower bound for $c$ and enough separation between $g_*$ and $C$. These imply meeting by the physical entrance argument.

Use the same speed and failure tests on every cycle.

* The lower bound $g\le g_*$ is from WordEntrance, Section 1, with optional strengthening by [OrderedCharge](../comparison/OrderedCharge.md) as in [MatchedRows](MatchedRows.md). In the moving bound use $v=\min(\lfloor18b/7\rfloor,2^{18})$. We still have $1.39/D<1.4/b\le3.6/v$. The upper bound is $g_i\le L+3$.
* Let $G$ be the part of $\ell$ supported on the primes dividing $b$. The greedy test in WordEntrance gives a length $N\le\min(G,49)$ of consecutive failures that is impossible. When $G>49$, the program checks directly that every starting index fails to realize the necessary inequalities for 49 consecutive terms. When using $N=G$ we retain the circular argument of [CircularReturns](CircularReturns.md). As in MatchedRows a further inverse test may shorten the string.

One way of supplying the remaining comparison bounds is the two finite words of [RowBarriers](RowBarriers.md). For these we use WordEntrance, Section 2. In its second width test replace the tabulated $\sigma$ by the fraction of [AutomaticWeight](AutomaticWeight.md) with $q\le\min(n,16384)$. Indeed $\Delta+N+3\le n\sigma$ implies the required strict inequality since the fraction is rounded down with a further unit of slack. The separate small-$n$ estimate in the first row of WordEntrance remains valid. All word parameters are obtained as in MatchedRows.

It is often possible to supply the bounds in one calculation on the phases, before tracing either word. The following sections give such a test. Its main observation is that, on a reference trajectory, the angular coordinate contains the clock itself. Moving the angular grid with this clock reduces the change between consecutive blocks. The calculation keeps both directions and applies to an individual oriented cycle. In particular the two orientations of a reflected pair are checked separately.

## 2. The first level and two integer counts

For this calculation assume $2^{14}\le b<2^{18}$. Use [DigitProfile](../comparison/DigitProfile.md) with the empirical or affine field
$$
 F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\qquad
 f_0=\operatorname{avg}_i F_i,\qquad f_{\rm u}(z)=1/2-z .
$$
For the chosen field $f$ put $d=\sup|f-f_{\rm u}|$. Use $p_1,q_1,d_1=1+p_1-q_1$ for the first sign endpoints and width of the rotation operator. Supply bounds
$$
     d\le\delta\le1/2,\qquad p_1\le p,\qquad
     1-q_1\le l_0,\qquad d_1\le w\le.181,\qquad
     \lambda_f\ge\lambda>0 ,
$$
where $\lambda_f=1/2$ for the affine field and $\min_y\operatorname{avg}_i\{y-\alpha_i\}$ for the empirical one. For the former take $\delta=0,p=.082,l_0=.042,w=.124$ by [ThreeLevels](ThreeLevels.md). Section 7 gives the empirical calculation.

At the first level, for a cost reduction plus starting fractional height equal to $z>0$, one period gains at least
$$
          \max\left(\frac z{2+z},\frac{v z}{10}\right),\qquad
       v=\min\left(17,\left\lfloor\frac{10(1-2\delta)}
                                        {.5+p+\delta}\right\rfloor\right),
                                                                    \tag{1}
$$
unless the next integer is reached. The first estimate is [AlignedEntrance, Section 2](AlignedEntrance.md). For the second, the proof of [LightLaunch, (1)](LightLaunch.md) works for any $0\le\delta\le1/2$. Indeed put $a=.5+p_1+\delta$ and $c_0=(1-2\delta)/a$. For $0<z<a$ the starting time integral over length $z$ is at least $-\log(1-z/a)$. The ending integral over length $(1+c_0)z$ is at most the same number since $1.5+p_1-\delta=(1+c_0)a$. For $z\ge a$ the initial argument is at most $-.5-\delta$ and its velocity is nonpositive in the argument coordinate, giving a hit. Both estimates also allow a left limit at a jump.

**Counting in cells.** Let $B\le b<2B$ with $B$ a power of two. For each power of two $s$ from $1$ through $B$, start $y=s$ and iterate
$$
           y\ \gets\ y+\max(vy/10,yB/(2B+y))
$$
until $y\ge2B+s$. Round each increment down to a multiple of $1/1024$. The number $n_s$ of iterations bounds the time in periods to the first integer at reduction $s/b$. Indeed $y$ measures the reduction and height in units $1/b$, and (1) with $b\ge B$ gives at least this increase until a hit.

Put $u=\min_s(s+n_s)$, $R_2=u+3$, $x=u+1$. Starting at $h=0$, count the number $n_*$ of updates
$$
 h\ \gets\ h+\max_s
     \left\lfloor\frac{\min(B,x+h-s)-1}{n_s}\right\rfloor
                  \qquad\text{until } h\ge2B .                     \tag{2}
$$
The maximum is at least one. If its value is $k$, then $kn_s<b$ and $kn_s+s<x+h$. Thus (6)–(7) of DigitProfile give a gain of at least $k$ cells at the second level with reduction $x/b$ before a hit. This proves that $n_*$ bounds the required number of second-level periods. Take $R_3=x+n_*+3$. The counts verify $100u<B$ and $100n_*<B$. Since $3/b>2/D$, the radii $r_j=R_j/b$ work with a margin of $2/D$ in the one-hit tests for the two returns and the final launch. The separate lower bound on the allowed cost is checked next.

## 3. Width and endpoint together

Write $a_j,w_j,Q_j=1+a_j-w_j$ for the costs, rounded heights and endpoints of the returns of DigitProfile, with $(a_1,w_1,Q_1)=(p_1,d_1,q_1)$. Require
$$
               l_0+(R_2+2R_3+34)/b\le .109,\qquad
               l_0+(R_2+2R_3+34)/b<\lambda.                        \tag{3}
$$
Put $\nu=11$ if $w\le.14$ and $\nu=8$ otherwise. We claim that for some $t\in[0,bw/(\nu+1)]$,
$$
           b w_3\le34+t,\qquad
           b Q_3\ge b q_1-R_2-R_3-34+\nu t.                         \tag{4}
$$

For the two steps, [RoundedDescent](../comparison/RoundedDescent.md) applies with speed bound six. Indeed its auxiliary coordinate through level one has upper speed at most $1+1+Q_j+j$, with $j\le2$ and $Q_j\le1+p_1\le7/6$. With at most three cells this costs $16/b$ in time and $17/b$ including rounding the height. The first descending speed is at most $1/2$ through the first width by [InverseSeams, Section 3](../comparison/InverseSeams.md). For the next speed use the three-cell inverse bound there,
$$
 F(z)=\min\left(2z/3,\ z/2+.125/6,\ z/3+(.125+.55)/6\right)-16/b .
$$
At the smallest allowed $b$, $F^2(1)>.181$ and $F^3(1)>.14$. In the velocity test of DigitProfile, (11), the needed endpoint is at most $d_1$ since $Q_2+w_2=1+a_2\le Q_1+d_1$. See also [ThreeLevels, Section 3](ThreeLevels.md). Thus the second speed is at most $1/2$ through $w_2$, and at most $1/3$ when $w\le.14$.

More explicitly put $y_j=1+a_{j+1}-Q_j$ for $j=1,2$. Then
$$
  -r_{j+1}\le y_j\le w_j,\qquad Q_{j+1}-Q_j=y_j-w_{j+1},
  \qquad w_{j+1}\le A_j(y_j)_++17/b,
$$
where $A_1=1/3$, $A_2=3/(\nu+1)$. Each endpoint loss is at most $r_{j+1}+17/b$. This justifies the return construction and the final launch successively by (3). For $t=(bw_3-34)_+>0$, we have $bw_2\ge by_2\ge(t+17)/A_2$ and $by_1\ge(bw_2-17)/A_1$. Substitution gives (4) and $t\le bw/(\nu+1)$. At $t=0$ use the two individual losses. In particular $a_3-w_3-r_3\ge-.109$.

## 4. A grid that moves with the clock

Here use height units $b^2$ and time units $b$ as in [PathBounds](../comparison/PathBounds.md). Write $R=b^2$, $\gamma=1+b^{-1}+b^{-2}$. A shifted reference $Y$ at cost $A$ has angular argument $\xi=A+\gamma(t'-Y(t'))$ before subtracting or adding the staircases, where $t'-t$ is constant. For any constant translate $z$ of $\xi$ we can use
$$
  \operatorname{Lip}(z)\le 3.5005+p+\delta,\qquad
  \operatorname{Lip}(t-z(t))\le 2.5005+\max(.11,p)+\delta.            \tag{5}
$$
To see this first use the original unwrapped return and launch. In top units their heights lie between zero and the clock. The top time fraction minus the spatial fraction is therefore in $[0,1]$, and each of the two lower differences is in $[-1,1]$. At cost $a\in[-.11,p_1]$ the velocity lies between $-2.5-a-\delta$ and $2.5-a+\delta$. The same bounds hold almost everywhere on seams since the derivative vanishes almost everywhere on a fixed height level. The constants in (5) absorb $\gamma-1<1/(b-1)$. Translating either reference preserves its velocity, and the initial signed line has velocity one. This proves (5).

We need the two integral inequalities of PathBounds, (1), just on these arguments. Allow separate $s_\pm,r_\pm,U_\pm$ for the two directions. Write $\omega_\pm=s_\pm+2r_\pm+U_\pm$. The plus sign bounds the upper trajectory. Require
$$
                \omega_\pm\le.025,\qquad U_\pm+7r_\pm\le.055 .       \tag{6}
$$

**Using one period.** With $P=b/\ell\ge100$ and $H_0=3.5005+p+\delta$, the centered shifts of [SlidingAverage](../comparison/SlidingAverage.md) at the empirical field give $r_\pm=0$, $U_\pm=1/(4P)+H_0/(4P^2)$ and any $s_\pm>H_0/(2P)$. This is the last argument of Section 1 of PathBounds, using the first bound in (5).

**Using successive blocks.** Take a whole number of periods, with total length $m\le b$. Reset the time coordinate to zero at the start of this list. With $H$ bounding the second Lipschitz constant in (5), divide the list into blocks of nearly equal integer lengths, at most $L_0=\lfloor b/(KH)\rfloor$. Here $K$ is a power of two dividing $F=16384$. Use $\lceil m/L_0\rceil$ blocks, putting the longer ones first, and write $L'$ for their largest length. For each block $I$ of length $h$ let $a_I$ be its starting time rounded down to a multiple of $1/F$ and $b_I$ its ending time rounded up in the same way. Times in this formula are input indices divided by $b$.

Use $u=-z$ and the moving coordinate $v=u+t$. The extrema of $v$ on consecutive blocks differ by at most $HL'/b\le1/K$, comparing points with equal relative positions. Thus their rounded indices in units $1/K$ can move only to the same or a neighboring cell, cyclically. For integer $k$ put
$$
       C_I(y)=\sum_{i\in I} F_i(-y),\qquad
       y_+=k/K-a_I,\qquad y_-=k/K-b_I .
$$
All the evaluation points used below have denominator dividing $F$, while every phase has odd reduced denominator greater than one. One-sided limits agree there.

For the empirical field take an integer pad $p_0\ge1$ and
$$
       s=(p_0+2)/K+L'/b+1/F.
$$
For the upper estimate choose $k=\lceil K\max_I(v-s)\rceil$. On the block $u-s\le y_+$ and $u\ge y_++p_0/K$. For the lower estimate use $k=\lfloor K\min_I(v+s)\rfloor$. Then $u+s\ge y_-$ and $u\le y_--p_0/K$. By monotonicity the scores in input units, for the upper error and the negative of the lower error, are bounded by
$$
          C_I(y_+)-h f_0(-y_+-p_0/K),\qquad
         -C_I(y_-)+h f_0(-y_-+p_0/K).                              \tag{7}
$$

For the affine field first estimate the discrepancy with no separation. Use the ceiling of $K\max_I v$ and floor of $K\min_I v$, respectively. The corresponding two scores are
$$
       C_I(y_+)-h(1/2+y_+),\qquad
             -C_I(y_-)+h(1/2+y_-).                                 \tag{8}
$$
Add $h(1/K+M_0)$ to each, with $M_0=(H+1)L'/(2b)+1/F$. Indeed the average distance to the point attaining the extremum is at most half the duration. The mean distance to the time endpoint used for the offset is also half the duration. This proves the allowance by (5). Any rate in the discrepancy estimate is a separation $s$ for the affine field, since replacing $z$ by $z\pm s$ leaves (5) unchanged and moves that field by exactly $\mp s$.

**Charging a partial list.** Replace $\alpha_i$ outside the floors by $\epsilon_i=\lfloor2\alpha_i\rfloor$. The error telescopes since $\alpha_i-\epsilon_i=\alpha_{i+1}-\alpha_i$. For either sign compute the maximal sum of the resulting scores ending at each cell, starting at zero everywhere. Each update takes the maximum over the cell and its two neighbors, then adds its score. Let $T$ be the largest final value divided by the list length $m$. Subtract $T$ times the length so far at each stage, and let $E$ be the range of these adjusted values including the starting zeros, rounded up, plus two. On any interval of complete blocks the sum is at most $T$ times the length plus $E$. This is the telescoping argument of [CyclicBlocks, Section 2](../comparison/CyclicBlocks.md). It frees the initial cell at each list boundary, so resetting the time used in the moving grid is valid. The added two cover the phase endpoints. The centering uses the actual $T$ even when it is negative.

Let $P_*$ bound the largest nonnegative single block score before adding the allowance in (8), with one added for its endpoints. In the empirical case take
$$
            r=\max(0,T),\qquad U=(E+P_*+L'(1+s))/b .
$$
Indeed a partial block of length $x$ costs at most $x$ by the pointwise bounds on the two fields. By extending the moving coordinate constantly to the missing part it also costs at most $P_*+(L'-x)(1+s)$. Average these two bounds for each of the at most two ends. In the affine case take
$$
 \begin{split}
 s&=\max(0,T+1/K)+M_0,\quad r=0,\\
 U&=(E+P_*+L'/K+\lceil L'/2\rceil+L'M_0)/b .
 \end{split}
$$
Here the pointwise bound on the centered fractional part is $1/2$, so the same two estimates on a partial block give this expression. In both cases the grid can be started on any rotation by taking a subinterval of the repeated list. These arguments prove exactly the integral bounds required in (6). The separate fast estimate of Section 1 uses the original unshifted grid.

## 5. From the profiles to the integer rule

For either sign, in the notation of [PathBounds, Section 3](../comparison/PathBounds.md), use
$$
             \rho=r+7/b,\qquad g_0=U+\rho+12/b,\qquad
             \eta=\omega+34/b .                                   \tag{9}
$$
We give the details since reducing the error in the integer comparison is useful at the lower end of the interval.

Use the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md) with four spatial digits and three clock digits. The input is in $[-b^4,b^4)$, with the usual stopping convention. The signed digit cost lies in $[-1,4D]$. The effective integer costs on an aligned period have absolute value at most $2b$. In a minimizing or maximizing step the optimized argument is at distance at most $4D+1$ from the current height. By comparing to the unchanged argument, the actual step has magnitude at most $6b$. This last bound holds on both sides since the optimizing displacement has the favorable sign for the opposite bound.

In units $b^2$ and $b$, use the interpolated integer path $X$ and the reference $Y$ at $t'=t\mp\rho$, with the minus sign for the lower comparison. Consider an interval with adverse height gap between $11/b$ and $g_0$. The cost in [ProfileTransfer, (1)](../comparison/ProfileTransfer.md) is assumed separated from $A$ by at least $\eta$ in the required direction. The step and argument bounds give the correct ordering of all spatial floors, since $6b+4D+1<11b$. The input clock differs from $t$ by at most $1/b$. Thus the angular arguments are separated by at least $s$, using
$$
                     s+\gamma(g_0+\rho+7/b)\le\eta
$$
by (6). This proves the floor comparison even on partial steps.

Restore the integer staircases in the derivative formula of [SlidingAverage, Section 2](../comparison/SlidingAverage.md). Replacing the time staircase at $t$ by the one at $t'$ pays at least one indicator per time unit, of width $\rho$, on the appropriate side of each integer. The term before this indicator, including the shifted $F_i$ and the staircases, is in $[-4.25,6.25]$. Indeed $|A|\le1.2$, $s\le.025$, the clock sum is between zero and three, and the spatial sum is between zero and four, using the periodic spatial sum on the signed line. Thus replacing the factor $D/b$ by one on that term and the indicator, together with the additive $1/b$ in the derivative, costs at most $7/b$ per unit time. Applying Section 4 on this interval of duration $T'$ now gives an adverse increase at most
$$
            (r+7/b)T'+U-\int_I {\bf1}_{\text{indicator}}\,dt
                             \le U+\rho .
$$
This cannot cross the gap interval in (9), so the adverse height error stays below $g_0$ if initially at most $11/b$.

In top units of time $b^3$ and height $b^4$ the errors are $\rho/R$ and $g_0/R$. Use
$$
 d_+=\lceil b(a_3+\eta_+)+8\rceil,\qquad
 d_-=\lfloor b(a_3-w_3-r_3-\eta_-)-20\rfloor,\qquad C=1-d_- .     \tag{10}
$$
We recall the argument connecting these bounds to arbitrary orders.

* For the upper return use the translated reference $Y_3+1/b$ at cost $a_3+1/b$. For the reverse return, complement the height at $b^4$ and use $Y_3+1-w_3-1/b$ at cost $a_3+1-w_3-1/b$. Both are periodic in these top units. Their costs have the required separation by (10) since the correction to an integer cost divided by $b$ is at most $4/D$. The change in phase is carried continuously across clock boundaries as in ThreeLevels, Section 4. A fresh ordinary or reverse entry of height at most $b^3/4$ fits. Neither upper bound can reach $b^4$. At aligned ends the reverse deficit is at most $(w_3+1/b+g_0/R)b^4$, by the shifted reference and its nonnegative height before translation.
* Put $K_0=bw_3+10$. For the first signed period use the line of slope one from $-K_0/b$, then the launch $Z_3$ delayed by $K_0/b$, at cost $a_3-r_3-K_0/b$. The line has field argument $a_3-r_3-1$. This gives the required lower inequality as in [ShortProfiles, (7)](ShortProfiles.md). The gap in (10) pays for this shift. Any initial reverse deficit as above fits, including the loss through the time shift. A nonnegative start delayed by at most $8b$ inputs still falls on the line. On later periods $i=1,\ldots,b-1$ use $i/b+Z_3$ at cost $a_3-r_3+i/b$.
* The first signed and all further launches have $g_0+6\rho<.06$ by (6), and $K_0/b+\rho/R<.04$ by (4). For the one-hit reserve every constant run in the periodic binary expansion of a phase has length below 18 since its denominator is smaller than $2^{18}$. Thus the frequency of $01$ is at least $1/36$. At arguments above $3/4$, $f_-\le-1/36$. The return exceeds $.06/R$ on $[.94,1-3/R]$ by [OneCrossing, Section 1](OneCrossing.md), since $.94-.11-.06b/D>3/4$ and $.06\cdot36<3$. Therefore the launch exceeds $1/b+.06/R$ throughout $[.96,1]$ by the one-hit translation of Section 2. This supplies a full gain of $1/b$ at every boundary and a strictly early hit of $b^4$ in the last period.
* The induction of ThreeLevels, Section 4 now applies with precisely the same entry bounds. In particular $405b<b^3/4$ and $8b<10b^2$. Extra digits in a negative borrow help the signed comparison. We obtain the common early condition at $C$ and $2-d_+\le c_i\le C$ on every rotation orbit. The upper comparison permits any starting floor, using the smaller-floor argument at the first crossing of a sufficiently high pivot.

## 6. Checking the whole width interval

Take integer upper bounds $x\ge b l_0$, $f_\pm\ge b\omega_\pm$, $p_*\ge bp$ by ceiling. Check
$$
           p_*+f_++43\le b/5,\qquad
          L+1+p_*+f_++43\le.68b .
$$
By (3) and (10), $C\le\lceil b/3\rceil$ and $d_+\le p_*+f_++43$. Thus $b+c-2\ge\lceil b/2\rceil+8$ and every $g_i-c\le.68b$. Define
$$
 \begin{split}
        G_0&=g-x-R_2-2R_3-f_--90,\\
        W_0&=R_3+f_++f_-+134+N,\qquad
        T=\left\lceil bw/(\nu+1)\right\rceil .
 \end{split}
$$
For the same unknown $0\le t\le T$ as in (4),
$$
            g_*-C\ge G_0+\nu t,\qquad C-c+N+3\le W_0+t .            \tag{11}
$$
Indeed $C\le b(1-Q_3)+R_3+f_-+56$, and $C-c+N+3\le d_+-d_-+N+2$. The losses in (11) are $34+56$ and $34+43+55+2$ respectively.

For $i=0,1$ find the largest integer $n_i\le b/15$ satisfying
$$
                 n_i\log(1+n_i)\le G_0+i\nu T
$$
using the upper sums of WordEntrance. Require $n_0\ge160$. Choose the fraction $\sigma$ of AutomaticWeight at $n_0$, and check both $W_0+iT\le n_i\sigma$. At the unknown $t$ use
$$
                       n=(1-t/T)n_0+(t/T)n_1 .
$$
The speed inequality holds by convexity of $n\log(1+n)$. The width inequality is affine, and the same $q\le n_0$ is valid throughout. This proves the entrance criterion. It avoids estimating the time of a crossing on a physical river by numerical extrapolation.

## 7. Integer implementation

The [phase bounds](moving_rows.h) use millionths except where stated. On the sorted list $\beta_1<\cdots<\beta_\ell$ of fractions let $o$ be the number above $1/2$. Then $\sum\beta_i=o$. For the empirical field take
$$
 \lambda_f=\min_i\big(\beta_i+1-(i+o)/\ell\big),\qquad
 \lambda'=\min_i\big((i-1+o)/\ell-\beta_i\big).
$$
These are the minima of the two reflected means of fractional parts, attained at their jumps. Hence $d=\max(1/2-\lambda_f,1/2-\lambda')$. Round each minimum down before using it.

For the first endpoints use the exact integral formulas of [LightLaunch, Section 4](LightLaunch.md). On successive intervals in $[0,1]$ cut at the points $1-\beta_i$ the function $\phi=1/(1-f_0)$ has values $\ell/(\ell-o+i)$, starting at $i=0$. The equation and width are
$$
        \int_0^{p_1}\frac{\phi^2}{1+\phi}=\int_0^1\phi-1,\qquad
                      d_1=\int_{p_1}^{1/2}(\phi-1).
$$
In the first calculation round $\phi$ down, then multiply it by the exact factor $\ell/(2\ell-o+i)$ and round down again to obtain the slope. The right side, clipped below at zero, has error at most one unit, the slope at most two. Throughout $[0,1/2]$ the true slope is at least $1/2$. Since $p_1\le1/6$, the rounded equation also has a solution there, differing by at most four units. Interpolation rounded down for the stored value adds at most one unit. We allow eight units on either side. For $d_1$ the code sums the lengths using that stored endpoint, with the downward values of $\phi$ and a single final upward division. Since $o\le18(\ell-o)$, moving the endpoint costs at most $8\cdot18$ units. Adding 160 units suffices. We can always cap the upper bounds on $p_1,d_1,1-q_1$ by $.166667,.181,.0625$ respectively, by [EightRotations](../comparison/EightRotations.md) and [SignedEntrance](SignedEntrance.md).

Use the single-period bound when $b\ge100\ell$, adding a unit after rounding the separation up. The moving bounds use $K=512$ for the affine field, then $K=512,1024$ with the empirical field and pads $6,12$. The last choice uses two copies if $2\ell\le b$. Retain the better admissible bound on each side of the same field. Round the second constant in (5) up to tenths. To evaluate $C_I(k/K-a_I)$, split each $\alpha_i+a_I$ into its integer part and fractional part. Subtract the former from $\epsilon_i$ and add one if the latter is below $k/K$. Use $b_I$ in the same way. The empirical mean is obtained from the cumulative counts on the fine grid extended by unit translation. Subdivision endpoints use exact integer comparisons. All maxima in the walk use scaled scores, of denominator $\ell$ for (7) and $F$ for (8). The rate is rounded up only after the span calculation.

The upper radix is less than $2^{18}$. Hence $(2^{18})^3<2^{55}$ and $(2^{18})^2\cdot10^6<2^{57}$. The signed products for centering scores are bounded by $8(2^{18})^3$, the first-level sums by $19\cdot 2^{18}\cdot10^{12}$, all below $2^{63}$. The grid has at most 1024 cells in a block and at most 4096 blocks per list. In the word tests $b^3<2^{54}$, with possible intermediate multipliers below 16. The map breakpoints satisfy $6b+24(6\cdot4096+1)<10^8$ as in RowBarriers. For periods of length at least 1024 the ordering takes two passes on nine bits each, with strict increase checked afterwards.

## 8. Exhaustion and reproduction

For each $b$ enumerate the nonzero multiples of the full power of two dividing $b-1$, following doubling from every still unvisited representative. A second count uses the sum of $\varphi(m')/\operatorname{ord}_{m'}(2)$ over the odd divisors $m'>1$ of $b-1$. The [scan](verify_row_scan.py) compares these counts on each partition of the interval. Cycles of period at most ten follow the same procedure. From base 2048 they are also counted separately for comparison with the earlier split.

When the comparison of Sections 2–6 applies, the test succeeds directly. Otherwise the [word search](row_scan.c) tries the hypotheses of Section 1. Its remaining triples go to the [additional search](row_replay.c) of MatchedRows using the same weight construction. Each accepted pair of words is certified by the inequalities in [row_tests.h](row_tests.h), with segment maps from [strip_segments.h](strip_segments.h).

The following counts are outputs of the full computation. Each cycle occurs once, even when several estimates would suffice. The additional search is included in the words column.

| Bases | By profiles | By words | Of which additional search |
|---|---:|---:|---:|
| 257–16,383 | 0 | 402,120 | 566 |
| 16,384–32,767 | 502,159 | 160,671 | 32 |
| 32,768–65,535 | 1,698,333 | 46,809 | 41 |
| 65,536–131,071 | 4,595,064 | 396 | 2 |
| 131,072–262,143 | 12,144,564 | 2 | 0 |
| **Total** | **18,940,120** | **609,998** | **641** |

The first column of proofs consists of 16,472,017 single-period bounds, 1,986,860 moving bounds with the affine field, and 481,243 with the empirical field. The 5,568 independently counted partitions include 652,313 cycles of period at most ten at $b\ge2048$. The extra search uses 84 ordered potentials and shortens the failure bound on 38 cycles.

The [combined driver](verify_matched_rows.py) checks all 19,550,118 nonzero cycles in the indicated bases. Thus Section 1 or (11) gives coalescence on every cycle. $\square$

Run the following from this directory, with assertions enabled, using Python 3.10 or later and a C11 compiler.

```text
python -B verify_matched_rows.py --all-periods --grid --jobs 12
```

Band 8 covers bases 257 through 2047. Each remaining band $j=11,\ldots,17$ covers $2^j\le b<2^{j+1}$. Use `--band` followed by a subset of these indices for a partial run. The `--out` option saves the primary partition outputs. Using `--saved` with such a directory in place of `--grid` repeats the inventory comparison and the supplementary tests only. Omitting `--all-periods` selects the older calculation in MatchedRows.
