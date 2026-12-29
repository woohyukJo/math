# Expansion in a period and separation of the first two return costs

**Status.** A hand estimate with [rational checks](verify_return_separation.py). The field at the first stage may be smoothed. At the next stage the velocity may be given by an interval of allowed displacements, including the one from [ClockMatching](ClockMatching.md).

Let $f$ be nonincreasing and right-continuous with $f(x+1)=f(x)-1$, $\int_0^1 f=0$ and $|f(x)-(1/2-x)|\le\delta\le0.093$. Write $p_j,q_j,d_j$ as in [LayeredProfile](LayeredProfile.md) for the iterated rotations beginning at $f$, and set $G=Rf$. The sign endpoints of $f$ are in $[1/2-\delta,1/2+\delta]$. All estimates below apply to functions with jumps, with the same one-sided conventions as in [RotationIteration](RotationIteration.md).

## 1. Two factors for traversing a strip

Define
$$
               L=1+\frac{1-2\delta}{0.582+2\delta},\qquad
               H=1+\frac{1+2\delta}{0.581-2\delta}.
$$
For $0<s\le0.1$, take a positive integer $k$ with $L^k s\ge1+s$. Then
$$
       G(p_1-s)\ge\frac1{k+2},\qquad
                    -G_-(q_1+s)\ge\frac1{k+2}.                     \tag{1}
$$
In the other direction, whenever $j\ge1$ and $H^j s+d_1<1$,
$$
                              G_-(p_1-s)\le1/j .                    \tag{2}
$$

To prove these, put $p=p_1$ and $\phi(x)=1/(1-f(x))$ when $f(x)<1$, with infinite value otherwise. By comparison with the uniform field, $0.081-\delta<p<0.082+\delta$ and $\int_p^{p+1}\phi=1$. In the finite region, where the respective denominators are positive,
$$
       \frac1{x+1/2+\delta}\le\phi(x)\le\frac1{x+1/2-\delta}.
$$
These bounds permit direct comparison of two logarithms.

For positive motion at $p-s$, write $u=s+y$ for fractional starting height $y$, before the next integer. If the period ends without this hit, write $u'=s+y'$ with $y'$ the final height in that strip. As in the positive-speed proof in RotationIteration, the time for the argument from $p-u$ to $p+1-u'$ gives
$$
             \int_{p+1-u'}^{p+1}\phi\ \ge\int_{p-u}^p\phi .         \tag{3}
$$
Indeed $p+1-u'>p-u$ since $y'<1$. One may start the argument comparison just above $p-u$ and take the limit, as in [LinearMargins, Section 2](LinearMargins.md). A nonintegrable lower end would force a hit. The lower endpoint on the left is at least $p-s$. Comparing logarithms in (3) gives
$$
             u'\ge\frac{p+1.5-\delta}{p+0.5+\delta}u\ge L u .
$$
For the descending path at $q_1+s$ use the preparation of LinearMargins, (7), to get starting argument $p+u$ with $u\ge s$ unless the next integer has already been reached. This preparation applies since $q_1+0.1\le1+q_0$. In the absence of a hit let $p+1+u'$ be the ending argument. Now
$$
             \int_{p+1}^{p+1+u'}\phi\ \ge\int_p^{p+u}\phi
$$
by the reverse time inequality, giving the same factor $L$. The starting coordinate after a seam while still in the strip is at most $1+s$. Equality there would already require a hit since $q_1\le p+1$. Thus $k$ gain periods with one partial period and one preparation suffice per unit in (1). The bounds hold for all solutions at the stated costs and survive the indicated one-sided limits by order.

For (2) let $\xi(t)$ solve the inverse-time problem from $p$ through $p+1$ on one period. Its height is between zero and $d_1$. Starting the argument instead at $p-u$, provided $u<p+1/2-\delta$, gives the inverse-time path $\xi_u(t)$. We have
$$
              \int_{\xi_u(t)}^{\xi(t)}\phi
                       =\int_{p-u}^p\phi .
$$
Bound the left integral below and the right one above to obtain
$$
              0\le\xi(t)-\xi_u(t)\le
                  \frac{p+1.5+\delta}{p+0.5-\delta}u\le H u .      \tag{4}
$$
The inverse-time height $p-s+t-\xi_u(t)$, beginning at $u-s\ge0$, has maximum at most $d_1+Hu$, and at the end its height plus $s$ is at most $Hu$. This height stays nonnegative by (3) or its integral proof and concavity. Begin at $u=s$ and continue at the next period with the resulting height. For $j$ periods the required starting arguments are valid since $H^{j-1}s<1/H<0.581-2\delta$. The strict bound in (2) keeps every comparison below the next integer. To bound a path from an integer at an arbitrary time, begin this upper comparison at the preceding seam. It is already nonnegative at the requested start. Use $s$ slightly larger for strict ordering, possible by the strict inequality. Every new unit crossing therefore consumes at least $j$ time seams. The same strict test works on a neighborhood of the cost, proving (2).

## 2. The two sign areas

We will use the following table. The last three entries of a row are the bounds $d_{\min}<d_1<d_{\max}$ and $p_1-p_2>X$. They apply at any smaller discrepancy too.
$$
\begin{array}{c|rrr}
 \delta & d_{\min}&d_{\max}& X\\\hline
 0.044 &0.092&0.158&0.017\\
 0.060 &0.081&0.171&0.0175\\
 0.081 &0.069&0.188&0.013\\
 0.093 &0.062&0.200&0.011
\end{array}                                                        \tag{5}
$$
Use the stated discrepancy upper bound throughout a row. The first width follows by the integral $x-\log(1+x)$ as in LayeredProfile, Section 1. Let $j(x)$ be the largest $j$ such that $H^j x+d_{\max}<1$, and let $k(x)$ be the least $k$ such that $L^k x\ge1+x$. The certificate checks
$$
         \int_0^X\frac{dx}{j(x)-1}
             < \int_0^{d_{\min}-X}\frac{dx}{k(x)+3}                \tag{6}
$$
using 100 right rectangles on the left and 100 left rectangles on the right. The required $j$ is at least two and the lower bound at zero on the right is zero. Indeed the integrands are nondecreasing. If $p_1-p_2\le X$, (2) gives the left integral as an upper bound on the positive area in the identity
$$
             \int_{p_2}^{p_1}\frac{G}{1-G}
                  =\int_{q_1}^{p_2+1}\frac{-G}{1-G} .
$$
The integrals agree by the return rule since $G_-(p_2)<1$ by GeometricThreshold and the uniform comparison. But (1) gives the right side of (6) as a lower bound on the negative area, a contradiction. This proves (5).

## 3. Substituting a velocity located between translates

Take $2^{28}\le b<2^{30}$. In the first row of (5) use $F=G$ and $e_c=e_g=0$. For the other rows let $P=b/\ell$ be in $[192,320)$, $[320,512)$ and $[512,640)$, respectively, and take
$$
            e_c=1.3/P+1000/b,\qquad e_g=2.8/P+1000/b .
$$
Assume $G(x+e)\le F(x)\le G(x-e)$ for a nonincreasing right-continuous field $F$, with $e=e_g$ everywhere and $e=e_c$ on $|x|\le1.26$. This is the option given by ClockMatching, (5). Denote by $\bar p_1,\bar q_1$ the sign endpoints of $F$ and by $\bar p_2,\bar q_2$ those of $RF$. We have
$$
 \begin{split}
     |\bar p_1-p_1|,\ |\bar q_1-q_1|,\ |\bar p_2-p_2|&\le e_c,
                  \qquad \bar q_2\ge q_2-e_c,\\
     p_1-\bar p_2&>0.0079,\qquad \bar p_1-\bar p_2>0.003,\\
       F(x)&\ge1/11\quad (x\le\bar p_2+0.00071),\\
       F(x)-F_-(x+1+\theta)&\ge1/10
                               \quad(x\in\mathbb R,\ \theta>0).
 \end{split}                                                       \tag{7}
$$

For the first two endpoints use the central bracket for $F$, (5), and $0.081-\delta<p_1<0.082+\delta$. For $\bar p_2$ use the reciprocal-time test at $p_2\pm e_c$ and nearby points, since these integration intervals are inside the central range by $0.0314-\delta<p_2<0.031408+\delta$. For $\bar q_2$ use the formula
$$
           \bar q_2=\bar q_1+
                     \int_{\bar q_1}^{1+\bar p_2}\frac{ds}{1-F(s)} .
$$
If $\bar q_1$ is already above $1+p_2-e_c$ the lower bound is immediate. Otherwise compare the integrand up to that point with $1/(1-G(s+e_c))$. Omitting its initial segment from $q_1-e_c$ to $\bar q_1$ loses at most the length of that segment. This proves the first line without requiring a bound near the far end of a spatial strip.

For the next lines use $X-e_c>0.0079$ and $X-2e_c>0.00371$. In full detail, the required positive rate in (1) needs only $s$ with $L^9s\ge1+s$. Use $s=X-2e_c-0.00071$ for the third line, which is positive in every row. For the drop when the signs straddle zero one argument is beyond its original endpoint, after translation by $e_c$, by at least $d_{\min}/2-e_c>0.02$. Use (1) at $0.02$ with $k=8$ and monotonicity, so that only central arguments are needed. With the same sign use
$$
             -x-e_g\le F(x)\le F_-(x)\le1-x+e_g
$$
and the geometric bounds with $L_0=1/2-\delta-e_g,\ U_0=1/2+\delta+e_g$ as in LayeredProfile. They give a drop at least $1/2-\delta-2e_g>1/10$.

## 4. Profile and launch parameters

Here are all changes in [LayeredProfile](LayeredProfile.md) at the smaller lower bound $B_0=2^{28}$. Use the four-digit profile with input $F$, starting cost $\bar p_2$ and initial width $\bar d_2=1+\bar p_2-\bar q_2$. Use $r=0.00071$ and $E=2620/B_0$. With $A_0,w_4,Z_4,R=b^3$ in the notation there, we get
$$
 \begin{gathered}
      A_0-w_4>0.0163-\delta-e_c-3(r+E+1/B_0),\qquad A_0<0.13,\\
      w_4<0.00035\quad\text{in row one},\qquad
                          w_4<0.001\quad\text{otherwise},\\
      RZ_4(t/R)>0.000064\quad (0.00071\le t\le R),\qquad
                       Z_4(u)\ge2/b\quad(1/10\le u\le1).
 \end{gathered}                                                     \tag{8}
$$
Use $\bar q_2-1>0.0163-\delta-e_c$ by (7) and UniformRotation. By the two sign areas of [GeometricThreshold](GeometricThreshold.md), $\bar d_2\le(d_{\max}+2e_c)(1+2\delta+2e_g)/4$. The geometric estimates for $F$ follow from those for $G$ with the enlarged range $[L_0,U_0]$, so they persist for the later periodic profiles. Use the seeds $0.044,0.066$ and the respective velocity bounds $0.65+x,0.76+x$ in the descent calculation. The costs remain above $-0.09$. In the first gain take $\min(u,1/2)/11$ by (7). The initial velocity through $0.00071$ in the smallest time unit is at least $1/11$, since the launch argument is at most $\bar p_2+0.00071$ there. The same two-hit count and endpoint minimum prove (8).

For the transfer put $h=0.00048$, $R_*=(1.011\cdot5.25/h+2000)/b$, $\rho=10R_*$, $g=R_*+3021/b$ and $\eta=\eta_2+0.00108$. The arguments before the seam adjustment are inside $[-4.15,4.15]$, including the signed line for which $F\ge1$ by the comparison with $G$ at arguments below $-0.59$. Both speeds are bounded by $5.17$ and multiplication by $\gamma$ gives at most $5.25$. We have $\rho<0.0005$, $g<0.000064$ and $h+\gamma(g+\rho)+1/b<0.00108$. Hence (7) gives the gap assertion of LayeredProfile, Section 3 for either order-two estimate with allowance $1.01$.

For the protection from zero in Section 4 there use the inverse-time reference at $p_1-\beta$ of the initial field $f$. In the first row assume $\eta_2\ge0.0081$ and take $\beta=0.005$, argument allowance $0.00311$ and error $45/\sqrt b+80/b$, as supplied by the frequency calculation in [ClockComparison](../rivers/ClockComparison.md). The argument speed is at most $1.8$ and its variation at most $1+2\delta\le1.12$. In the other rows use the original $f_0$, $\eta_2=0.0054$, $\beta=0.004$, argument allowance $2.2/(2\cdot192)+10/b$ and error $1/(4\cdot192)+3/192^2+280/b$ by the full-period estimate there. The angular cost, error, $\beta$ and $6000/b$ together are less than $\eta_2+r+0.0079$ in each case by the certificate. The margin $0.0079$ is exactly the first comparison of $p_1$ with $\bar p_2$ in the second line of (7).

The first-period end gain before the error is at least $0.73\beta/(1+0.73\beta)$ by $f(p_1)\ge0.407-0.175>0.23$ on the added segment. This leaves more than $0.0003$. The initial speed through $1/5$ is at least $0.407-0.175-1/5>0.03$. Thus the first 4000 periods suffice as in LayeredProfile. Protect through time $0.002$ in units $b^2$ using the same strip from $0.90$ to $0.80$ in height units $b^2$. The fixed-argument lower bound uses $0.407-0.35-2.5/64>0$ and the loss on removing the weights is at most $64/(3\sqrt b)+225/b<0.002$. This covers $\rho+0.00071$ and gives the same positive launch conclusion. $\square$
