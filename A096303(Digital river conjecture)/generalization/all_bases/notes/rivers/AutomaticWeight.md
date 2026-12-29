# An explicit width bound without a table of weights

**Status.** Conditional hand argument at a fixed radix. The choice of weight in [CompactEntrance](CompactEntrance.md) can be made by comparing two affine functions at three points. This removes the list of exponents, widths and points of subdivision. The calculation in [entry_fraction.h](entry_fraction.h) uses only integers.

## 1. Form of the bound

Use the negative stable lift of a nonzero cycle, the rotation orbits, and the hypotheses preceding Section 1 of [HarmonicEntrance](HarmonicEntrance.md). Thus $b\ge128$, $c_i$ is the exact peak threshold on orbit $i$, $g_i$ the first coefficient permitting speed $b$, $c=\min c_i$, $g_*=\min g_i$, and there is common early exit at $C\ge\max c_i$. In particular we retain the upper bound on $g_i-c$ and the two size conditions on $C$ and $c$. Use any $N\ge1$ for which the necessary string of $N$ consecutive failed fast tests in [VariableHeights, Section 1](VariableHeights.md) has been excluded, including the closing condition when it goes around the entire circle. Set
$$
             U=C-c+N+3 .
$$

Take a real number $n\ge q$, where $q,j$ are integers with $q\ge160$ and $5\le j\le q/20$. Choose a real $a\ge2$ and a bound $N_0\ge N$ such that
$$
 \log(1+n)+1+1/a<a,\qquad
 \frac{b}{n}\frac{a}{a+1}\ge\max(13,\log q+4),\qquad
                      n\log(1+n)\le g_*-C .                         \tag{1}
$$
Define
$$
 \begin{split}
 H&=\sum_{h=1}^j 1/h,\qquad
 A=1+\log j+.98/q-(j/q)(4+\log(q/j)),\\
 D(\mu)&=.6615+5\mu/8-2.02/q,\qquad
 V(\mu)=\frac{.694(\mu+2j/q)}{1+H}+\frac{4.5}q,\\
 E_0(\mu)&=\frac{A+\mu}{1+H}-V(\mu),\\
 E_1(\mu)&=\frac{A+\mu+(H-1)D(\mu)}{2H}-V(\mu),\qquad
 E(\mu)=\max(E_0(\mu),E_1(\mu)).
 \end{split}                                                       \tag{2}
$$
One may decrease either affine function by using affine lower bounds. Let $M$ consist of $0,1$ and the intersection abscissa of the two lines if it is unique and interior to $[0,1]$. Suppose $0<E(\mu)<a$ on $M$. Put
$$
 S=\min\left\{
  1-\frac2q,\quad
  \frac{(.38-10/q)(1+H)}{1.388}-\frac{2j}{q},\quad
  \min_{\mu\in M}\frac{a E(\mu)}{a+\mu+(N_0+3)/q-E(\mu)}
               \right\}.                                         \tag{3}
$$

**Width criterion.** If $U<n S$, all starts on the given cycle meet at every fixed nonnegative drift.

Indeed $E$ is affine on each interval cut out by $M$, so for $X=U/n$ we have on the whole unit interval
$$
                    E(\mu)>\frac{X(a+\mu+(N_0+3)/q)}{a+X}.         \tag{4}
$$
It suffices to check the points in (3) since the right side of (4) is also affine in $\mu$.

## 2. Why these two lines suffice

Write $\lambda_0=1/n$, $r_0=e^{-\lambda_0}$ and $L_r=1+\cdots+r^{b-1}$. As in [OrbitWeights, Section 1](OrbitWeights.md), the preliminary weight $r_0^2$ gives strict support at the first unit coefficient $a_i\in[c_i,C]$ on each orbit. In fact $L_{r_0^2}>(1-e^{-26})/(2\lambda_0)>e^2$, $U<n$, and $L_{r_0}\le1+n$. Thus for $p_r=\log L_r/(-\log r)$ one has $U<p_{r_0^2}$ and $2p_{r_0^2}<p_{r_0}\le g_*-C$. The record conclusions of [UnitWeights](../comparison/UnitWeights.md) apply.

On that orbit put
$$
 m=a_i-c_i,\quad z=\lambda_0(C-a_i),\quad
 \lambda=\frac{\lambda_0}{1+z/a},\quad r=e^{-\lambda},\quad
                         \mu=\lambda m .
$$
Then $0\le\mu,z<1$, $b\lambda\ge\max(13,\log q+4)$ and $p_r\le g_i-a_i$. For the last claim use
$$
 \log L_r\le\log(1+n)+z/a
          \le\frac{\log(1+n)+z}{1+z/a}\le\lambda(g_i-a_i)
$$
by (1). Let
$$
         t=(m+2j)/(1+H),\quad y=e^{-1/t},\quad
              k=\lceil.694t\rceil+2,\quad W=2k+4.
$$
One has $t>3$, $\log(2j)-H>.01$ and $\lambda t\le(X+2j/q)/(1+H)<1$ by (3). The inequalities involving $j$ follow at five and then by monotonicity. Hence $m<p_y\le p_r$ as in HarmonicEntrance. In particular
$$
 \frac1{L_y}+2y^k\le\frac1{t(1-e^{-13})}+\frac1{1+2/t}<1.
$$
Also $\lambda W\le1.388\lambda t+10/q<.38$ and $\lambda(m+2)<1$, giving $r^W+r^{m+2}>1+r^b$. This is exactly the input to the delayed-height argument of OrbitWeights, Section 2, giving the terminal alternative on that orbit.

Write $U_i=C-c_i+N+3$. A crossing at any fixed coefficient through $c_i+U_i-1$ from width $W$ by time $U$, in the cell units of OrbitWeights, would give a number $Z$ with
$$
        E(\mu)+V(\mu)\le Z\le
             \lambda(U+U_i)/2+\lambda(W-1)/2 .                     \tag{5}
$$
These are (5)–(6) of OrbitWeights. The proof uses $q\ge160$, $5\le j\le q/20$, $\lambda\le1/q$, $b\lambda\ge\log q+4$, $\lambda U<1$ and $\lambda W<.70$. These hypotheses were checked above. In particular the last argument in the crossing potential is at least $\lambda(b-2-U+U_i)>\log q+1$. Retaining the last term at the first step gives $D(\mu)$ as in that proof.

Set $d=\lambda(c_i-c)$. We have
$$
 \lambda U=X(1-\lambda(C-a_i)/a),\qquad
 \lambda(C-a_i)=\lambda U-\mu-d-\lambda(N+3).
$$
Solving for $\lambda U$ and subtracting $d/2$ gives
$$
 \lambda(U+U_i)/2\le
 \frac{X(a+\mu+(N_0+3)/q)}{a+X},
$$
since $X/(a+X)<1/2$. Also $\lambda(W-1)/2\le V(\mu)$. Now (5) contradicts (4).

This proves the time exclusion through $C+N+2$ on every orbit. The remaining size bounds in [HarmonicEntrance, Section 4](HarmonicEntrance.md) hold because $U/b<1/13$, $W/b<.38/13$, and $g_*-C>2U$. Its physical argument with [WiderGap](WiderGap.md) where required produces the excluded string of $N$ failed tests. This proves the criterion. $\square$

## 3. A choice depending only on $n$

For $257\le b<2^{18}$, $N\le49$ and $160\le n\le b/15$ take
$$
 a=11,\qquad N_0=49,\qquad
 160\le q\le\min(n,16384),\qquad
                  j=\left\lfloor\sqrt q/2+q/160\right\rfloor .
$$
Then $7\le j\le q/20$. The first two conditions of (1) follow from $\log(1+2^{18}/15)+1+1/11<11$ and $\log(16384)+4<15\cdot11/12$. Thus the only speed test is $n\log(1+n)\le g_*-C$.

The implementation takes the largest certified fraction for the integers $q$ through the given limit. If the variable $n$ is interpolated over an interval, choose $q$ at its lower endpoint and retain that same fraction throughout. For the two affine lower bounds, round (2) down separately at $\mu=0,1$, then interpolate linearly. With $x=E_0(0)-E_1(0)>0$, $y=E_1(1)-E_0(1)>0$ for these rounded lines, the intersection is at $x/(x+y)$. The code checks both signs. It rounds the argument in the denominator of (3) up and the interpolated height down. After rounding each candidate fraction down it subtracts one more unit of $10^{-6}$. Consequently the weak test on a stored fraction implies the strict inequality of the theorem.

For clarity, the logarithms in (2) use the integral of $1/u$ on $[1,q]$ or $[1,j]$. The midpoint sum bounds it below, and the trapezoidal sum bounds it above. Use 100 subdivisions on each of the first 31 unit intervals, then one per interval. Round to units of $10^{-9}$ in the indicated directions before summing, then outwards to millionths. Round each term of $H$ in both directions to millionths. Use the upper $H$ in positive denominators for lower bounds, and the lower $H$ in the positive numerator term $(H-1)D(\mu)$ and in the denominator of the upper bound on $V$. All fixed-point products fit in signed 64 bits. In particular $j\le166$, the logarithms and harmonic sums are below 11, and products of two of these quantities in millionths are below $2^{48}$.

These computations derive bounds using only $q$. No search over orbits or record limits is involved in this part.
