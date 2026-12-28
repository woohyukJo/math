# A tapered derivative estimate for the lowest digit

**Status.** Uniform hand argument for $2^{42}\le b<2^{48}$. All numerical bounds below use a [rational certificate](verify_tapered_average.py). This estimate concerns every nonzero stable doubling cycle.

Use $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$ for the fractions $\alpha_i=\{u2^i/m\}$ of a cycle in lowest terms, $\epsilon_i=\lfloor2\alpha_i\rfloor$. Write $P=b/\ell$ for its inverse relative period. The letter $m$ here denotes the reduced denominator.

## 1. Estimate on one time interval

Let $z$ be a Lipschitz function on an interval of length at most one. Suppose $|z'|\le H$ and the derivative is monotone with fixed weak sign on each of at most $M$ consecutive arcs, up to null sets. Assume the total variation of the derivative including jumps is at most $4M$. For any consecutive list of at most $b$ inputs with sample times $i/b$ in this interval,
$$
 \begin{split}
 \frac1b\sum_i f_0(z(i/b)+s)-\frac{C}{\sqrt b}
 &\le\frac1b\sum_i(\epsilon_i-\lfloor z(i/b)+\alpha_i\rfloor)\\
 &\le\frac1b\sum_i f_{0,-}(z(i/b)-s)+\frac{C}{\sqrt b},\quad
                      s=1/2000 .
 \end{split}                                                       \tag{1}
$$
The following columns give choices of the constants. The auxiliary $c$ determines the width of the derivative cutoff.
$$
   \begin{array}{c|rrrrrr}
      H&2&3.1&3.6&4.5&5.5&6\\
      M&1&5&4&4&5&7\\
      c&1&1.75&1.75&1.75&1.75&2\\
      C&335&665&645&700&835&1000
   \end{array}
$$

We use the expansion of [MovingFrequency, Section 1](MovingFrequency.md). Smooth the fractional part to one side for (1). At spatial frequencies $k,-k$ together use
$$
 a(k)=\frac1{\pi k}\min(1,K/k),\qquad K=640,\qquad
 \sum a(k)\le W=2.7,\qquad \sum\sqrt k\, a(k)\le L=32.3 .
$$
Use $a(x)$ by the same formula at every real $x>0$. We have $\int_0^\infty\sqrt x\,a(x)\,dx=4\sqrt K/\pi<L$. For $g=\gcd(k,m)$ let $n_g$ be the period at denominator $m/g$ and $B_g=b/n_g$. Constant exponentials have zero centered part. With $0<|v|\le n_g/2$ in a complete set of time frequencies, put $p=|v|B_g$. Write $A_{k,v}$ for the sum of $\exp(2\pi\mathrm i(kz(i/b)+vi/n_g))$ on the chosen list, divided by $b$. By the reduced complete sum bound of [MovingArgument](MovingArgument.md), the quantity to be bounded after scaling by $\sqrt b$ is
$$
               \sum_{k\le b/80} a(k)\frac{B_g}{\sqrt g}
                                   \sum_{v\ne0}|A_{k,v}|.           \tag{2}
$$
Use the trivial bound two before time expansion on the remaining tail as in MovingFrequency. Its cost after scaling is below one.

## 2. A continuous weight on the phase increments

For $p>2Hk$ use the far estimate of [SlopeAverage](SlopeAverage.md), retaining the factor $1/\sqrt2$ on the endpoint term in MovingFrequency. This gives $1/(\sqrt2 p)+4Mk/p^2$. Summing in (2) gives at most $(49+8M/H)W$.

For $p\le2Hk$ work on the increments of the phase, multiplied by $b$:
$$
     d_i=k u_i+v B_g,\qquad u_i=b\big(z((i+1)/b)-z(i/b)\big).
$$
Omit the last input of the list and each step straddling an arc boundary. Each costs $1/b$ in the normalized exponential sum. On one arc the $u_i$ are monotone with fixed sign. For one of the two signs of $v$, $|d_i|\ge p$ and the monotone first derivative bound is $1/(\pi p)+2/b$. For the other sign use
$$
             L_k=c\sqrt{Hk},\qquad w_i=\min(1,|d_i|/L_k).
$$
On each of the at most two parts of fixed nonzero sign of $d_i$, summation by parts with multiplier
$$
                    w_i/(1-\exp(2\pi\mathrm i d_i/b))
$$
bounds the sum weighted by $w_i$, after division by $b$, by $1/(\pi L_k)+2/b$. Indeed $|d_i|/b\le3H/80\le3/8$. The real part $w_i/2$ is monotone, and the absolute imaginary part $w_i|\cot(\pi d_i/b)|/2$ is monotone in $|d_i|$ and at most $b/(2\pi L_k)$. This uses that $x\cot x$ is decreasing on $(0,\pi/2)$. For the imaginary part the two endpoint terms and the variation sum to at most twice its maximum. Zero increments have zero weight.

Ignoring the terms of size $O(1/b)$ for a moment, the total before the remaining weights $1-w_i$ is therefore at most
$$
        (49+8M/H)W+\frac{4M\sqrt H\,L}{\pi c}+\frac M\pi(10 W+1).
                                                                    \tag{3}
$$
For the middle term use $B_g\lfloor 2Hk/B_g\rfloor\le2Hk$ for the potentially small sign. The last term uses $1+\log(2HK)<10$ and the logarithmic moment $\sum a(k)(\log(k/K))_+<1$ of SlopeAverage. Rounding and the omitted samples in this range cost at most $100/b$ per $(k,v)$, totaling less than one by $4Hk\le24k$ and $\sum_{k\le b/80}k a(k)\le36K$.

## 3. Summing the remaining weights

At each input fix $u=|u_i|\le H$. Use both signs and all positive time frequencies for an upper bound. The taper satisfies
$$
 (1-|ku\mp p|/L_k)_+=
                  \int_0^1\mathbf1_{\{|ku\mp p|< t c\sqrt{Hk}\}}\,dt .
$$
For fixed $t$ put $\beta=tc\sqrt H$. At a fixed divisor $g\mid m$ allow all multiples of $g$ in either of the two intervals
$$
                     |ux-p|<\beta\sqrt x,\qquad
                        ux+p<\beta\sqrt x,\qquad x>0 .
$$
For each nonempty interval $I$ with left endpoint $x_0$, the sum of the weights on these multiples is at most
$$
                        \frac1g\int_I a(x)\,dx + a(x_0).
$$

**The integral terms.** Each integral is nonincreasing in $p>0$. For the second interval this follows from inclusion. For the first at $u>0$ the square roots of the endpoints are
$$
                 \frac{\sqrt{4up+\beta^2}\mp\beta}{2u}.
$$
Both endpoints increase and their ratio decreases. In the coordinate $\log x$ the integrand $x a(x)$ is nonincreasing. This proves the assertion. When $u=0$ both intervals are tails with increasing lower endpoint. The case $t=0$ costs nothing.

We can now replace $B_g$ times the sum at positive multiples of $B_g$ by the integral over $p>0$. At a fixed $x$ the two intervals of positive $p$ have total length $2\beta\sqrt x$, counting both signs. After integration also in $t$, the total in (2) from these terms is at most
$$
                         c\sqrt H\, L\sum_{g\mid m}g^{-3/2}.         \tag{4}
$$

**The endpoint terms.** For the first interval the reciprocal of $x_0$ is at most
$$
             u/p+\beta\sqrt{u}/p^{3/2}+\beta^2/p^2 .
$$
Use the quadratic formula above or the exact value at $u=0$. For the second interval use $\beta^2/p^2$. Now $a(x_0)=\psi(1/x_0)/\pi$ with $\psi(y)=y\min(1,Ky)$ for $y\ge0$. The function is increasing, bounded by $y$ and $2$-Lipschitz. Thus the two endpoint errors together after integration in $t$ are at most
$$
             \frac H\pi\left(\frac1p\min(1,KH/p)
                            +\frac c{p^{3/2}}+\frac{c^2}{p^2}\right).
$$
Write $\mathcal L(y)=2+\log y$ for $y\ge1$ and $\mathcal L(y)=2y$ otherwise. Since $B_g\ge g$, summing over $p$ and $g$ gives at most
$$
 \frac H\pi\left(
       \sum_{g\mid m} g^{-1/2}\mathcal L(KH/B_g)
         +2.7c\sum_{g\mid m}g^{-1}
         +1.65c^2\sum_{g\mid m}g^{-3/2}\right).                     \tag{5}
$$
Here the two numerical sums over positive time indices use $\zeta(3/2)<2.7$ and $\zeta(2)<1.65$. All these estimates hold pointwise in the step slope, so averaging over the samples costs no additional factor.

## 4. The number of prime factors in the time period

We have
$$
     \sum_{g\mid m} g^{-1}<3.5,\qquad
     \sum_{g\mid m} g^{-3/2}<1.62,\qquad
     \sum_{g\mid m}g^{-1/2}\mathcal L(KH/B_g)<52 .                  \tag{6}
$$
Indeed $m$ is odd and has at most twelve distinct prime factors since the product of the first thirteen odd primes exceeds $2^{48}$. The first two inequalities follow from the elementary Euler products.

Write $r$ for the number of distinct primes in $m$ and $\nu(g)$ for the corresponding count in $g$. The order at $m/g$ divides the least common multiple of the group sizes at its prime powers, all even. There are at least $r-\nu(g)$ such powers. Hence
$$
                  B_g\ge g\max(1,2^{r-1-\nu(g)})=:R_g .             \tag{7}
$$
This also holds at $m/g=1$ with period one. Replace the $r$ primes by the smallest $r$ odd primes and allow all their powers. For each exponent vector this only increases $g^{-1/2}\mathcal L(4000/R_g)$, and $KH<4000$. Sum through $g=4000$ by the upper logarithm of MovingFrequency. For larger $g$ bound the tail by $8000/2^{r-1}$ times the tail of
$$
            \sum_g 2^{\nu(g)}g^{-3/2}
                 =\prod_{p}\left(1+\frac2{p^{3/2}-1}\right)
$$
over those $r$ primes. The certificate rounds the product up and subtracts a rounded-down initial sum. It proves (6) for all twelve possible values of $r$.

Equations (3)–(6), plus four for the tail, rounding and telescope, prove (1). The rounded upper bounds before using the allowances $C$ are $330,660,637,695,826,989$.

## 5. Paying for the error in the direction of motion

Assume
$$
                |f_0(z)-(1/2-z)|\le0.05\quad(z\in\mathbb R).        \tag{8}
$$
At every $|A|\le4.23$ the period assertion (4) of [TransportCost](TransportCost.md) holds at order two with displacement error $1.003$ and
$$
       \eta_2=\begin{cases}0.00250&2^{42}\le b<2^{44},\\
                            0.00155&2^{44}\le b<2^{48}.\end{cases}  \tag{9}
$$
The reference $Y$ there solves the periodic rotation rule with input $f_0$. A sample estimate has error $E=C/\sqrt b+200/b$ and argument shift $s_0=1/2000+10/b$ accounting for the movement over one step. Use $z(t)=A+\{t\}-Y(t)$ plus a constant within each period.

Put $a=|A-1/2|$. For $a\le1.05$ use the column $H=3.1$, $M=5$. In fact the path $Y$ is first nondecreasing and then nonincreasing on one time period, with total variation at most $a+0.05+3/4<2$ by (8). It meets at most three integer heights counting multiplicities on the two monotone parts, so has at most four open visits. There is at most one nontrivial waiting interval. While waiting at an integer at local time $t$, $f_0(A+t)\le0$ almost everywhere. An upward departure later would require $A+t\le p_0$ at departure, where $p_0$ is the positive threshold of $f_0$. This is impossible since time increases strictly. A downward departure requires $A+t-1\ge q_0$ at departure, where $q_0$ is the negative threshold. After such a departure every velocity is strictly negative. The departure conditions follow by considering one-sided neighborhoods of the integer. The derivative on each open visit is monotone with fixed weak sign as in [SlopeAverage, Section 2](SlopeAverage.md), and is one for $z$ at a wait. Its variation is at most $2.1$ on each arc and $1.1$ across a boundary.

For $a>1.05$ the reference height is monotone with no waits and variation at most $a+0.55$. Since $|1-Y'|\le |A+0.5|+1.05\le\min(a+2.05,5.78)$, we may use the next four columns in succession for
$$
       1.05<a\le1.55,\qquad 1.55<a\le2.4,\qquad
                 2.4<a\le3.4,\qquad 3.4<a\le4.73 .
$$
Indeed the number of open visits is at most the integer part of the variation plus two. The derivative variation has the same estimate as above.

For $a\le1.55$ use the two upper derivative bounds
$$
     1-Y'\le V_z=(1.55+A)_+,\qquad
          Y'\le V_y=(1.55-A)_+ .
$$
Choose angular separation $\theta=V_z E+5/b$, vertical separation $r=V_y E+20/b$ and adverse interval width
$$
       W_*=(2.11+\mathbf1_{\{V_y>0\}})E .
$$
It suffices to take $\eta_2\ge s_0+r+W_*+\theta$. On a proposed crossing of $[r,r+W_*]$, the argument comparison of TransportCost uses $z\mp(\theta+s_0)$ and the vertical floors shifted by $V_y E$. The allowance $20/b$ absorbs the change during a step. In the lower comparison the surplus is the sum of
$$
     f_0(\xi-\theta)-f_{0,-}(\xi),\qquad
                 \lceil Y\rceil-1-\lfloor Y-V_y E\rfloor
$$
with $\xi=A+t-Y$ now using **unwrapped time**. In the upper comparison use $f_0(\xi)-f_{0,-}(\xi+\theta)$ and $\lfloor Y+V_y E\rfloor-\lfloor Y\rfloor$. Both use the integer translation of $f_0$. If $V_y=0$ use no spatial term. For the lower comparison in that case use $m_i\le\lceil Y\rceil-1$ by the strict positive gap.

On an excursion of duration $T$ the angular integral is at least
$$
                           E(\Delta\xi-0.10).
$$
Indeed for $V_z>0$ use only angular separation $V_z E$, multiply that nonnegative difference by $\xi'/V_z\le1$, and integrate its primitive along the path. On a jump level of either argument the derivative of $\xi$ vanishes almost everywhere on that level. For any positive separation $d$ the primitive of $f_0(v-d)-f_0(v)$ is $dv$ plus a periodic correction of oscillation at most $0.10d$. This follows by integrating $f_0(v)+v-1/2$ on a moving interval of length $d$ and using (8). The same holds for the other sign. If $V_z=0$ the desired bound is nonpositive. Likewise for $V_y>0$ the spatial integral is at least $E(\Delta Y-1)$ by multiplying by $Y'/V_y\le1$. Here the primitive of the indicator within distance $V_y E$ on one side of an integer is linear with that slope plus a correction of oscillation at most $V_y E$. When $V_y=0$ use $\Delta Y\le0$.

There are at most $T+2$ time periods in the estimate and $\Delta Y+\Delta\xi=T$. Thus the potential adverse increase is strictly below $W_*$. The total cost in addition to $s_0+25/b$ is at most $6.21E$ both when $V_y>0$ and when it vanishes.

For $a>1.55$ use the directed spatial comparison at the end of Section 4 of TransportCost with $V_y=a+1.05$, minimal slope in the chosen direction $a-0.55$ up to additive $1/8$, and the assigned error $E$. The width and vertical shift together cost at most
$$
                        (3.01+2.725/(a-0.55))E+20/b .
$$
This follows from integrating $\{t\}-1/2$ as in SlopeAverage. In every case the gap bound is below $0.003$, giving the displacement allowance stated above. The checks give (9).

The first column of (1) applies separately to the inverse-time reference at $p_1-r$ for $0<r\le0.01$ and to an affine argument of slope zero or one. This uses (8) and the same argument as in SlopeAverage. $\square$
