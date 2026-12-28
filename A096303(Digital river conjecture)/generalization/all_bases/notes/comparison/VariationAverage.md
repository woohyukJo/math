# Phase averages controlled by the total variation of the slope

**Status.** Uniform analytic estimate with a [rational certificate](verify_variation_average.py). Here $2^{38}\le b<2^{42}$. We use the full duration of a comparison excursion, including its integer time boundaries. The endpoints of the Fourier sums are charged only twice.

Take the fractions $\alpha_i$ of an arbitrary nonzero stable doubling cycle. Use $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$ and $\epsilon_i=\lfloor2\alpha_i\rfloor$ as in [TaperedAverage](TaperedAverage.md). Consider a real Lipschitz function $z$ on an interval containing a consecutive list of observation times $i/b$. Let $T$ be the number of samples divided by $b$. Assume $|z'|\le H\le6$ with total variation of the derivative at most $V$, in the sense of a representative up to a null set. Constants added to $z$ are allowed.

## 1. The estimate

For $s=1/1000$ the two bounds of TaperedAverage, (1), hold on this list with the error
$$
 \frac{(A_c+1)T+B_c V+C_c+8}{\sqrt b},\qquad
 \begin{split}
 A_c&=2\cdot79c/3+14H,\\
 B_c&=\frac{1.01}{2\pi}\left(\frac{158}{c}+
                                    \frac{14H}{c^2}\right)+0.01,\\
 C_c&=2W+\frac{62.5 W+2H L/c}{\pi},\\
  &1\le c\le3,\qquad W=2.5,\qquad L=22.8 .
 \end{split}                                                       \tag{1}
$$
The bound allows for the conversion to the displacement of a comparison path in (8) of [TransportCost](TransportCost.md) as well, with $s$ increased by $10/b$ for sample variation. There the final integral is bounded by eleven per unit time. For this use take $T$ to be the duration of the entire requested interval and $V$ its variation bound.

As in TaperedAverage write $m$ for the reduced odd denominator, $g=\gcd(k,m)$ at spatial frequency $k$, $B_g=b/n_g$ for the period $n_g$ at denominator $m/g$, and $p=|v|B_g$ at nonzero time frequency $v$. Use $K=320$ and $a(x)=\min(1,K/x)/(\pi x)$ for $x>0$. In particular
$$
       \sum_{k\ge1}a(k)\le W,\qquad
       \int_0^\infty\sqrt x\,a(x)\,dx\le L .
$$
We use (2) of TaperedAverage with $k\le b/128$. The tail before time expansion costs at most $2T\sqrt b K/(\pi\lfloor b/128\rfloor)$ in the normalization where each error is multiplied by $\sqrt b$. This is less than $T/2$.

## 2. A band of derivative values

For $|u|\le H$ and $\beta>0$ define
$$
  \mathcal M_\beta(u)=
      \sum_{k\le b/128} a(k)\frac{B_g}{\sqrt g}
                     \sum_{v\ne0}\mathbf1_{\{|ku+v B_g|\le\beta\sqrt k\}} .
$$
As usual constant exponentials are omitted. We claim that
$$
                        \mathcal M_\beta(u)\le79\beta+14H .         \tag{2}
$$
Use the two intervals of Section 3 of TaperedAverage at $|u|$ and $\beta$, this time including endpoints. The integral part costs $2\beta L\sum_{g\mid m}g^{-3/2}$, by the same order of summation. For the endpoint part, the first multiple is also at least $g$. Therefore the two endpoint bounds combined at $p$ are at most
$$
 \frac1\pi\left[
     \frac H p\min(1,KH/p)+\frac{2\beta\sqrt H}{p^{3/2}}+
       \min(1/g,2\beta^2/p^2)+\min(1/g,\beta^2/p^2)
             \right].
$$
Indeed for $\psi(y)=y\min(1,Ky)$ use both the bound $1/g$ and the $2$-Lipschitz estimate at the first endpoint. At the second use $\psi(y)\le y$. The integral on the positive axis of $\min(1/g,a^2/x^2)$ is $2a/\sqrt g$. Thus a bound on the coefficient of $\beta$ is
$$
  2L\sum_{g\mid m}g^{-3/2}
       +\frac1\pi\left(5.4\sqrt6\sum_{g\mid m}(gB_g)^{-1/2}
                                    +4.83\sum_{g\mid m}g^{-1}\right).
                                                                    \tag{3}
$$
The coefficient of $H$ is at most $\pi^{-1}\sum_{g\mid m}g^{-1/2}\mathcal L(1920/B_g)$ with $\mathcal L$ of TaperedAverage.

The integer $m$ has at most eleven distinct primes. At a fixed count $r$ replace the primes by the first $r$ odd primes and allow all their powers. For the middle sum in (3), (7) of TaperedAverage gives the smaller of the product for $\sum 1/g$ and
$$
                     2^{-(r-1)/2}\prod_{p}\left(1+\frac{\sqrt2}{p-1}\right).
$$
Use the other products and finite sums of that note at the **same** value of $r$. The checks give (2). These divisor calculations also apply when the denominator has a factor of high multiplicity.

## 3. Summation by parts over the full list

Except at the last index write $u_i=b(z((i+1)/b)-z(i/b))$ and $d_i=ku_i+vB_g$. Thus $|d_i|<0.55b$ and $\operatorname{Var}(u_i)\le V$ by averaging the derivative on equal-length intervals. Let $h=c\sqrt k$ and decompose each summand of the exponential sum with weights
$$
            w(d)=\min(1,d^2/h^2),\qquad 1-w(d).
$$
The remainder $1-w(d_i)$, summed absolutely as in (2), is bounded per time unit by
$$
                   \int_0^1 2t\,\mathcal M_{ct}(u_i)\,dt
                               \le A_c .
$$
This denotes a pointwise bound before summing the samples with factor $1/b$. In particular the estimate has no count of monotone arcs.

For the weighted part use the summation-by-parts multiplier
$$
              G(d)=\frac{w(d)}{b(1-\exp(2\pi\mathrm i d/b))},
                                 \qquad G(0)=0 .
$$
All sums in this calculation include the factor $1/b$. We have
$$
 |G(d)|\le \frac1{2\pi\max(h,|d|)}+\frac1b,\qquad
 |G'(d)|\le \frac{1.01}{2\pi\max(h,|d|)^2}+\frac{10}{b^2}
                                                        \quad\text{a.e.} \tag{4}
$$
For the first use the real part $w/(2b)$ and the imaginary part $w\cot(\pi d/b)/(2b)$. For the second, separate the imaginary leading term $w/(2\pi d)$. Its absolute derivative is $1/(2\pi\max(h,|d|)^2)$. On $|x|\le1.8$,
$$
                  0\le1/\sin^2 x-1/x^2\le2
$$
by $|\sin x|\ge |x|(1-x^2/6)$ and continuity at zero. Thus the remaining cotangent term before weighting has derivative bounded by $\pi/b^2$ and size at most $\pi|d|/b^2$. Multiplying by $w$ and differentiating costs at most $3\pi/b^2$ in total for that remainder. The real derivative on $|d|<h$ costs at most $1/(bh)$, absorbed into the factor $1.01$. These estimates also give absolute continuity at zero and at the two truncation points.

For a fixed $k$, the contribution at either endpoint from the $1/b$ term costs at most one after multiplication by $B_g$ and summation in $v$. In the remaining part of the first bound in (4), one time sign has denominator at least $p$. For the other use $1/h$ through $p\le2Hk$ and
$$
                  1/(p-Hk)\le1/p+2Hk/p^2
$$
beyond that. The two harmonic sums and the tail cost at most $2(1+\log b)+2<62.5$, and the short range costs at most $2Hk/h$. These are the terms of $C_c$ after charging both endpoints and using $\sum\sqrt k\,a(k)\le L$.

For the variation term integrate $k|G'(ku+vB_g)|$ in $u$ between each consecutive pair $u_i,u_{i+1}$. At each value of $u$ on this segment,
$$
 \frac{k}{\max(h,|ku+vB_g|)^2}
    =\frac1{c^2}\int_0^1 2t\,
             \mathbf1_{\{|ku+vB_g|\le(c/t)\sqrt k\}}\,dt .
$$
Consequently the main term of (4) costs at most $1.01(158/c+14H/c^2)/(2\pi)$ per unit variation by (2). The second term costs at most $10\sum k a(k)/b<0.01$ on this range. This proves the bound $B_c V$. The last sample can be discarded directly before time expansion at cost at most $1/b$ in the original units. The telescope and the conversion of the two partial time steps cost below $200/b$, and replacing the count multiplier in the final integral costs at most $11T/b$. Together with the tail bound these fit the added $T+8$ after scaling. This proves (1).

## 4. Total variation along the rotation reference

Assume $|f_0(z)-(1/2-z)|\le0.05$ for all real $z$. Take a reference path $Y$ at cost $A$ for the rotation with input $f_0$, and put
$$
      \xi=A+t-Y,\qquad \zeta=\xi',\qquad
        |\,\zeta\,|\le H=|A+0.5|+1.05 .
$$
The argument is **unwrapped**. At noninteger heights we may write
$$
   \zeta=U+\lfloor Y\rfloor-\lfloor t\rfloor,\qquad
          1-f_{0,-}(\xi)\le U\le1-f_0(\xi).                        \tag{5}
$$
At integer heights replace the height floor by a value in $[Y-1,Y]$. This follows from the integer translation of $f_0$. Since $1-f_0$ is nondecreasing, on an increasing part of $\xi$ the selected $U$ increases, and its total increase is at most $\Delta\xi+0.1$. The analogous bound holds on a decreasing part. On a constant subinterval $\zeta=0$, so in an open height strip the selected value in (5) is constant between time seams. A time seam or a crossing of height on such a constant subinterval would require a jump of at least one in the allowable values of $U$, impossible since their width is at most $0.1$, unless both floors change by the same amount. Thus the same variation assertion includes constant portions. We use one-sided representatives up to null sets.

Here are bounds $\operatorname{Var}(\zeta)\le vT+e$ on any interval of duration $T$:
$$
 \begin{array}{c|rr}
       &v&e\\\hline
     A\le-0.55&2.5-2A&4.95\\
     -0.55\le A\le0.5&3.6&7.15\\
     A\ge0.5&2A+2.1&4.65 .
 \end{array}                                                       \tag{6}
$$
There are finitely many arcs to consider on each bounded interval by [SlopeAverage, Section 2](SlopeAverage.md). Indeed $Y$ first increases and then decreases on a single time period, and $\zeta$ is monotone of one weak sign on each open-strip visit within that period. Either monotone part of the height can have zero length. We give the details of the jumps to avoid counting every visit at full cost.

**When $A\ge0.5$.** We have $Y'\le1$ since $f_{0,-}(1/2)=0$ and the rule allows arguments no smaller than $-1/2$. Here the equality follows from doubling invariance and absence of a dyadic point on the stable cycle. No integer can be left upwards. Just above the integer this would require an argument below $1/2$, impossible by $Y'\le1$ since the departure, including a departure at an integer time. Therefore $U$ is nondecreasing. On noninteger height portions the positive variation of $\zeta$ is bounded by that of $U$.

The same charge covers passages through integer heights, with an additional one for a possible final wait. To see this, a wait has $\zeta=1$. On departure the path must go below the integer. If it arrived from below, the incoming value of $\zeta$ is at most one and the outgoing value is at least one. Both positive changes together are at most the increase of $U$, since the open-strip floor is the same and the time floor can only increase. If it arrived from above, only the departure may give positive change. During the wait (5) holds with height term at least $Y-1$, the value in the outgoing strip. Comparing to an interior point of the wait proves the same charge. This includes an initial wait. Isolated downward crossings only decrease the height term. A final change to the value one costs at most one since $\zeta\ge0$.

We have $\operatorname{osc}\zeta\le2.1$ from the velocity bounds, so total variation is at most $2(\Delta\xi+0.1+1)+2.1$. Also $\Delta\xi\le(A+1.05)T+1/8$ by integrating $1-Y'\le A+0.55+\{t\}$. This proves the last row.

**When $A\le0.5$.** No integer can be crossed downwards. Just below that integer the argument is strictly below $1/2$ for a sufficiently small one-sided neighborhood of each possible departure time, using the right time value at a seam. In one time period the portions with negative $\zeta$ occur on a single nonincreasing part of $\xi$, possibly with intervening flats. Indeed an open-strip visit with positive $\zeta$ continues with positive $\zeta$ until an integer height or the time boundary. An upward crossing increases the floor by one, larger than any possible loss at a jump of $U$. A contact interval has $\zeta=1$ and lasts to the time boundary if the path is to leave upwards, by the waiting argument of TaperedAverage. Once positive, $\zeta$ therefore cannot become negative within that time period.

The negative variation on these nonincreasing parts is at most $\int(-\zeta)_++0.1$ per part, with the integral on that part, by (5) since the height floor can only increase. The remaining negative variation within one piece of a time period, including its right seam if interior, is at most $1.1$. Indeed a time seam alone decreases the time contribution by one and a simultaneous change of $U$ costs at most $0.1$. An integer wait approached from below cannot contribute a decrease on arrival. If a wait is approached from above, a decrease to one and the later decrease on leaving upwards at the seam cost at most $1.1$ together. The incoming value is at most $A+0.55+\{t_{\rm in}\}$, using the left time fraction, while the outgoing value from above the same integer is at least $A+0.45$. This also bounds the isolated contact case. If the wait continues, count only the first decrease. A partial interval beginning inside a wait uses that a wait requires $A\ge-0.55$, so departure at a seam costs at most $1.1$. These statements give
$$
          \operatorname{Var}_-(\zeta)\le
                  \int(-\zeta)_+ +1.2(T+2).
$$
For $A\le-0.55$ the height is nondecreasing, with strictly positive speed inside a period by $Y'\ge0.45-A-\{t\}$. There are no waits and the $1.1$ charge applies only at actual seams. Replace $1.2(T+2)$ by $0.1(T+2)+1.1(T+1)$.

Finally $(-\zeta)_+\le (0.55-A-\{t\})_+$. The integral of the right side is bounded by $T$ times its period mean plus $1/8$. For example the rise of the centered primitive up to any local time $s$ is at most $s(1-s)/2$ by comparing the two complementary averages of this decreasing one-Lipschitz function. The mean is at most $0.6$ for $-0.55\le A\le0.5$ and equals $0.05-A$ for $A\le-0.55$. Use $\operatorname{Var}\le2\operatorname{Var}_-+2.1$ to obtain the first two rows of (6).

## 5. The first integer comparison

For $|A|\le4.23$ and the hypothesis on $f_0$ in Section 4, the conclusion (4) of TransportCost at order two holds with displacement error $1.003$ and tolerance
$$
   \eta_2=\begin{cases}
               0.00290&2^{38}\le b<2^{40},\\
               0.00195&2^{40}\le b<2^{42}.
           \end{cases}                                             \tag{7}
$$
We describe the argument in detail because charging (1) separately on each period would give weaker constants.

Choose $H,v,e$ as in (6) and $c$ as in the following table, using the maxima over each cost interval. For the interval beginning at $0.5$ use the last case of (6). Write
$$
       R=A_c+1+B_c v,\qquad J=C_c+8+B_c e .
$$
The last column gives an upper bound in scaled units on the extra shift after the angular and vertical comparisons.
$$
 \begin{array}{rr|rrrr|r}
 A_{\min}&A_{\max}& H&v&e&c&\text{bound}\\\hline
 -4.23&-3&4.8&11&5&3&775\\
 -3&-2&3.6&8.5&5&2.6&814\\
 -2&-1.25&2.6&6.5&5&2.2&917\\
 -1.25&-0.975&1.8&5&5&1.9&934\\
 -0.975&-0.55&1.53&4.45&5&1.8&928\\
 -0.55&0.5&2.05&3.6&7.2&1.8&950\\
 0.5&0.65&2.2&3.4&4.7&1.7&908\\
 0.65&1&2.55&4.1&4.7&1.8&921\\
 1&2&3.55&6.1&4.7&2.3&844\\
 2&4.23&5.8&10.56&4.7&3&788
 \end{array}                                                       \tag{8}
$$
On any proposed excursion of the adverse gap use the reference argument $\xi=A+t-Y$ plus a constant over the **whole** excursion. The floor $\lfloor t\rfloor$ of (3) of TransportCost is restored after summation by $f_0(z+1)=f_0(z)-1$. This is legitimate even at many time seams, as the original count $k_i$ is unwrapped. Thus the displacement error in the integral estimate of TransportCost is at most $R_0 T+J_0$ where $R_0=R/\sqrt b$, $J_0=J/\sqrt b$ and $T$ is the duration. All use of the displacement estimate has final integrands bounded by eleven after restoring the integer terms.

Use the surplus primitives in Section 5 of TaperedAverage. An angular separation $V_z u+5/b$ with $1-Y'\le V_z$ yields integral at least $u(\Delta\xi-0.1)$. Likewise a vertical separation $V_y u+20/b$ at $Y'\le V_y$ yields at least $u(\Delta Y-1)$ when $V_y>0$. With $u=0$ retain the indicated step allowances. The monotonicity and height floor comparison use these separations at every full step. More explicitly, if the adverse gap is between $r$ and $r+W_*$ and the required angular separation is $\theta$, use the argument $\xi\mp(\theta+s+10/b)$ in (1). It suffices to have $\eta_2\ge s+10/b+r+W_*+\theta$.

There are three choices, each with an additional $1/b$ in $W_*$ for strictness.

* For $-0.975\le A\le0.65$ use both separations with $u=R_0$, $V_z=1.55+A$, $V_y=1.55-A$, taking $r$ equal to the vertical separation. Use $W_*=J_0+1.1R_0+1/b$. Then $\Delta\xi+\Delta Y=T$ pays the entire duration term.
* For $A\ge0.65$ we have $\Delta\xi\ge(A-0.05)T-1/8$, by integrating $1-Y'\ge A-0.55+\{t\}$. Use only the angular surplus, with $V_z=1.55+A$ and $u=R_0/(A-0.05)$. Take $r=20/b$ and $W_*=J_0+0.225u+1/b$.
* For $A\le-0.975$ we have $\Delta Y\ge(-A-0.05)T-1/8$. Use only the vertical surplus, with $V_y=1.55-A$ and $u=R_0/(-A-0.05)$. Take $\theta=5/b$, $r=V_y u+20/b$ and $W_*=J_0+1.125u+1/b$.

In the three cases the last column of (8) bounds $J$ plus $R$ times the respective factor
$$
               4.2,\qquad 1+\frac{1.725}{A-0.05},\qquad
                         1+\frac{2.725}{-A-0.05}.
$$
The script rounds up using the worst endpoint of each interval. All entries are less than 980. Thus $s+980/\sqrt b+100/b$ suffices and the gap is below $0.003$. This proves (7).

For the inverse-time reference beginning at $p_1-r$, $0<r\le0.01$, on a single period, the argument has $H\le2$, $V\le1.1$. Indeed it is constant or nondecreasing, and the slope varies by at most its range of arguments plus $0.1$. Use $c=1$ to obtain displacement error below $210/\sqrt b$ at the same allowance $s+10/b$. An affine argument of slope zero or one also has this estimate. $\square$
