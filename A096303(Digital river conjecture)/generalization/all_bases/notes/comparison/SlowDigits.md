# Moving the slow digits before taking a time average

**Status.** Hand comparison lemma with [rational checks](verify_slow_digits.py). It applies before the phase lists in [BandEntrance](../rivers/BandEntrance.md). Its numerical input concerning a cycle is the price of [OrbitAverages](OrbitAverages.md) or any better bound in the same discounted integral.

The fastest clock has period one in time units of $b$ steps. In a profile with four fractional parts, three additional clocks have periods $b,b^2,b^3$. We keep the fastest clock exact and average the three slower staircases over 184 fast periods. Translating both time and space by integers preserves the fastest fractional parts. The cost of moving the three others is less than $369/b$. This lets us use the discounted correction directly on the whole profile, without passing through a first rotation velocity and then approximating the slowly changing cost on short intervals.

## 1. Statement

Let $B=2^h\le b<2B$, $20\le h\le22$, $D=b-1$, and fix a nonzero label with negative stable phase list $\alpha_i$, period $\ell$ and $P=b/\ell<56$. Use $R_0=\lfloor\sqrt b\rfloor$, $r=1/(6R_0)$, $N=120$, $\sigma=3/2$. Let $\delta$ be the upper bound (4) of OrbitAverages, with $R_0$ there in place of $R$ and cofactor $(b-1)/m$ for the reduced denominator $m$. As in [BandEntrance, Section 3](../rivers/BandEntrance.md), the frequency bounds hold with $R_0\ge512$, $Pr<1/2$ and $2\sigma N\le1/(\pi r)$.

Put
$$
  E_r=r/3+5.1r^2,\qquad p_0=\delta+5.1r+E_r+25/b,\qquad
    \boxed{\qquad \eta=p_0+380/b .\qquad}                           \tag{1}
$$
Suppose $\eta\le.020$ and $g_*/b>1/2-\beta$ where $g_*$ is the least first coefficient of speed $b$ on the rotation orbits. Write $N_0$ for a sufficient forbidden length in [CircularReturns](../rivers/CircularReturns.md). Set
$$
 \begin{aligned}
  u&=1744,\ 1989,\ 2256\quad\text{at }h=20,\ 21,\ 22
                              \quad\text{respectively},\\
  W&=2\eta+u/B+(N_0+100)/b,\\
  G&=.512-\beta-\eta-(2u+410)/B-122/b .
 \end{aligned}                                                       \tag{2}
$$
Then the common exit coefficient $C$ and least finite-peak threshold $c$ in BandEntrance satisfy the size and entrance requirements there, with
$$
       (C-c+N_0+3)/b\le W+t,\qquad
         (g_*-C)/b\ge G+15t,\qquad 0\le t\le.0015                  \tag{3}
$$
for some $t$. As usual the remaining condition is the scalar weight test of that note.

## 2. Comparing the second return with the second rotation

Use the unwrapped returns $Y_j$ of [DigitProfile](DigitProfile.md) with input $f(x)=1/2-x$. Write $a_j,w_j,Q_j=1+a_j-w_j$ for their costs, rounded heights and endpoints. Separately write $p_j,d_j,q_j$ for the sign data of $R^j f$ in [RotationIteration](RotationIteration.md). In particular
$$
   a_1=p_1=\frac{1}{\exp(1)-1}-\frac12,\quad
   w_1=d_1=p_1+.5-\log(1.5+p_1)<.124,\quad .958<q_1<.959 .
$$
Write $V=Rf$. By [UniformRotation](UniformRotation.md),
$$
            .0314<p_2<.031408,\qquad q_2-1>.0163 .
$$
We will use the following bounds for the actual return at two digits.
$$
              .028<a_2<.035,\qquad Q_2-1>.012,\qquad w_2<.023 .      \tag{4}
$$

### An inverse-time estimate

Let $y=Y_2$, $z=a_2+t-y(t)$ on $[0,1]$. By (5) of DigitProfile we may assume $a_2>-.05$, using the ascent count below. We have $a_2\le z\le a_2+1$ since $0\le y\le t$. On the inner scale the cost is exactly $z$. For any interval of duration $T$ with $l\le z\le h'$,
$$
             TV(h')-\epsilon\le\Delta y\le TV(l)+\epsilon,
                          \qquad\epsilon=7/(4b).                    \tag{5}
$$
Indeed compare with the constant costs by order on the inner scale. The affine rotation has a single velocity at each cost by uniqueness and integer translation as in UniformRotation. On every integer number of inner periods, at arbitrary initial clock fraction, the discrepancy is at most one inner unit by [ShiftedSeams, (1)](ShiftedSeams.md). For a constant cost $x$ the derivative lies between $-.5-x$ and $1.5-x$, and $-x\le V(x)\le1-x$ by [LayeredProfile, (2)](LayeredProfile.md). Round the duration to the nearest whole period, extending the constant-cost comparison if necessary. The partial period costs at most $.75$ inner units. This proves (5), also by limits if one uses strict cost separation. Since $V(x)\le(.5-x)_+$, we have $\Delta z\ge.45T-\epsilon$.

Put $\phi=1/(1-V)$ on the needed arguments, and $B_1(z_0)=\int_{z_0}^{1+z_0}\phi$. We have $B_1(p_2)=1$. On $[.028,.035]$, $V(x)\ge1/4$ and $V(x+1)\le-1/4$. Indeed the two expansion tests of [FirstDrop](FirstDrop.md) hold with factor $1+1/(.5+p_1)$ at radius $.045$ for four periods. In the same way $V(.97)\le-1/7$ at radius $.010$. Thus $B_1$ decreases at rate at least $4/3-4/5=8/15$ on the displayed interval.

Partition $[0,1]$ into lengths $s=1/2000$ on $[0,.06]$ and $[.92,1]$, keeping $[.06,.92]$ intact. Use the first times at which $z-a_2$ reaches the successive partition points. These include exactly 0 and 1 as the initial and final times. On a part from $v$ to $v'$ the argument remains between $a_2+v-\epsilon$ and $a_2+v'$ by (5).

* If $a_2\le.028$, the duration is at least $(v'-v-\epsilon)\phi(.028+v')$.
* If $a_2\ge.035$, the duration is at most $(v'-v+\epsilon)\phi(.035+v-\epsilon)$.

Both follow from (5) and monotonicity. In each case the middle contribution uses $\phi=1$ throughout the trial interval, including the shift on the left. On all trial arguments $.65<\phi<1.91$ by the affine bounds $-(x-.5)_+\le V(x)\le(.5-x)_+$. Hence the error in the corresponding direction from $B_1(.028)$ or $B_1(.035)$ is at most
$$
         1.26(s+\epsilon)+\epsilon(120\cdot1.91+161)<.001284 .
$$
For the first term integrate the difference between the monotone function and its translate by $s+\epsilon$. Both duration tests contradict the rate $8/15$ and the bound on $p_2$.

From a maximum of $y$ to its final zero use the lower time bound through the remaining argument levels. Replace $\phi$ by $\min(1,\phi)$, equal to one through $q_1$. Only the last $.08$ can require subdivision, into at most 160 pieces, with one preceding part. The maximum height, after rounding, is therefore bounded by
$$
       w_2\le\int_{q_1}^{1+a_2}(1-\phi(x))\,dx
                           +.35s+161\epsilon+1/b .
$$
Indeed the rise of $z$ on this portion equals its duration plus the unrounded height. At $a_2=p_2$ the integral would be $d_2$. The function $x\mapsto x-\int_{q_1}^{1+x}(1-\phi)$ increases with slope at most one here. Thus $Q_2-1>.0163-(.031408-.028)-.35s-161\epsilon-1/b>.012$. This proves (4).

## 3. Completing the four-digit profile

Use the ascent test of [DigitProfile, Sections 3 and 6](DigitProfile.md) in units $1/B$, with 32 subdivisions at each depth down to $2^{5-h}$. The initial gain at $v\le1$ is $v/(2+v)$ by [AlignedEntrance](../rivers/AlignedEntrance.md), using the unit drop of $f$. For the successive return reductions take
$$
                r_2=68/B,\qquad r_3=405/B,\qquad r_4=u/B .
$$
At each of the three levels the [integer count](verify_slow_digits.py) gives $s'+n/b<r_j-2/D$ for a trial reduction $s'$ and a first hit in $1\le n<b/500$ smaller periods. At the last level take the same reduction $\tau=u/B$ for the launch $Z$. The inequalities constructing the returns are strict since $q_1>.958$ and (4) and the endpoint bounds below keep each cost well above $-.5$.

For the descending velocities use [InverseSeams](InverseSeams.md) and (11) of DigitProfile. The following are upper bounds for the magnitudes on successive intervals starting just above $Q_j$. Each entry gives the right endpoint in the excess variable and its bound.

| Level | First | Second | Third | Fourth |
|---|---|---|---|---|
| 1 | $(.125,1/2)$ | $(.55,1)$ | $(1,1.5)$ | |
| 2 | $(.023,1/3)$ | $(.12,1/2)$ | $(.33,1)$ | $(1,1.6)$ |

For level one, (1) of InverseSeams applies with $\Psi(v)=\log(1+v/(1.5+p_1))$ and $K\le d_1$. In the tests for two and one time seams it suffices to use the respective right endpoints since $\Psi'\le1$. The last bound on each level follows from $M_j(s)\le Q_j+s-.5$ by the exponential estimate in DigitProfile applied to the affine field, using $Q_j+s>.5$. With the first row, the first three iterates of the inverse integral minus $100/b$ at one exceed $.124$ plus $.33,.12,.023$ respectively. With the second row the third iterate exceeds $.023+.006$. Four cells are sufficient with the loss $100/b$, by [RoundedDescent, (1)](RoundedDescent.md) with speed bound 10. Thus the next descending speed is at most $1/3$ through $.006$.

With $\varepsilon=25/b$ we have, at $j=2,3$,
$$
      y_j=1+a_{j+1}-Q_j\in[-r_{j+1},w_j],\qquad
             w_{j+1}\le (y_j)_+/4+\varepsilon .
$$
This is (7) of InverseSeams, which needs only one constant speed bound through $w_j$ for each height estimate. In particular $w_3<.006$. Reading the last two inequalities backwards gives, for $t=(w_4-2\varepsilon)_+$,
$$
       0\le t\le.0015,\qquad w_4\le t+50/b<.00155,\qquad
        Q_4-1\ge.012-r_3-r_4-50/b+15t.                            \tag{6}
$$
Indeed if $t>0$ then $y_3\ge4t+4\varepsilon$ and $y_2\ge16t+12\varepsilon$. Use $Q_{j+1}-Q_j=y_j-w_{j+1}$. If $t=0$ use $y_j\ge-r_{j+1}$ directly.

### Clearance for a translated launch

Write $R=b^3$, $L=184$, $a=a_4$, $w=w_4$. We have $a-w-\tau>.008$. The one-hit launch satisfies
$$
                     Z(v)>1/b+12L/R\qquad(.995\le v\le1).           \tag{7}
$$
By (7) of DigitProfile it is bounded below by $1/b+Y_4(v-n/b)$ for the hit count $n$ above. On $.99\le t\le1-100L/R$, $RY_4(t)$ cannot be at most $12L$. Indeed while it remains below $14L$ the cost seen by the fastest rotation is at least $.008+.99-14L(b^{-1}+b^{-2}+b^{-3})>.97$. By (5) in fast units the height on any such interval increases by at most $-T/7+7/4$. It cannot reach $14L$ and would become negative within $100L$ units, a contradiction. This gives (7) since $1\le n<b/500$.

## 4. A one-sided smoothing of the three slow staircases

Work from now on in fast units, $b$ for time and $b^2$ for height. Put
$$
 \gamma=1+b^{-1}+b^{-2}+b^{-3},\quad
 N(t)=\lfloor t\rfloor+N_1(t),\qquad N_1(t)=\sum_{j=1}^3\lfloor t/b^j\rfloor .
$$
In space use $M(y)=\lfloor y\rfloor+M_1(y)$. The slow part is $N_1$ for the signed periodic comparison and $N_1(y)-\lfloor y/R\rfloor$ on the unwrapped spatial chart. Here $N(t)$ is a staircase, unrelated to the forbidden length in (2).

For a lower comparison write $\theta=1$, and for an upper one $\theta=-1$. A sharp reference $Y$ at cost $A$ satisfies the inequality
$$
       Y'\ \le\ f(A+\gamma(t-Y))+N(t)-M_-(Y)                       \tag{8}
$$
on the lower side. On the upper side take $\ge$ and $M(Y)$ instead. We will compare from below with $Y(t-L)-L$ and from above with $Y(t+L)+L$. All the sharp references used below satisfy
$$
 \begin{cases}
 -1\le A-Y/R\le.035 &\text{on the unwrapped chart},\\
 0\le A\le.035 &\text{on the periodic spatial chart}.
 \end{cases}                                                        \tag{9}
$$

Define
$$
 \begin{aligned}
  n(t)&=L^{-1}\int_0^L N_1(t-\theta z)\,dz,&
  m(y)&=L^{-1}\int_0^L M_1(y+\theta z)\,dz,\\
  A'&=A-2\theta L(\gamma-1),&
  d(t,y)&=A'-1/2+(\gamma-1)(t-y)-n(t)+m(y).
 \end{aligned}
$$
These averages are continuous and $3/L$-Lipschitz since $L<b$. Write $d_c$ for $d$ clipped to $[-3.6,2.57]$. Use a smoothed reference $W$ solving
$$
    W'=v-u-d_c(t,W),\quad u=\{t\}-1/2,\qquad
       W-1/2-\lfloor W\rfloor\le v\le W+1/2-\lceil W\rceil .        \tag{10}
$$
The two bounds coincide off integral heights. This graph has solutions from every initial value by the compactness argument of RotationIteration, Section 1. The upward change of velocity at ordered heights is at most $\gamma$ times their difference, since $d_c(t,y_2)-d_c(t,y_1)\ge-(\gamma-1)(y_2-y_1)$ for $y_2>y_1$. This gives uniqueness and comparison by integrating the positive part. Also $|W'|\le4.6$ and $|1-W'|\le4.57$.

Start $W$ at the translated target $\widehat Y(t)=Y(t-\theta L)-\theta L$ at any starting time. Then
$$
                  \theta(W(t)-\widehat Y(t))\ge0 .                  \tag{11}
$$
To verify this, (9) puts $d(t,\widehat Y)$ inside the clipping interval. On the unwrapped chart the slow part equals the three clock fractions minus two spatial fractions minus $\widehat Y/R$, up to the smoothing error of at most $2L(\gamma-1)$ when the fractions themselves are averaged. The cost change adds at most $2L(\gamma-1)$ and the spatial translation at most $L/R$. Thus it suffices to allow $4L(\gamma-1)+L/R<.001$. On the periodic chart use three fractions in each variable.

For $\theta=1$, $n(t)\ge N_1(t-L)$ and $m(\widehat Y)\le M_{1,-}(\widehat Y+L)$, including an exact spatial contact by averaging. The fastest floors satisfy $\lfloor t\rfloor=\lfloor t-L\rfloor+L$ and $\lceil\widehat Y\rceil-1=\lceil\widehat Y+L\rceil-1-L$. Their difference gains $2L$ while the linear term loses $2\gamma L$. The cost change in $A'$ cancels the difference. Hence (8) makes $\widehat Y$ a lower subsolution in (10). For $\theta=-1$ the reversed inequalities make it an upper supersolution. This proves (11).

On the periodic chart clipping is never needed. On the unwrapped chart, (9) and (11) bound $A'-W/R$ from above on the lower side, and from below on the upper side, by the same bounds with the translation losses. Thus $d(t,W)\le2.57$ on the lower side and $d(t,W)\ge-3.6$ on the upper side. The possible remaining clipping is favorable in the comparison with the integer rule.

## 5. The discounted norm of the smoothed motion

With $\xi=A'+\gamma(t-W)$ we claim that at every $t$ there is a constant $c$, $|c|\le3.57$, such that
$$
             \left(\int_0^\infty e^{-s}|\xi'(t+s)-c|^2\,ds
                                                   \right)^{1/2}<.804 .  \tag{12}
$$
We continue (10) indefinitely, even when (11) is needed only for a finite time. Put $d_s=d_c(t+s,W(t+s))$, $d_0=d_c(t,W(t))$, $c=1+d_0$. We give the details because treating the slow drift and both fractions independently would lose part of the gain in (1).

Write $\mathbb E$ for the integral with density $e^{-s}$ on the half-line. First bound $1-W'-c=u-v+d_s-d_0$. We can reflect $u,v,d_s$ simultaneously, using the reflected spatial fraction and the reflected potential below, so that $d_0\ge0$. The reflected clock fraction has the same bound on its density. Cover $0\le d_0\le3.6$ by $[l,h']=[i/20,(i+1)/20]$. Write
$$
  \rho=(6+3h')/L+.000006,\qquad \sigma_0=3/L,\qquad x_s=|d_s-d_0|.
$$
Since $|W'|\le1+h'+x_s$, the derivative of $d_s$ is bounded in absolute value by $\rho+\sigma_0 x_s$ almost everywhere. Indeed the two averaged staircases cost at most $3(1+|W'|)/L$, and $(\gamma-1)(1+4.6)<.000006$. Consequently
$$
 x_s\le\rho(e^{\sigma_0 s}-1)/\sigma_0,\quad
 \mathbb E x_s\le\frac{\rho}{1-\sigma_0},\qquad
 \mathbb E x_s^2\le\frac{2\rho^2}{(1-\sigma_0)(1-2\sigma_0)} .       \tag{13}
$$

Use the periodic spatial potential given on a centered unit by
$$
  P(v)=(a_0+b_0 v)(v^2-1/4),\qquad
  (a_0,b_0)=
  \begin{cases}
     (-.6,0)&h'\le1/2,\\
     (-.16,.33)&1/2<h'\le1,\\
     (0,1/(1+(l+h')/2))&h'>1 .
  \end{cases}
$$
The potential along $W$ is zero on integral heights. Write $B_0$ for this time function. Off integral heights, at frozen drift, the expression for $(1-W'-c)^2+B_0'-B_0$ is
$$
       H(u,v,d_0)=(u-v)^2+(v-u-d_0)P'(v)-P(v).
$$
In the reflected case $v$ has derivative $v-u-d_s$ on free arcs as well. Bound $H$ by its maximum over $|v|\le1/2$ and the two ends of the drift interval. Also allow $d_0^2$ where $|u+d_0|\le1/2$. Call a nonnegative upper bound for this combined function $J(u)$. Restoring $d_s$ costs at most
$$
                        (2+|a_0|+|b_0|/2)x_s+x_s^2 .                \tag{14}
$$
This follows by expansion since $|P'|\le |a_0|+|b_0|/2$. On an integer wait, $B_0=B_0'=0$ and $W'=0$ almost everywhere. The square is $d_0^2$. If $u+d_0$ lies outside the centered unit, move $d_0$ just far enough towards $d_s$ to put $u+d$ at the nearest endpoint $v$. This is possible since $|u+d_s|\le1/2$. At this value the free expression with the square centered at the original $c$ is exactly $d_0^2$ since $P(v)=0$ and $v-u-d=0$. Hence (14) also covers that case.

The density of $\{t+s\}$ on one period, up to translation, is $e^{-z}/(1-e^{-1})$, $0\le z<1$. Its squared distance from density one is $\frac12\coth(1/2)-1\le1/12$. Therefore
$$
 \mathbb E(1-W'-c)^2
 \le \max P+\overline J+\sqrt{\operatorname{Var}(J)/12}
       +(2+|a_0|+|b_0|/2)\frac{\rho}{1-\sigma_0}
       +\frac{2\rho^2}{(1-\sigma_0)(1-2\sigma_0)} .                 \tag{15}
$$
Here mean and variance are for uniform $u$. We used $\mathbb E(B_0'-B_0)=-B_0(0)$ in elapsed time.

The [rational calculation](verify_slow_digits.py) uses 128 equal cells of $u$ and 32 intervals of $v$. For $H$ take the two $u$ endpoints by convexity, and the grid values in $v$ with the interpolation allowance
$$
          \frac{2|1+a_0|+6|b_0|(2+h')}{8\cdot32^2}.
$$
The numerator bounds the absolute second derivative. For $\max P$ use the analogous allowance with numerator $2|a_0|+3|b_0|$. Include $h'^2$ on every $u$ cell meeting $u+l\le1/2$. This defines $J$. The square root of the right side of (15), plus $6/2^{20}$ for the change from $1-W'$ to $\xi'$, is at most $.803205$. This proves (12).

## 6. Applying the single discounted correction

Take either ordered rule in [ProfileEntrance, Section 2](../rivers/ProfileEntrance.md) with four retained fractional parts. Use the step bound $9/b$ and the input adjustment $6/b$ in fast height units. Suppose the moving cost $H_{\rm in}$ there is at most $A-\eta$ on the lower side or at least $A+\eta$ on the upper side. With the translated start in (11), assume $X$ starts on the favorable side of $\widehat Y$. We claim
$$
                   \theta(\widehat Y-X)<.05                         \tag{16}
$$
through the comparison, stopping at a hit when required.

Use the bounded correction of [DiscountedMotion, (4)–(5)](DiscountedMotion.md) with the same triangular time density of radius $r$, writing
$$
       z=\xi+e,\qquad e'=e-\psi(t,z)-\epsilon',\qquad
                           \epsilon'=-8\theta/b .
$$
Here $\psi$ averages the centered fractional part at the given argument over the neighboring times, with the actual phase sequence and arbitrary starting rotation. The proof of $|e|\le\delta$ in [OrbitAverages, Sections 2–4](OrbitAverages.md) uses only (12), $|c|\le3.57$ and the displayed correction equation. In particular $c$ may be chosen separately for each integral beginning at $t$. Its velocity estimate follows by adding $\|e'\|_2$ from the discounted identity at that time. We have $|\xi'|\le4.57\gamma$ and $|z'|\le4.57\gamma+.020+1/2+8/b<5.1$.

Put $W_*=W-\theta\delta-e$. On the lower side $W_*\le W$. Consider an interval where $18/b\le W_*-X\le E_r+19/b$. In [ProfileTransfer, (1)](ProfileTransfer.md) the adjusted spatial floors are at most $j+m(W)$, where $j=W-v-1/2$ belongs to $[\lceil W\rceil-1,\lfloor W\rfloor]$. Indeed both the interpolation and the adjustment fit the gap, and the slow floors at $W$ are averaged forwards. When the top floor is omitted the actual top input is below the target. The clock floors are at least $\lfloor t\rfloor+n(t)$, since the slow ones are averaged backwards. They are constant in the interior of each input step.

At the beginning $t_i$ of that step the argument before restoring the floors satisfies
$$
 \begin{aligned}
  \gamma(t_i-X(t_i))+H_{\rm in}
   &\le z-\eta+2L(\gamma-1)+\delta+E_r+19/b
                      +10\gamma/b+.05(\gamma-1)\\
   &\le z-5.1r .
 \end{aligned}
$$
We used $2\delta+E_r+19/b<.05$ and $2L(\gamma-1)<369/b$. Restore the integer floors by the exact translation law, then bound the resulting additive terms by the averaged staircases. For $F_i(u)=\alpha_i-\lfloor u+\alpha_i\rfloor$ with the chosen starting rotation included, the lower bound before the step multiplier is
$$
       F_i(z-5.1r)+\lfloor t\rfloor-j+n(t)-m(W).
$$
We may add $d(t,W)-d_c(t,W)\le0$ by Section 4. The resulting expression is
$$
           W'+F_i(z-5.1r)-f(z)-e .
$$
Its magnitude is less than six since $|W'|\le4.6$. Replacing the step multiplier $D/b$ by one and allowing the additive term $1/b$ costs at most $8/b$ per time. But $W_*'=W'-e+\psi(t,z)+\epsilon'$. The one-sided time smoothing estimate [DiscountedMotion, (7)](DiscountedMotion.md) now bounds the adverse increase by $E_r$ on the entire interval. This is strictly less than the width of the tested strip. The upper comparison reverses all floor bounds and argument inequalities, with the left limit of $F_i$, a backward spatial average, a forward clock average and the opposite sign of $\epsilon'$. At the initial time $\theta(W_*-X)\le0$. Thus the upper edge of the adverse strip cannot be reached in either comparison. Since $|W-W_*|\le2\delta$, (11) proves (16).

## 7. From the translated profiles to the integer rule

Take $M_0=b^4$ input clocks and target $b^5$. Use the coefficients of ProfileEntrance,
$$
  d_-=\lfloor b(a-w-\tau-\eta)-32\rfloor,\qquad
  d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
In the following list use top units for time and height, so the shift in (16) is $L/R$ in both variables and the tolerance $.05/R$. Write $Y=Y_4$. The translations below specify the sharp references **before** shifting by $L$.

* **Upper cap.** Use $1/b+Y$ periodically at cost $a+1/b$. Its range stays in the open spatial strip. Hence we can omit the top spatial floor. A fresh entry of height at most $M_0/4$ is below the forward translated profile at any clock. By (16) the state stays below the target.
* **Decreasing clock.** Use the complemented lower rule with $1-w-1/b+Y$ periodically at cost $a+1-w-1/b$. This also lies inside the open strip. Omit the top spatial floor. The start from the same reverse floor is above the backward translated reference. At every aligned end the deficit plus one is at most $(w+1/b+(L+.05)/R)b^5$. Both comparisons apply without a new error at each period, using the continuing phase convention in ProfileEntrance.
* **First signed passage.** Set $K=bw+20$. At cost $A=a-\tau-K/b$ use the line $t-K/b$ through $K/b$, followed by $Z(t-K/b)$. Use the periodic spatial chart, including the top floor for the negative line. On the line the argument is $a-\tau-1$ and $f(a-\tau-1)>1$. At initial time $L/R$ the translated line is $-K/b-L/R$. The preceding deficit bound leaves room for the $9L/R$ initial loss, since $20/b>12L/R$. If starting nonnegative after omitting up to $K/b$, begin at the later of that time and $L/R$. In the former case the translated line is still negative, and in the latter the same step allowance works. The state cannot leave below the signed chart. At time one it is at least $1/b+10L/R$ by (7), unless it has hit the target. Indeed $K/b+L/R<.005$.
* **Further periods.** For $i=1,\ldots,b-1$ take $i/b+Z$ at cost $a-\tau+i/b$ and use the unwrapped spatial chart. The excess of $10L/R$ pays for waiting through the translated start at $L/R$, leaving positive height. The same reserve is present at the next end by (7). In the last period this forces a hit strictly before the deadline.

All four choices satisfy (9). For the line and its continuation this uses $a-w-\tau>.008$. For the other three use $0\le Y,Z\le1$ and $a\le a_2<.035$. The integer cost separations follow from the same $4/D$ input allowance and the clock prefixes in [ProfileEntrance, Section 3](../rivers/ProfileEntrance.md). In particular the $i$th clock prefix in the last comparison adds $i$ to $d_-$. No timing translation changes the actual integer clock.

Sections 3–4 of ProfileEntrance now give common early exit at $C$ and $c\ge2-d_+$. In that argument the reverse terminal error $g/R$ is replaced by $(L+.05)/R$ and the signed launch starts after $L/R$. The two checks that use those errors are the initial reserve on the line and the restart in the later periods just proved. The remaining position bounds use only the cap, positive recovery and the signed passage with the permitted omission. The boost for a longer borrow in the higher-order induction is favorable as there. As $a+\eta+20/b<.179$ and $a-w-\tau-\eta>-.012$, the size conditions of BandEntrance hold. Finally insert (6) into the definitions of $d_-,d_+$, adding $N_0+3$ to the width. The width loss from rounding and the two copies of $\varepsilon$ is below $100/b$, and $r_3+r_4+\tau\le(405+2u)/B$. These imply (2)–(3). $\square$

**Reproduction.** Run `python -B verify_slow_digits.py` here. It checks the bounds in (4)–(7), the discounted norm, the smoothing allowances and the rounding margins. It uses the two uniform rotation endpoints from [UniformRotation](UniformRotation.md), which have a [separate calculation](verify_rotation_bound.py).
