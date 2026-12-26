# An error bound for a growing number of digit scales

We quantify [DigitScales](DigitScales.md) without taking a limit of the cycle distributions. Keep the actual measure $\mu_b$ of the current cycle throughout. Use the functions $f_j$ of [RotationIteration](RotationIteration.md) and the signed extension $S_j$ of digit sum in DigitScales.

## 1. Parameters

For sufficiently large $b$ take
$$
 \begin{aligned}
 \kappa&=1/10,\qquad R=\log b,\qquad
 \varepsilon=\exp(-\kappa\sqrt R),\qquad \tau=\varepsilon^2,\\
 h&=\lceil10+2\kappa\sqrt R\rceil,\qquad
 N_j=\lfloor b^{1/4}\tau^{3(j-2)}\rfloor\qquad (2\le j\le h),\\
 e_j&=10j\tau,\qquad \eta_j=e_j+4\tau,\qquad
 G=b^{-1/20}.
 \end{aligned} \tag{1}
$$
We use only the following margins:
$$
 \begin{gathered}
 b^{0.12}\le N_j\le b^{0.25},\qquad N_j/N_{j-1}\le2\tau^3\quad(j>2),\\
 h^2\tau=o(\varepsilon),\qquad h\tau=o(1),\qquad
 2^{-(h-2)}=o(\varepsilon),\qquad
 g_h=(\tau/32)^{h+1}\ge100G .
 \end{gathered}
$$
For example $\log N_h=(1/4-12\kappa^2+o(1))R$ and $\log g_h=-(4\kappa^2+o(1))R$. A small power of $b$ is available for the number of periods. The number of periods used at one scale must be smaller than that at the preceding one.

## 2. Finite estimates

At scale $j$ use either one-sided rule of [DigitScales, (2)](DigitScales.md), with level $j$ in place of $h$ there. Use the congruence throughout. Set $a=\delta/b$, $t=i/b^{j-1}$, $X=x_i/b^j$, with linear interpolation. Assume
$$
 |a|\le10+3(h-j),\qquad 0\le t\le N_j,\qquad
 |X|\le100h(N_j+1),\qquad
 |w_i-x_i|+|x_{i+1}-x_i|\le40hb . \tag{2}
$$
The last two bounds hold in particular for the ordered envelopes used below, including the translated paths in the induction. For arbitrary comparisons the estimates are applied to these envelopes, not to arbitrarily large individual jumps.

**Period estimate.** On a path through $N_j$ complete periods beginning at zero and satisfying (2),
$$
 \begin{aligned}
 X(N_j)-X(0)&\ge N_j f_{j-1}(a+\eta_j)-2 &&\text{(lower)},\\
 X(N_j)-X(0)&\le N_j f_{j-1,-}(a-\eta_j)+2 &&\text{(upper)} .
 \end{aligned} \tag{3}
$$
Here $f_{j,-}$ is the left limit. This assertion is uniform in every rotation of the cycle.

We first specify the local displacement estimates proved in the same induction. Within each unit period divide the inputs into consecutive cells. Their lengths in scaled time are at most $\tau^2$. At $j=2$ use $\lfloor b\tau^2\rfloor$ inputs per cell, shortening the last one. At $j>2$ use exactly $N_{j-1} b^{j-2}$ inputs per cell, and set aside any incomplete last cell. At endpoints use the fractional time from within the given unit, so its final value is one. Write
$$
 Z(t)=\{t\}+a-X(t),\qquad m_i=\lfloor w_i/b^j\rfloor .
$$
At $j=2$ replace $w_i$ by $x_i$ in this definition, allowed by the order in DigitScales. In a cell $I$ put
$$
 A_I^+=\sup_I Z+\max_{i\in I}m_i,\qquad
 A_I^-=\inf_I Z+\min_{i\in I}m_i ,
$$
using just the cell's inputs for the extrema of $m_i$. Then
$$
 \begin{aligned}
 \Delta_I X&\ge |I| f_{j-2}(A_I^++e_j)-e(I) &&\text{(lower)},\\
 \Delta_I X&\le |I| f_{j-2,-}(A_I^--e_j)+e(I) &&\text{(upper)}.
 \end{aligned} \tag{4}
$$
On an arbitrary subinterval of one period, the sum of the errors and the cost of partial cells at the two ends are bounded by
$$
 E_2=b^{-1/3},\qquad E_j=10/N_{j-1}\quad(j>2). \tag{5}
$$
When $j=2$ this convention **uses** the same cell estimates on the truncated input lists, leaving only interpolation over at most two single steps. When $j>2$ discard partial cells entirely. The bound covers the lost contribution on those pieces of any integrand of size at most $100h$. In particular $E_j<b^{-0.11}$ and $N_j E_j=o(\tau)$ uniformly.

## 3. Proof of the cell estimates

**First scale.** On a units block write $i=qb+u$, $A=\delta+q$ and $x_i=u+A+d_i+Dn$. Use the count formula of DigitScales at $j=2$. Its combined floor has argument
$$
 Z(t)+m_i+\alpha_i+O\big(h(N_2+1)/b\big)
$$
since $n/b=x_i/b^2+O(h(N_2+1)/b)$ and $0\le q\le N_2$. The error is $o(\tau)$. Round the argument up or down to the fixed value in (4) plus $\alpha_i$. For the term outside this floor use the exact $\lfloor2\alpha_i\rfloor$. Apply [RotationMargins, (3)](RotationMargins.md) to this cell with $\zeta=1/10$. It gives a normalized error $O(b^{-2/5})$.

In converting the change of $n$ to displacement, $n/(b+1)-X=O(h(N_2+1)/b)$, also at the last output with the old coordinates. The replacement of a divisor $b+1$ by $b$ in the comparison sum costs $O(h/b)$, since the frozen argument is $O(h)$. This proves (4), including the left-limit version for an upper bound. There are $O(\tau^{-2})=b^{o(1)}$ cells and the estimates work also on partial input lists, proving (5).

**Induction.** For $j>2$ assume (3) at $j-1$. Translate a whole cell by $J=\lfloor x_{\rm start}/b^{j-1}\rfloor$ in height units $b^{j-1}$, and by $Q$ in time units $b^{j-2}$ so that the clock starts at zero. Formula (5) of DigitScales gives the new cost
$$
 \delta-J+Q+D(m_i-\lfloor t\rfloor).
$$
Use $\max_I m_i$ for the lower rule or $\min_I m_i$ for the upper rule. The two extreme choices differ by multiples of $D$ and preserve the translated phase condition. After division by $b$ this cost equals $Z(t_{\rm start})$ plus the chosen integer, with error $O(h(N_j+1)/b)=o(\tau)$. It differs from $a$ by at most $3$, since the variation of $X$ in the cell is $o(\tau)$ and the integer differs from $X(t_{\rm start})$ by at most $1+o(\tau)$. The translated path starts in $[0,1)$ in its new height units and obeys (2) at the preceding scale.

Now apply (3) there. We have $\eta_{j-1}+\tau<e_j$. Thus monotonicity gives (4) with $e(I)=2/b$ after rescaling. At most $b/N_{j-1}$ whole cells occur in a period. The omitted portions have combined length at most $3N_{j-1}/b$ and integrands and path speeds are $O(h)$. This proves (5). The order of proof is (4) at level 2, then (3) there, then (4) at level 3, and so on.

## 4. From cells to the period estimate

For the lower rule compare with any solution $Y$ of [RotationIteration, (1)](RotationIteration.md) with input $f_{j-2}$ and parameter $a+\eta_j$, from the same initial height. By [GeometricThreshold, (2)](GeometricThreshold.md) the speed of $Y$ is at most $20h$ in absolute value. Suppose $Y-X$ reaches $2\tau$. Use the interval from its last preceding value $\tau$ up to that hit. Within each retained cell of this interval, every $w_i/b^j$ is strictly below every height of $Y$ in the cell. Indeed both variations are $O(h\tau^2)=o(\tau)$ and the argument adjustment in (2) is $o(\tau)$. Consequently
$$
 \max_{i\in I} m_i\le\min_{t\in I}(\lceil Y(t)\rceil-1).
$$
Also $\eta_j-e_j=4\tau$ exceeds the gap and both local variations. Hence $A_I^++e_j$ is strictly less than every argument of the upper velocity for $Y$ in this cell. By monotonicity, (4) bounds the gain of $X$ below by that of $Y$ up to $e(I)$.

For the upper rule instead use parameter $a-\eta_j$ and the strip $\tau\le X-Y\le2\tau$. Now $\min m_i\ge\max\lfloor Y\rfloor$ and $A_I^--e_j$ is strictly larger than every argument of the lower velocity for $Y$. This treats even a reference path spending positive time at an integer.

The errors over the proposed excursion cost at most $N_j E_j=o(\tau)$ by (5), contradicting the gain of $\tau$ in either gap. In particular the final height of the lower path is at least $Y(N_j)-2\tau$, and likewise for the upper bound. For the rotation of $f_{j-2}$, (3) of UnitRotation or its extension in RotationIteration gives
$$
 L_n(s)\ge n f_{j-1}(s)-1,\qquad
 U_n(s)\le n f_{j-1,-}(s)+1 .
$$
For the first inequality apply $L_n(s)\ge U_n(s')-1$ at $s'>s$, use subadditivity and take the right limit. The other assertion is symmetric. This completes the proof of (3). $\square$

## 5. Estimates used at a single period

The following statements use clocks in $[0,1]$ in scaled units. All constants are uniform. Write $\lambda=\Lambda(\mu_b)$. By (1) of [RotationMargins](RotationMargins.md), for every index $k\le h-2$ we have
$$
 f_k(s)\ge 100G\quad(s\le\lambda-\varepsilon/64),\qquad
 f_{k,-}(s)\le-100G\quad(s\ge\lambda+1+\varepsilon/64).
$$
Here $(h+2)\tau=o(\varepsilon)$ absorbs the strict margin for the left limit. Also
$$
 \lambda\le p_{h-2}<\lambda+\varepsilon/64,\qquad
 \lambda+1-\varepsilon/64<q_{h-2}\le\lambda+1
$$
eventually by GeometricThreshold.

**A single strip.** If $x_i,w_i\in[0,b^j)$, $m_i=0$. On any subinterval $[s,t]$ of a period, the lower rule gives
$$
 X(t)-X(s)\ge
 \int_s^t f_{j-2}(\{v\}+a-X(v)+e_j+\tau)\,dv-E_j . \tag{6}
$$
Indeed the argument in the integral is at least the frozen argument in (4) on each retained cell since the variation is $o(\tau)$. The upper version uses $f_{j-2,-}$, $-e_j-\tau$ and $+E_j$. These formulas hold also when a final step leaves the strip.

For $a\le\lambda-\varepsilon/2$ compare (6) with (2) of RotationMargins for $f=f_{j-2}$, from height zero. Use the same local time, adding $X(t_0)$ to the reference if the first input is at time $t_0$. The gap between parameters exceeds $\varepsilon/3$. While $0<X(t_0)+Y(t)-X(t)<\tau$, the integrand is at least the reference derivative by the strict parameter gap and $X(t_0)\ge0$. If the gap is initially positive, include that initial value $Y(t_0)\le t_0$. Thus if $t_0\le b^{-1/3}$, it cannot reach $\tau$, and
$$
 X(t)\ge X(t_0)+G t-t_0-E_j . \tag{7}
$$
In fact $\tau g_{j-2}/4\ge G$ in (2) of RotationMargins. This argument uses zero as the lower edge of the comparison strip, so it loses $E_j$ rather than a vertical error of size $\tau$.

**Signed lower bound at level $h$.** If $a\le\lambda-\varepsilon/2$, the lower rule, without any strip restriction, has displacement at least $-E_h$ over any subinterval. Over any subinterval of the first $\varepsilon/8$ of a period it has displacement at least $G$ times the length minus $E_h$. Indeed $A_I^++e_h\le\sup_I\{v\}+a+o(\varepsilon)$ since $m_i\le X(i/b^{h-1})+o(\tau)$ and local variations are $o(\tau)$. For the whole period the bound is below $q_{h-2}$, and on the initial part it is strictly below $\lambda-\varepsilon/64$. Apply (4)–(5). For partial cells at the ends use the same omitted-length allowance. In particular a full period with at most $b^{-1/3}$ of its initial length omitted gains at least $G\varepsilon/16$.

**Upper bound near zero at level $h$.** If $a\ge\lambda+\varepsilon/2$ and the path stays between zero and $\varepsilon/8$ in scaled units with arguments in the nonnegative strip, the upper rule has displacement at most $E_h$ on any segment and at most $-G$ times the length plus $E_h$ within the last $\varepsilon/8$ of a period. This follows from the upper version of (6) by the corresponding signs. At a first attempted crossing of the small band the same upper estimate applies, since one step costs at most $40h/b^{h-1}=o(\varepsilon)$ and the sign bounds have slack.

These bounds are used in [ShrinkingMargin](ShrinkingMargin.md) at every scale through $h$. The number of scales thus grows without any compactness assertion uniform in a varying dimension.
