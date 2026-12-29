# Charging the time seams separately in a phase average

**Status.** A hand bound with [rational checks](verify_seam_variation.py). We work on $2^{27}\le b<2^{28}$ with $P=b/\ell<192$, $\ell$ the length of a nonzero stable phase cycle. Use the centered field $f$ with $K=104$ as in [ClockComparison, Section 2](../rivers/ClockComparison.md), and $G=Rf$ in the notation of [RotationIteration](RotationIteration.md).

**Theorem.** At $|A|\le4.27$ use the two order-two estimates (2) of [ClockMatching](ClockMatching.md) on the stated lower and upper rules, with velocity $G$, displacement allowance $1.01$ and tolerance $\eta$ below. The sign of the argument shift is as there. The value $\delta$ bounds the difference of both $f$ and the unaveraged field $f_0$ from $1/2-z$.
$$
\begin{array}{r|rrr}
 P& 10^3\delta&\text{charge}&10^6\eta\\\hline
 [1,16)&11&91&10930\\
 [16,32)&17&89&10770\\
 [32,64)&27&86&10500\\
 [64,192)&55&89&10770
\end{array}                                                         \tag{1}
$$
For an initial inverse-time reference with argument speed at most $1.8$ and slope variation at most $1.12$, take angular allowance $0.00312$ and displacement error $45/\sqrt b$ on a single period.

## 1. The list estimate

Use [CenteredAverage, Section 2](CenteredAverage.md) with the already certified pairs of ClockComparison, (4). In particular $W=1.74$ and $L=7.3$. No new grid sums are needed. The bounds on $\delta$ in (1) follow from CenteredAverage, (3) at the right endpoints using $h=80,52,34,16$, respectively.

Use triangular averaging in time with $L_0=\lfloor\sqrt b/3\rfloor\ge3861$. Its angular cost is at most $H/(3\sqrt b)$ for argument speed $H\le6$. In the notation there $M\le24600$, and every $B_g\ge P$. For a row with lower endpoint $P_0$ use $N=\lceil24600/P_0\rceil\ge128$. The sum bounding the two endpoints of the Fourier expansion can use $6.01+2\log N$ in place of 33. Indeed the paired weights are at most $\min(1,N^2/j^2)$ for pair $j$ and $j/(j-1/2)<1.01$ above $N$.

For $1\le c\le4$ take the two grid bounds $A_1,A_2$ on the appropriate range $H/c\le t$, $t=5/4$ or $3/2$. Use
$$
 \gamma=\frac{1.001 A_2}{2\pi c}+0.001,\qquad
 J_0=\frac{(6.01+2\log N)W+tL}{\pi}+0.2 .
$$
With $a=1/(\pi K)$, the argument allowance and displacement error through duration $T$ at slope variation $V$ are
$$
 a+\frac{H}{3\sqrt b}+10/b,\qquad
                \frac{(cA_1+0.002)T+\gamma V+J_0}{\sqrt b}.        \tag{2}
$$
For clarity the multiplier derivative in [VariationAverage, (4)](VariationAverage.md) uses $4/\sqrt{128b}<0.001/(2\pi)$, and $20K/b<0.001$ for its small regular part. The tail and count conversion are bounded by $4\cdot128^2 K^2/(\pi b^{3/2})+12/\sqrt b<0.002$. The fixed allowance includes $2W/3861+1/9+6/(36\sqrt b)+220/\sqrt b<0.2$. The one-period assertion uses $c=1.5$ and the first pair in the top row of the grid table.

## 2. Variation with the number of seams retained

Use the reference $Y$ with input $f$ at $A$ and write $\xi=A+t-Y$ in unwrapped time, $\zeta=\xi'$, $U=1-f(\xi)$. Allow a translated time origin. Write $n$ for the number of reference time seams strictly inside the interval. We bound
$$
                \operatorname{Var}\zeta\le vT+j n+e.               \tag{3}
$$
Let $z_0$ be any zero of $f$ and put $d=\delta$. In open strips $\zeta=U+\lfloor Y\rfloor-\lfloor t\rfloor$ and $|\zeta|\le H=|A+1/2|+1+d$. Use the one-sided representatives at the ends of arcs, ignoring values on null sets.

**Below $z_0$.** As in Section 3 of CenteredAverage, integers cannot be crossed downwards. In one period $\xi$ has at most two monotone parts, decreasing first. This follows also at a contact, since an upward crossing increases $\zeta$, and after a wait an upward departure requires a time seam. Thus $\operatorname{Var}U\le\int|\zeta|+4d(n+1)$. The charge in the variation of $\zeta$ in addition to this bound is at most
$$
                         n+\Delta Y+2.
$$
Here are details of the count. On open portions, isolated upward crossings and time seams cost one each, counting both at coincidence. During an integer wait $\zeta=1$. Arrival from below costs at most one since $f$ at the argument just above the integer is then nonpositive and the two limiting velocities differ by one. If arrival is precisely at a seam use the preceding clock fraction one, giving the incoming velocity $f(A)$. A wait requires $f(A)\le1$. Charge that arrival to the upward crossing, also counting an arrival ending in a final wait. Departure from above the same floor into the upper strip at a seam costs $f(A)\le1$, charged to the seam. If the wait was approached from above, the changes from the incoming slope to one and then to the outgoing slope are both decreases and together cost at most one, by $f(A)-f(A+t_{\rm in})\le1$ with the incoming time fraction. The isolated touch case obeys this same bound. A partial initial wait needs only the departure charge. A final arrival from above may use one extra unit. The upward crossings counted here number at most $\Delta Y+1$. These counts cover all contacts by the two monotone height portions per period.

Since $\int|\zeta|+\Delta Y=T+2\int(-\zeta)_+$, in the middle range $-1/2-d\le A\le z_0$ we may use
$$
                  (v,j,e)=(2+4d,\ 1+4d,\ 2.25+4d).
$$
Indeed $( -\zeta)_+\le(1/2+d-A-\{t\})_+$ with integral at most $(1/2+2d)T+1/8$ by the centered primitive estimate.

If $A\le-1/2-d$, the height increases and there are no waits, so the extra count is at most $n+\Delta Y+1$. Put $M=1.5-A+d$ and $l=\min(1,-A-0.5+d)$. We have
$$
  (-\zeta)_+\le 1/2+d-A-\{t\}-l(1-\{Y\}),\qquad
        \int(1-\{Y\})\ge\frac{\Delta Y/2-1/8}{M}.
$$
The first follows since $1/2+d-A-\{t\}\ge l$. For the second integrate against $Y'/M\le1$ and use the centered primitive. Using $\Delta Y\ge(-A-d)T-1/8$ gives
$$
    v=1+2d-2A-l(-A-d)/M,\quad j=1+4d,\quad
                             e=1.25+4d+3l/(8M).
$$
When $A\le-1.5-d$, $\xi$ is nonincreasing throughout. Hence $\operatorname{Var}U\le\Delta Y-T+2d$ and
$$
 \Delta Y\le (1-A+d)T+1/8-(\Delta Y/2-1/8)/M .
$$
Use in this case
$$
 v=\frac{2(1-A+d)}{1+1/(2M)}-1,\qquad j=1,\qquad
             e=1+2d+\frac{1+1/M}{4(1+1/(2M))}.
$$

**Above $z_0$.** Now $\xi$ is nondecreasing and no integer can be left upwards. Positive variation of $\zeta$ is at most $\Delta U+1$, with the extra one only for a final wait as in CenteredAverage. Negative variation is at most $n-\Delta Y+1$. Indeed it is charged to the time seams and to downward crossings, counting a final arrival from above. Arrival from below at a wait does not decrease the slope. Arrival from above costs at most one, with another unit allowed for a simultaneous time seam by integer translation. Leaving the wait below the integer increases the slope. The counted downward crossings number at most $1-\Delta Y$. These statements follow by comparing the open strips on both sides of each contact. In particular a wait approached and left from below uses the same open-strip floor at both ends.

Put $M=A+0.5+d$. Integrating $-Y'\le A-1/2+d+\{t\}-\{Y\}$ and using $-Y'\le M$ gives
$$
          -\Delta Y\le(A+d)T+1/8-(-\Delta Y/2-1/8)/M .
$$
Thus use
$$
      v=1+\frac{2(A+d)}{1+1/(2M)},\qquad j=1,\qquad
             e=2+2d+\frac{1+1/M}{4(1+1/(2M))} .
$$
For $A>1.5+d$ subtract one in $e$ since there cannot be a wait. All bounds on $\Delta Y$ in this proof use only the displayed one-sided velocity inequalities and primitives of functions with period one. They allow any initial time and height.

## 3. Accounting for the seams

With the coefficients of (3) write
$$
         R=cA_1+0.002+\gamma v,\qquad S=\gamma j,\qquad J=J_0+\gamma e .
$$
Use the proof of [ShiftedSeams, Section 2](ShiftedSeams.md) with time shift $\rho=(R+S)/\sqrt b$. Restore the integer time floor as there. On an adverse strip where the height floors are ordered, the error from (2) is bounded by $(RT+Sn+J)/\sqrt b$ and each full mismatch interval has surplus $\rho$. The mismatch interval is immediately before a reference seam in the lower comparison and immediately after it in the upper comparison.

We may trim incomplete mismatch intervals at both ends of the excursion. Over such an interval the adverse gap cannot grow except for at most $100/b$ in total for endpoint steps. In fact at whole steps the extra unit between the two clock floors alone covers the difference of a sampled $F_i$ from the reference $f$ at the same argument. Both functions lie between $-z$ and $1-z$. The positive argument allowance also covers the $1/b$ multiplier correction and variation during a step. This uses the same spatial floor ordering as in ShiftedSeams. After trimming, every interior reference seam has a full mismatch interval. The remaining duration is at most $n+1$. Thus the adverse increase is at most
$$
            (RT+Sn+J)/\sqrt b-n\rho+100/b
                         \le(R+J)/\sqrt b+100/b .
$$
This gives the tolerance $a+(2R+S+J+H/3)/\sqrt b+260/b$, with initial gap $20/b$ and a spare $1/b$ in the width. In particular a charge proportional to $n$ is paid once.

For the second choice, use no time shift and $n\le T+1$, giving rate $R+S$ and fixed charge $J+S$ in scaled units. Use the reciprocal-slope estimate in [CenteredAverage, Section 4](CenteredAverage.md). Its negative-cost option is unchanged. Its positive-cost option works from $A>1.05+d$ with $4.125$ in place of $2.125$ in the boundary term. Indeed $\zeta\ge A-0.5-d>0$, and the estimate only needs the decreases of $\zeta$. These are charged as above to time seams and downward crossings, each costing at most one unit with two allowed at coincidence. The count is at most $T+1-\Delta Y+1\le(A+1+d)T+2.125$, so the stated larger constant suffices also at partial contacts. With $q$ the resulting factor when the denominator is positive, the alternative charge is $q(R+S)+J+S+H/3$.

The certificate uses cost intervals of length $1/100$, bounding (3) on all applicable branches and using the better available method. It checks the charges of (1), hence $a+\text{charge}/\sqrt b+260/b<\eta$. In the comparisons the height gaps themselves stay below $0.01$, since the charge divided by $\sqrt b$ already covers the gap terms other than the endpoint steps. This proves (1). $\square$
