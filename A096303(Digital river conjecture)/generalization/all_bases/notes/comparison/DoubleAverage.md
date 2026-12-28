# Two phase estimates using the direction of the reference clock

**Status.** Hand estimates for $2^{34}\le b<2^{36}$ on a stable nonzero cycle. We smooth the spatial argument twice in a short interval and use a shifted time origin when the velocity can change direction. When the argument is strictly monotone with speed bounded away from zero, integration by parts against the reciprocal of its speed gives a different estimate.

## 1. Conclusions

Use the notation of [VariationAverage](VariationAverage.md), $P=b/\ell$ for the inverse relative period, $\alpha_i$ the phase fractions and $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$. Suppose $P<1024$ and $|f_0(z)-(1/2-z)|\le\delta$ at every $z$, with $\delta\le0.05$ for $P<700$ and $\delta\le0.062$ otherwise. We use the estimate (4) of [TransportCost](TransportCost.md) at level two and every $|A|\le4.23$.

**Theorem.** The two displacement bounds hold with allowance $1.01$ and tolerance
$$
             \eta_2=
      \begin{cases}
         0.00525 &P<700,\quad b<2^{35},\\
         0.00420 &P<700,\quad b\ge2^{35},\\
         0.00453 &700\le P<1024 .
      \end{cases}                                                  \tag{1}
$$
For the single-period inverse-time reference at $p_1-r$, $0<r<0.01$, use argument allowance $0.0016+10/b$ and displacement error $162/\sqrt b$ for $P<700$, or $0.000365$ for the other case. Here $p_1$ is the first positive threshold of [RotationIteration](RotationIteration.md).

## 2. Smoothing in the argument

For $P<700$ apply the proof of Sections 1–3 of VariationAverage with the following changes. In the two one-sided estimates use the sum of two independent uniform displacements of length $s/2$ in the same direction, with $s=0.0016$. At the pair of spatial frequencies $k,-k$ the absolute weight is
$$
             \frac{1}{\pi k}
                \left(\frac{\sin y}{y}\right)^2,\qquad
                          y=\pi s k/2 .
$$
Use $a(x)=F(x/400)/(\pi x)$ on the positive axis, where
$$
                  F(w)=\sup_{y\ge w}(\sin y/y)^2 .
$$
Then $a$ majorizes these weights since $\pi s/2>1/400$. The product $x a(x)$ is nonincreasing, as needed when integrating over a band of slopes. We have
$$
    a(x)\le\frac1{\pi x}\min(1,320/x),\quad
    \sum_{k\ge1}a(k)<2.5,\quad
                \int_0^\infty\sqrt x\,a(x)\,dx<15.7 .              \tag{2}
$$
For the first bound use $\sin^2 y\le0.8y$. This is immediate above $1.25$. Below that, bound $\sin y/y$ by the decreasing polynomial
$$
           B(y)=1-y^2/6+y^4/120-y^6/5040+y^8/362880 .
$$
Use the upper endpoint for $y$ and lower for the polynomial on intervals of length $1/100$ to bound $y B(y)^2$. The weight sum follows by integral comparison. For the integral in (2) use $(40/\pi)\int_0^\infty F(t^2)\,dt$. On $0\le t\le1.55$ take $B(t^2)^2$, using monotonicity of the sine quotient to $\pi$, and $(1+\pi)^{-2}<0.06<B(1.55^2)^2$ for the later lobes. The latter bound on the sine quotient squared follows from $|\sin y|\le\min(y-\pi,1)$ for $y\ge\pi$. The polynomial is positive and decreasing on the range used by its derivative and the endpoint check. Use $0.08$ on $[1.55,1.88]$ and $t^{-4}$ thereafter. Summing the first part by 400 left rectangles gives (2).

In the band computation of VariationAverage use the new integral constant $15.7$ for the integral terms and retain $K=320$ for the endpoint terms. The latter use the upper envelope in (2), so the same $2$-Lipschitz function of the reciprocal endpoint suffices. There are at most nine distinct odd primes in the reduced denominator. This gives
$$
       \mathcal M_\beta(u)\le56\beta+F_H H,\qquad
        F_H=12\ (H\le3),\qquad F_H=14\ (3<H\le6)
$$
for $|u|\le H$. For $H\le3$ use 960 in the divisor sum of [TaperedAverage, Section 4](TaperedAverage.md). Otherwise keep 1920. The two harmonic sums and the tail in the endpoint bound are at most $54$ since $2(1+36\log2)+2<54$. The remaining constants still hold by the [checks](verify_double_average.py).

Thus if the variation of the slope is at most $vT+e$ through a duration $T$, the displacement error at argument allowance $s+10/b$ can be taken as $(R T+J)/\sqrt b$, with
$$
 \begin{split}
      d_c&=\frac{1.01}{2\pi}\left(\frac{112}{c}+\frac{F_H H}{c^2}\right)+0.01,\\
      R&=112 c/3+F_H H+d_c v+1,\\
      J&=5+(54\cdot2.5+2H\cdot15.7/c)/\pi+d_c e+8 .
 \end{split}                                                       \tag{3}
$$
The multiplier proof there allows $c$ through $3.3$ since $3.3/\sqrt{128b}<0.01/(2\pi)$. For the initial inverse-time reference take $H=2$, $v=0$, $e=1.1$, $c=1.1$, giving $R+J<162$.

## 3. Strictly directed motion

Write $\xi=A+t-Y$ for the unwrapped argument of a rotation solution at $A$ and $\zeta=\xi'$. When $A\ge1.6$ or $A\le-2.25$ both $Y$ and $\xi$ are strictly monotone. In the first case $\zeta\ge A-0.55$ and $Y'<0$, in the second $\zeta\le A+1.55<0$ and $Y'>1$. On a fixed cost interval let $m>0$ bound $|\zeta|$ from below. Use the angular surplus of [TaperedAverage, Section 5](TaperedAverage.md) at separation $\theta$ in either direction. Over any time interval of duration $T$ its integral is at least
$$
             \theta\left(T-0.1\left(1/m+ (lT+j)D_m\right)\right),
        \qquad   D_m=\frac{1.1}{m(m+1.1)},                          \tag{4}
$$
with $l\ge |A|+1.05$ and $j=2.125$ on the positive-cost side, $j=1.125$ on the negative-cost side.

Indeed, as a function of $\xi$ the surplus has a primitive $\theta\xi$ plus a periodic correction $B_*$ of oscillation at most $0.1\theta$. The integral of the centered surplus in time is $\int (1/\zeta)\,dB_*(\xi)$ by strict monotonicity and the chain rule. Integrate by parts. The absolute bound is $0.1\theta$ times $1/m$ plus **one** of the two directed variations of $1/\zeta$, with the same factor. To see this, include the two endpoint coefficients with opposite signs and the signed variation measure. Their total mass is zero. The positive mass or the negative mass is bounded by the endpoint allowance $1/m$ plus the corresponding variation, since $1/\zeta$ has constant sign. Either directed variation can be used.

When $A\ge1.6$, $\zeta$ increases on each open arc by (5) of VariationAverage, so charge only the increases of $1/\zeta$ at time seams and downward integer crossings. Each jump in $\zeta$ costs at most $1.1$ in magnitude per boundary by the error $0.05$ in the initial field. At simultaneous boundaries use the sum of the two allowances. Each unit of this count costs at most $D_m$ in the reciprocal by the lower bound $m$. The number is at most $T+1-\Delta Y+1\le(A+1.05)T+2.125$. For $A\le-2.25$, $\zeta$ decreases on the open arcs. Charge only the decreases of $1/\zeta$, possible only at upward integer crossings. There are at most $\Delta Y+1\le(-A+1.05)T+1.125$ of these. Both counts use the primitive of the centered fractional part. This proves (4).

Put $r_0=R/\sqrt b$, $j_0=J/\sqrt b$. Use no time shift in these two ranges. Choose
$$
 \theta=\frac{r_0}{1-0.1lD_m},\qquad
         w=j_0+0.1\theta(1/m+jD_m)+1/b .
$$
By (4) an adverse strip starting at $20/b$ of width $w$ cannot be crossed. The total cost in addition to $s+100/b$ is bounded by $(J+qR)/\sqrt b$ with
$$
                     q=\frac{1+0.1(1/m+jD_m)}{1-0.1lD_m}.
$$
Use the argument from Section 5 of VariationAverage with the stated angular shift. The previous floor ordering uses only the initial gap $20/b$.

## 4. The remaining costs and the constants

On the middle interval $[-2.25,1.6]$ use Section 2 of [ShiftedSeams](ShiftedSeams.md) with the error $r_0 T+j_0$. This gives the same statement with $q=2$, including the displacement allowance. In both methods the adverse gap is below $0.01$.

The table lists $H,v,e,c$ in (3), obtained using Section 4 of VariationAverage. In (4) use the smallest allowed $m$ and largest $l$ on the cost interval, taking the lower bound on $|\zeta|$ just stated. The last column rounds the bound on $J+qR$ upwards.
$$
\begin{array}{rr|rrrr|r}
 A_{\min}&A_{\max}&H&v&e&c&\text{bound}\\\hline
 -4.23&-3&4.8&11&5&3.3&447\\
 -3&-2.6&3.6&8.5&5&2.9&421\\
 -2.6&-2.35&3.15&7.7&5&2.7&442\\
 -2.35&-2.25&2.9&7.2&5&2.7&440\\
 -2.25&-1.7&2.8&7&5&2.5&477\\
 -1.7&-0.55&2.25&5.9&5&2.3&440\\
 -0.55&0.5&2.05&3.6&7.2&2.2&411\\
 0.5&1.6&3.15&5.3&4.7&2.3&473\\
 1.6&2&3.55&6.1&4.7&2.6&386\\
 2&2.95&4.5&8&4.7&3&405\\
 2.95&4.23&5.8&10.56&4.7&3&425
\end{array}
$$
This proves the first two rows of (1).

## 5. When the period is at most $b/700$

For $700\le P<1024$ use (1) of [SlidingAverage](SlidingAverage.md) through the entire excursion as in Section 2 of ShiftedSeams. In the units of TransportCost the unwrapped slope is at most $|A+0.5|+1.062<5.8$ in magnitude. Thus $s=5.8/(2P)+10/b$ and the error is at most
$$
                  (12/b)T+1/(4P)+3/P^2+100/b .
$$
The clock floor is restored after summing. Use (4) of ShiftedSeams, with $R=12/b$ there, giving the last row of (1). For the inverse-time reference the slope is bounded by $2.2$ on a single period, so $2.2/(2P)+10/b$ and $1/(4P)+3/P^2+200/b$ suffice. These bounds fit the initial allowances of Section 1. $\square$
