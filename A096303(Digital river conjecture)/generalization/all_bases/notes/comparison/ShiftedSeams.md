# Moving the time origin of the comparison

**Status.** A transfer lemma for arbitrary periods of the phase cycle. It converts an error proportional to time into a shift of the reference clock. The required velocity drop is used only on a short interval around an integer time.

## 1. Comparing a shifted reference

Use [TransportCost](TransportCost.md) and its signed rules at order $j\ge2$. We work on arbitrary whole periods, with scaled time $t$, scaled height $X$ and effective cost $H(t)=(\delta+t-X)/D$. Let $f=f_{j-2}$ and fix the cost $A$ at which a period bound is required. We will use a reference at this cost with local time $\{t-\rho\}$ on the lower side and $\{t+\rho\}$ on the upper side. Here $0<\rho<1$.

This change of time origin preserves the finite inequalities on $n$ whole periods:
$$
           n f_{j-1}(A)-1\le Y(n)-Y(0)
                             \le n f_{j-1,-}(A)+1 .                \tag{1}
$$
Indeed the existence, ordering, integer translation and subadditivity arguments of [RotationIteration](RotationIteration.md) apply at any time origin. The asymptotic extreme speeds are unchanged. Extend or restrict intervals by less than a period at each end in the comparison of upper extrema, or lower extrema. For clarity, for either origin, an interval of length $n+2$ contains an interval of length $n$ starting at the other origin modulo one. Thus the upper extremum over $n+2$ is at most the other upper extremum over $n$ plus a bounded quantity. Reverse the roles and argue also with lower extrema. This proves equality in the limit. The comparison of the upper extremum at one cost and lower extremum at a strictly smaller cost differs by at most one via integer translation, giving (1).

Let $Y$ start at $X(0)$. Write $B=Y-X$ on the lower side and $B=X-Y$ on the upper. Put
$$
 I_+(t)=\mathbf1_{\{\{t\}<\rho\}},\qquad
 I_-(t)=\mathbf1_{\{\{t\}\ge1-\rho\}} .
$$
Suppose a subinterval of duration $T$ on the adverse strip $r\le B\le r+w$ has
$$
         \Delta B\le R T+E-\frac1K\int I_\pm(t)\,dt                \tag{2}
$$
for the corresponding sign. Then with
$$
                  \rho=K R<1,\qquad w>E+R                         \tag{3}
$$
the strip cannot be crossed. Indeed $\int I_\pm\ge\rho T-\rho$ by the primitive of the centered indicator. Hence $\Delta B\le E+R<w$. Together with (1) this gives (4) of TransportCost with displacement allowance $1+r+w$.

## 2. At the bottom digit

Suppose $j=2$. On any desired interval use the argument estimate of [VariationAverage](VariationAverage.md) for the **unwrapped** reference $\xi=A+t\mp\rho-Y$ plus a constant. Take argument allowance $s$ including variation within a step and displacement error $RT+E$ including the two partial ends. Assume the estimate for the shifted time origin as well. In VariationAverage the derivative bounds are unchanged since they apply on every interval. At this order use
$$
             K=1,\qquad r=20/b,\qquad w=E+R+1/b,\qquad
               \eta_2\ge s+2R+E+30/b .                             \tag{4}
$$
On the lower side require $H\le A-\eta_2$. On the gap interval the combined argument with time unwrapped is at most $\xi-s-5/b$, since $B\le r+w$. The actual input floor is at most $\lceil Y\rceil-1$ throughout each step. Use the unwrapped estimate and restore the actual clock floor. Since
$$
                      \lfloor t\rfloor-\lfloor t-\rho\rfloor=I_+(t)
$$
and $f_0(z+1)=f_0(z)-1$, this gives the upper reference velocity plus $I_+$ as the lower integrand for displacement. The strict angular gap takes care of the left limit. On the upper side require $H\ge A+\eta_2$, use the reverse comparisons and $\lfloor t+\rho\rfloor-\lfloor t\rfloor=I_-(t)$. These are precisely (2). The argument requires only the indicated integral estimates on the whole excursion, without a separate error for each time seam.

## 3. At higher digits

Let $j\ge3$, $|A|\le6$, and take $V\le8$ bounding the speeds of $Y$ and $t-Y$. Suppose (4) of TransportCost at $j-1$ is available with allowance $1.01$, tolerance $\eta_{j-1}$ and costs in
$$
                      [A-1-\rho-\theta,A+1+\rho+\theta] .
$$
Here $\theta>0$ is any separation for which the needed velocity drop satisfies
$$
             f(x)-f_-(x+1+\theta)\ge1/K
                    \quad(A-1-\rho-\theta\le x\le A+\rho).         \tag{5}
$$
Use
$$
 \begin{gathered}
 10000/b\le h\le0.05,\qquad
 R=(1.011V/h+2000)/b,\qquad E=3000/b,\qquad \rho=KR,\\
       r=20/b,\quad w=E+R+1/b,\qquad
             \eta_j\ge\eta_{j-1}+h+\theta+\rho+r+w .                \tag{6}
 \end{gathered}
$$
Assume $\rho+\theta<0.01$, $r+w<0.01$. Then (4) of TransportCost holds at $j$ with allowance $1.01$.

To prove (2), cut the excursion at both actual and shifted time boundaries, giving at most $2T+3$ pieces. In one such piece, let
$$
    z_+(t)=\{t-\rho\}+A-Y+\lceil Y\rceil-1,\qquad
    z_-(t)=\{t+\rho\}+A-Y+\lfloor Y\rfloor
$$
in the respective comparisons. Take $m=\lceil Y\rceil-1$ on the lower side and $m=\lfloor Y\rfloor$ on the upper side. Use the groups of Section 3 of TransportCost, omitting the same ends and changes of $m$. The gap $20/b$ suffices for the floor ordering, since the height argument differs by at most $9b$ in unscaled units.

On the lower side (2) of TransportCost gives the bound on the preceding cost
$$
 H'\le z_+(t)-\theta-I_+(t)-h-\eta_{j-1}
$$
since $\{t\}=\{t-\rho\}+\rho-I_+(t)$. On each group the indicator is constant and $z_+$ has oscillation at most $h$. Apply the preceding assertion at the infimum of $z_+-\theta-I_+$. This gives lower integrand $f(z_+-\theta-I_+)$, which dominates the reference upper velocity $f_-(z_+)$ and supplies an additional $1/K$ on $I_+=1$ by (5). Indeed on that part $\{t-\rho\}\ge1-\rho$ so $x=z_+-1-\theta$ belongs to the stated interval. The upper side similarly uses the supremum of $z_-+\theta+I_-$. On $I_-=1$ the comparison in (5) has $x=z_-$ since $\{t+\rho\}<\rho$.

Per piece of length $T_0$ the group count is at most $bT_0/\lfloor bh/V\rfloor+23$, and the omitted blocks cost at most $22\cdot30/b$ as in TransportCost. Thus the total error per piece is at most $(1.011 V T_0/h+1000)/b$, using $1.01\cdot1250/1249<1.011$. Summing gives (2) with (6). This proves the assertion. $\square$

The main terms of the new cost increment at $j\ge3$ are $h$ and $(K+1)V/(bh)$. The reciprocal drop occurs together with one power of $V$ before optimizing $h$. There is no need to integrate a potential across the intervening visits to integer heights. The [checks](../rivers/verify_shifted_comparison.py) apply the lemma with the exact rounding and time allowances.
