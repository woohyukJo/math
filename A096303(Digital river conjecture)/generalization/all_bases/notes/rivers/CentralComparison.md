# Restricting the final comparison to the central costs

**Status.** Hand proof candidate with arithmetic certificates. The argument treats a whole interval of radices with the same inequalities. It has not been formalized in Lean.

**Theorem.** For every integer $b\ge2^{56}$, write $D=b-1=2^\alpha m$ with $m$ odd. For fixed $e\ge0$ use $T_e(x)=x+s_b(x)+e$ on $x\ge0$ with $x+e>0$. Then
$$
   \boxed{\qquad \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
                   \quad\Longleftrightarrow\quad
              \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
                   \qquad}                                        \tag{1}
$$

Use [IntegratedComparison](IntegratedComparison.md) for $b\ge2^{64}$. In this proof take $2^{56}\le b<2^{64}$. We use the actual cycle distribution in every case. A comparison of velocities at all real costs is needed only in the earlier steps. At the last one it suffices to test a central interval and one fixed cost for the initial negative part of a signed launch.

## 1. Widths and the fast comparison

Fix the stable negative lift of a nonzero label. Write $P=b/\ell$ for its inverse relative period, $\lambda=1-\sup_z\operatorname{avg}\{z+x_i\}$ for the phase fractions $x_i$, and $\omega=\lambda+\Lambda$ for the limiting width of [RelativeWidth](../comparison/RelativeWidth.md). As before $p_i,q_i$ are the sign thresholds and $d_i=1+p_i-q_i$. Take the following choices of last scale $k$, accuracy $\varepsilon$ and exponent $u$. Shared endpoints may use either choice.
$$
 \begin{array}{l|rrr}
        &k&1/\varepsilon&u\\\hline
     P\ge2^{24},\ d_1\le1/32 &6&24000&4800\\
     P\ge2^{24},\ 1/32<d_1\le1/16 &6&24000&3000\\
     P\ge2^{24},\ d_1>1/16 &7&6400&1300\\
             2^{20}\le P\le 2^{24}&7&1300&285\\
                  P\le2^{20}&7&680&150
 \end{array}                                                       \tag{2}
$$
Use $p=p_{k-1}$, $q=q_{k-1}$, $d=d_{k-1}$ and
$$
        \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\qquad
        \delta_+=\lceil b(p+\varepsilon)\rceil,\qquad C=1-\delta_- .
$$
As in [PeriodicBarrier, Section 1](PeriodicBarrier.md) we will prove common early exit at $C$ and a linear upper bound on peaks at $1-\delta_+$. These are costs $\delta_-,\delta_+$ for the rule $x'=x+s_b(x)+1-\delta-s_b(t)$, with the phase expression $x-t-\delta$ modulo $D$.

For the first three rows use respectively $\omega\ge1/128,1/64,1/32$ by Section 1 of RelativeWidth and [BinaryWidth](../comparison/BinaryWidth.md). Indeed $\omega\ge1/(2\lceil\log_2 D\rceil)$ and $\omega\ge\min(d_1/2,1/24)$. For the last two rows we have $\omega\ge0.18,0.326$ respectively. Here is a direct full-mean estimate justifying these constants. Smooth the fractional part to one side over width $s$ as in [MovingArgument](../comparison/MovingArgument.md), at the complete space average. The deviation from $1/2$ in either direction is at most
$$
               s/2+\frac{2.8 P}{\pi^2 s\sqrt b}.                   \tag{3}
$$
Indeed the frequency pair $a,-a$ has combined absolute coefficient at most $1/(\pi^2 s a^2)$ after smoothing. The normalized complete sum is at most $\sqrt{b a}/\ell$ and $\sum_{a\ge1} a^{-3/2}<2.8$ by keeping the first two terms then integrating from two. The linear part of the smoothing costs $s/2$. Take $s=0.20$ and $0.05$, giving errors below $0.195$ and $0.049$ respectively, and use $\Lambda\ge-1/8$.

Write $g_i$ for the first fast coefficients, $g_*=\min_i g_i$. We have
$$
           g_*/b>\lambda-\eta,\qquad
    \eta=2^{-20}\ (P\ge2^{24}),\qquad \eta=0.036\ \text{otherwise}.
                                                                    \tag{4}
$$
At $P\ge2^{24}$ use a block of the full cycle length as in [TriangularClock, Section 3](../comparison/TriangularClock.md). The phase error vanishes, the translate variation is less than $6/2^{24}$, and the coefficient loss from the spatial weight is below $2b/2^{24}$. Otherwise use $T=\lfloor b/448\rfloor$ at $\mu_0=\lambda-0.031$ in the proof there. The interval discrepancy divided by $b$ is at most
$$
             H_b=(20/9)(2+\log b)^2 b^{-19/40}
$$
by [FrequencyWeights, Section 2](../comparison/FrequencyWeights.md). We have $450H_b+6/448<0.031$ and $0.031+2/448<0.036$, covering the two losses. The parameter $\mu_0$ is positive by (3). For the full-cycle case use BinaryWidth.

The certified widths $d$ are at most $1/150000,1/25000,1/30000$ in the first, second and all later rows respectively, by [CentralCosts](../comparison/CentralCosts.md). Thus the two comparisons imply, for $c$ the minimum exact finite-peak threshold,
$$
 C-c\le b(d+2\varepsilon)+1,\qquad
              g_*-c>b(\omega-\eta-d-\varepsilon)-2 .
$$
Use $r=\exp(-u/b)$ in [WiderGap](WiderGap.md). With $U=C-c+N+1$, $N\le3\cdot64^2$, $W=C-c+2$, the [rational checks](verify_central_comparison.py) give
$$
       L_r\le1+b/u<r^{-(g_*-c)},\qquad U\log(1/r)<0.46 .           \tag{5}
$$
The first inequality uses $1/(1-e^{-x})\le1+1/x$ for $x>0$. The remaining weight comparison follows by $W\le U$ and $\exp(0.46)+0.001<1+\exp(-0.46)$. Also $U+W+2\le b$, $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $\max g_i-c<0.68b$ as in IntegratedComparison, since $\Lambda\in[-1/8,1/6]$ and $d+\varepsilon<0.002$. This proves the implication of the desired comparisons for (1).

## 2. Period choices and the required accuracy

Use the signed rules of [EffectiveScales, Section 2](../comparison/EffectiveScales.md). At scale $j$ write $X(t)$ for the interpolated height in units $b^j$ and time units $b^{j-1}$, $a$ for the normalized cost and $m_i$ for the integer part of the adjusted input height. Take the following counts of periods:
$$
 \begin{array}{c|ccccc}
     &N_2&N_3&N_4&N_5&N_6\\\hline
     k=6&2^{30}&2^{33}&2^{34}&9\cdot2^{31}&1\\
     k=7&2^{30}&2^{33}&3\cdot2^{34}&2^{35}&2^{35}
 \end{array}
$$
Put $N_7=1$. Use the domain of [EightScales, (5)](EightScales.md), with
$$
  |a|\le1.2+1.01(k-j),\qquad X(0)\in[0,1)
$$
for a period assertion. For a local assertion inside one period the height stays in $[-1,1]$ up to the last input, and use local time starting within that period. As there the unscaled step is at most $11b$ in magnitude and the adjustment at most $9b$. The original applications have $|a|\le1.2$ after prefix reduction, since $-1/8\le\Lambda\le1/6$ and $d+\varepsilon<0.002$. When a group of smaller aligned blocks is translated its initial height is placed in $[0,1)$ by the spatial translation. Only this last fact is required to restrict the initial height in the period assertions.

For $2\le j<k-1$ we use the usual two comparisons for every $1\le n\le N_j$. The lower displacement is at least $n f_{j-1}(A)-1.001$ at $A=a+\eta_j$, and the upper one is at most $n f_{j-1,-}(A)+1.001$ at $A=a-\eta_j$. At $j=k-1$ these conclusions use
$$
 \begin{array}{ll}
   A=\max(a+\eta_j,p-\varepsilon)&\text{if }a+\eta_j\le p+1+\varepsilon
                                                      \quad\text{(lower)},\\
   A=\min(a-\eta_j,p+1+\varepsilon)&\text{if }a-\eta_j\ge p-\varepsilon
                                                      \quad\text{(upper)} .
 \end{array}                                                       \tag{6}
$$
In addition for $a\le-0.8$ the lower displacement is at least $n-1.07$ at this scale.

For the first error take
$$
     \eta_2=13/P+132N_2/b\quad(P\ge2^{15}),\qquad
                      \eta_2=\varepsilon/2\quad(P<2^{15}).
$$
The first choice follows by the unwrapped complete-cycle argument of [FoldedWeights, Section 3](../comparison/FoldedWeights.md) on an interval through $N_2$ periods. The argument allowance $12/P+(32N_2+12)/b$ and error $1/(4P)+(24N_2+110)/b$ remain valid with this $N_2$. The latter is less than $\varepsilon/100$ by (2). Section 3 below verifies the other choice.

Put $G=2^{-33}$ and $\Delta_j=N_{j-1}/b$ for $3\le j\le k$. On a single period the local argument and displacement allowances are
$$
       e_j=\eta_{j-1}+12\Delta_j+6/b,\qquad
       E_j=\begin{cases}1.01/N_{j-1}&j<k,\\1.08/N_{j-1}&j=k .\end{cases} \tag{7}
$$
To compute the shifts in the period comparisons at $3\le j<k$ set
$$
 \begin{gathered}
 V_j=3.3+1.05(k-j),\qquad
        K_3=110,\quad K_4=1800,\quad K_5=28000,\\
       \text{at }j=k-1\text{ replace }V_j\text{ by }3.3
                     \text{ and }K_j\text{ by }
                      \begin{cases}5000&k=6,\\25000&k=7,\end{cases}\\
 \theta_j=1.16 V_j K_j/N_{j-1},\qquad
     r_j=\theta_j+V_j\Delta_j+10/b,\\
 \eta_j=\eta_{j-1}+2V_j\Delta_j+(V_j N_j+20)/b+3.02\theta_j .
 \end{gathered}                                                     \tag{8}
$$
The checked bounds give $e_j,\eta_j<9\varepsilon/16$ whenever defined. We verify below that the smaller local cost in (7) and the time-dependent allowance in (8) are both sufficient.


## 3. The first scale on the longest cycles

Take $P<2^{15}$, so $\varepsilon=1/680$. We use [MovingFrequency, (1)](../comparison/MovingFrequency.md) on subintervals of each period, with
$$
    s=1/5000,\qquad
    E=9000/\sqrt b+200/b<\varepsilon/41,\qquad
                     e=s+64N_2/b .
$$
The difference of $f_0(z)$ from $1/2-z$ is below $0.046$ by the full-mean estimate in FrequencyWeights, using $P<2^{15}$ and $10\cdot(2^{56})^{1/40}<27$.

We describe the precise use of a moving reference. Put $Z(t)=\{t\}+a-X(t)$. At step $i$ the combined floor in the count formula, apart from $m_i=\lfloor X(t_i)\rfloor$, has argument $Z(t_i)+\alpha_i+\xi_i$ with $|\xi_i|\le32N_2/b$. For a reference $z$ of MovingFrequency bounding $Z(t_i)$ from above, the lower displacement is at least
$$
                      \int(f_0(z(t)+e)-m_i)\,dt-E                  \tag{9}
$$
on the interval. Indeed freeze the difference of the two arguments by the upper bound, shift by $32N_2/b$, use the stated smoothing and pay at most $10/b$ for the reference variation on one step. Use $f_{0,-}(z(t)-e)$ when the reference bounds $Z(t_i)$ from below in the upper comparison. The count multiplier is replaced before changing the argument, as in [ThirdMargin, Section 2](../comparison/ThirdMargin.md). All uses of (9) have final integrands bounded by 20. The allowance $200/b$ includes interpolation and two incomplete steps.

Take a solution $Y$ at $A=a\pm\eta_2$ from the same initial height. Let $\theta=\varepsilon/8$, and compare on the strip where the adverse gap $Y-X$ or $X-Y$ lies in
$$
                       [1.01\theta,1.87\theta].
$$
For the lower comparison take $z(t)=\{t\}+a-Y(t)+1.87\theta$, and on the upper side use $-1.87\theta$ in place of the addition. These are references of MovingFrequency. The integer part $m_i$ throughout a whole step is bounded above by $\lfloor Y-\theta\rfloor$ on the lower side and below by $\lfloor Y+\theta\rfloor$ on the other. Since $e+2.87\theta<\eta_2$, (9) supplies the two surpluses in [IntegratedDrop, (1)](../comparison/IntegratedDrop.md). On the two partial steps the same conclusion in integral form uses the stated omission allowance.

When $-2\le A\le3$, the Lipschitz constants of $Y$ and $t-Y$ are at most five by $-z\le f_0(z)\le1-z$. In the potential of IntegratedDrop the jump at a time boundary is exactly $\theta$ by $f_0(z+1)=f_0(z)-1$. Its oscillation is at most $3\theta$ since the argument range has length below three. Thus with $n$ interior time seams, the adverse increase is at most
$$
          (n+1)E-n\theta/5+3\theta/5<0.86\theta .
$$
When $A>3$ or $A<-2$ the reference is monotone. Its speed in magnitude is between $V-3$ and $V$, where $V=A+1$ or $V=2-A$, respectively, so $V>4$. The surplus is at least one on a spatial interval of length $\theta$ adjacent to each integer, on the relevant side as in [FourPeriods](../comparison/FourPeriods.md). On a duration $T$ the integral is at least $\theta((V-3)T-1)/V$, since the traversed distance is at least $(V-3)T$. There are at most $T+2$ partial or full periods. Thus the increase is at most $2E+\theta/4<0.86\theta$. In both cases the strip cannot be crossed. The finite velocity inequalities now prove the period assertion with the stated error.

## 4. Transferring over an arbitrary number of periods

For $3\le j<k$, take the reference $Y$ solving the rotation rule with input $f_{j-2}$ at cost $A$ as in Section 2. The two Lipschitz constants and the oscillation needed in IntegratedDrop are at most $V_j$. This follows from the geometric velocity bounds, $|A|\le1.2+1.01(k-j)+0.001$ in the unrestricted case and $|A|\le1.17$ in (6). Use the adverse strip
$$
                         r_j\le |Y-X|\le r_j+1.02\theta_j
$$
with the appropriate sign.

Use the groups of at most $N_{j-1}$ aligned blocks in [PeriodicBarrier, Section 2](PeriodicBarrier.md). The translated normalized cost differs from $Z(t_{\rm start})+m$ by at most $(1+|m-\lfloor t_{\rm start}\rfloor|)/b$, using the maximum input integer part for $m$ on the lower side and the minimum for the upper. The coarse bound $14N_j/b+12\Delta_j+9/b<0.01$ and the change by the two fractional digits give the domain change of at most $1.01$ in the cost. The new starting height is always in $[0,1)$ and the increments have not changed.

On the stated comparison strip the rounding error itself is at most $(V_j N_j+6)/b$. Indeed $Y(0)\in[0,1)$ and $t-Y(t)$ is $V_j$-Lipschitz. The gap is below $0.001$, the adjusted height differs by at most $9/b$ and the group has length at most $\Delta_j$. The integer parts are at most $\lfloor Y(t)-\theta_j\rfloor$ throughout the group on the lower side by the definition of $r_j$, and at least $\lfloor Y(t)+\theta_j\rfloor$ on the upper side. On the lower side
$$
 Z(t_{\rm start})\le \{t\}+a-Y(t)+r_j+1.02\theta_j+V_j\Delta_j
$$
within the group. Use the reverse inequality on the upper side. Substitution of (8) leaves argument separation at least $\theta_j$ after paying for the preceding period assertion. Thus we have the surplus inequalities of IntegratedDrop. The error on a partial or complete period is at most
$$
             1.001(1/N_{j-1}+1/b)+100/b<E_j .                     \tag{10}
$$
On the omitted end pieces of total length at most $2/b$, the two velocities and surplus in that proof fit the $100/b$ allowance.

In the seam calculation of IntegratedDrop use shift $\theta_j/16$ in place of $\theta_j/8$. The required drop is at least $1/K_j$. For $j<k-1$ this follows from (5) of [CentralCosts](../comparison/CentralCosts.md), since $\theta_j/16\ge2^{-30}$. At $j=k-1$ only the first arguments in the seam integral need be tested. By (6) they lie between $p-1-\varepsilon-2\theta_j$ and $p+1+\varepsilon+2\theta_j$, within the central interval of that note. Use its (1) since $\theta_j/32\ge2^{-25}$ for $k=6$ and $\theta_j/32\ge2^{-24}$ for $k=7$.

There are at most two parts in the seam integral, so the jump is at least $7\theta_j/(8K_j)$. We have
$$
     E_j\le\frac{7\theta_j}{8V_jK_j}
                  =\frac{1.015}{N_{j-1}},\qquad E_j<0.02\theta_j .
$$
The argument of IntegratedDrop, (3), bounds the increase inside the strip by $\theta_j+E_j<1.02\theta_j$. This proves the reference comparison, and the period assertion follows since $r_j+1.02\theta_j<0.001$.

For the special lower assertion at $j=k-1$, $a\le-0.8$, instead use $A=-0.55$, $V=4$, $\theta=1/32$, $r_*=\theta+4\Delta_j+10/b$. The available separation $A-a\ge0.25$ exceeds $\eta_{j-1}+8\Delta_j+(4N_j+20)/b+3.02\theta$ by the same parameters. Use the global drop $1/300000$ at $\theta/8$ from CentralCosts, (5), and the original seam shift of IntegratedDrop. The error satisfies $E_j<3\theta/(4V\cdot300000)$ and $E_j<0.02\theta$. The gap is below $r_*+1.02\theta<0.07$. The reference has speed at least one in the limiting lower displacement bound by the line at $-1/2$ in [RotationStep](../comparison/RotationStep.md). Hence the finite lower displacement is at least $n-1.07$ as asserted.

## 5. Only the central part is needed

We justify the restrictions (6). On a single period of the initial, reversed or signed comparisons the height is in $[-1,1]$ up to the relevant hit. Hence the cost-translation rounding error is at most $6/b$ and the oscillation of $Z$ is at most $12\Delta_j$. This proves the local estimate (7) by the same groups. At the last scale use $1.07$ in place of $1.001$ on the left of (10). In particular on any group the lower velocity can be compared with $f_{k-2}$ at **any** argument between $p-\varepsilon$ and $p+1+\varepsilon$ dominating the translated cost plus $\eta_{k-1}$. The analogous upper statement uses a smaller argument and the left limit. This is exactly the direction of monotonicity in (6). On signed heights the integer part may be dropped on the lower side, or bounded by $-1$ if $X\le-12b/b^k$ throughout the interval.

Apply [PeriodBarrier](../comparison/PeriodBarrier.md) at scale $k$. In its two returns, the reference argument runs from $p$ to $p+1$. The upper and lower surpluses there use only this argument shifted by $\pm\varepsilon/4$. In its ordinary positive reference take cost $p-\varepsilon/4$ as in that note. Its argument stays between $p-\varepsilon/4$ and $p+1$ by monotonicity of the inverse-time parameter, also for the constant-argument reference. All strict comparisons stay valid with (6) since the endpoints of the clipping interval are strictly beyond the requested arguments. On the negative line at the signed restart, the required argument bound is $p-1\le-5/6$ on an adverse strip. Therefore the actual translated cost of each complete group in that part is at most $-0.8$. The special estimate at the end of Section 4 gives the required speed one there. The comparison may split at the junction of the two pieces as its two errors are included separately. This proves sufficiency of the restricted assertions at the final scale.

## 6. The initial climb and higher orders

We finish by recording all changes to Sections 3–4 of PeriodicBarrier. Take $B=b^k$, $M=B/b$, $\rho=\varepsilon/32$, $I=\lceil\log_2(2b)\rceil+4$. The initial time at level two is at most $70/b<G/16$. Put
$$
        G_j=\begin{cases}
          32G&j=3,4,\\
          4G&j=5,\\
          G&j\ge6 .
        \end{cases}
$$
By [PeriodBarrier, Section 1](../comparison/PeriodBarrier.md) and the rate calculation of VelocityBounds, at index $j-2$ the two speeds at distances $\varepsilon/8$ from the individual endpoints have magnitude at least $32G_j/\varepsilon$ for $3\le j\le k$. Use radius $2^{-18}$ at $k=6$ and $2^{-16}$ at $k=7$. We have $E_j\le G_j/2$. The different bounds ensure the initial ascent at lower scales does not require the smaller terminal error. At $j=k$, $32G/\varepsilon$ supplies $v$ in PeriodBarrier.

Use intermediate widths $\xi_2=\varepsilon/128$ and $\xi_j=\varepsilon(1/12+(j-3)/128)$ for $3\le j\le k$. At each level $j\ge3$ take the initial positive reference at $p_{j-1}-\varepsilon/4$. Its gain from time $\varepsilon/16$ on is at least $2G_j$ by the same endpoint integral and concavity used in PeriodBarrier. The ordinary comparison at normalized cost at most $q-1-7\varepsilon/8\le p_{j-1}-7\varepsilon/8$ has the strict argument slack in the proof of that note. Initial omission and comparison error together are below $G_j$.

At level two with $P\ge2^{15}$ use (3) of TriangularClock with the allowances of Section 2 here. With $P<2^{15}$ use (9) against the same initial reference at $p_1-\varepsilon/4$. Namely on the adverse strip of width from zero to $\varepsilon/16$ use $z(t)=p_1-\varepsilon/4+t-Y_0(t)-2e$ in local time, where $Y_0$ is that reference. This dominates $Z$ since $2e+\varepsilon/16<5\varepsilon/8$. The first-quarter digit protection is unchanged. The end gain of the reference is at least $\varepsilon/(8+\varepsilon)>\varepsilon/9$ by [ThirdMargin, Section 4](../comparison/ThirdMargin.md), using $p_1$ instead of $\Lambda$. Through the first quarter the reference speed in this last case is at least $1/32$, since the argument is at most $1/6+1/4$ and the full-mean error is below $0.046$. By concavity this gives height at least $\varepsilon/9$ from the first quarter on, sufficient even for $E=\varepsilon/41$. For $P\ge2^{15}$ the previous bound $\varepsilon t/16$ suffices at $E_2<\varepsilon/100$. All comparisons have argument allowance below $9\varepsilon/16$.

During a potential crossing of the protective strip at a preceding scale, the upper argument is at most
$$
     \Lambda-\varepsilon+\varepsilon/16+\xi_j+
                                9\varepsilon/16+1/b<\Lambda-\varepsilon/8 .
$$
In the moving first-scale estimate use the affine upper reference $\Lambda-\varepsilon/4-1+t$ in (9), since the unadjusted argument there is at most $\Lambda-\varepsilon+\varepsilon/16+\xi_3+1/b-1+t$. Its speed lower bound is at least $\varepsilon/16$ after adjustment. Use the same velocity bound at level two in the short-period case. The first width difference exceeds $2\varepsilon/41+22/b$ and all later ones exceed $2E_{j-1}+22/b$. Thus no early fall is possible. The climb through $B$ fits in $4/G$ periods of length $M$, and $4/G<b\varepsilon/32$ already at $b=2^{56}$ in the narrowest case of (2).

At the higher carries the two barriers of PeriodBarrier apply by Section 5. In particular the reverse endpoint is at most $(d+\rho)B$ in deficit. The remaining numerical checks for [PeriodicBarrier, Section 4](PeriodicBarrier.md) are
$$
          (100k+5)b<\rho B/4,\qquad
          8\rho^{-1}b^3+1<(G/16)M,\qquad
          12b/B<G/16 .
$$
They hold already at $b=2^{56}$, $k=6$, $\varepsilon=1/24000$. The top reference uses $f_{k-2,-}(p)<1$ since $\omega>0$. The signed comparison therefore restores the lead after the carry. As in EffectiveTail, the ordered envelopes cover all needed increments, the initial negative-count alternative uses the one-digit formula through $I-1$, and the upper bound from the periodic barrier extends to arbitrary floors by the last pivot. This proves both comparisons at the costs in Section 1.

The fixed-base implication there proves meeting on the chosen label. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on zero. Necessity follows by reducing the shifted value modulo $m$ at each step, completing (1). $\square$

The [checks](verify_central_comparison.py) combine the scalar certificates, error budgets and physical width conditions. They do not simulate a sample of trajectories as a substitute for the unbounded assertions.
