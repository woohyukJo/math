# A common centered velocity for both integer comparisons

**Status.** A hand estimate using [FrequencyGrid](FrequencyGrid.md) and [rational bounds](verify_centered_average.py). The comparison uses the same averaged field in both directions. Its zero can move away from $1/2$.

Throughout $2^{30}\le b<2^{34}$, $\alpha_i$ are the fractions on a stable nonzero doubling cycle of period $\ell$ and $P=b/\ell$. Put
$$
    F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\qquad
    f_0(z)=\operatorname{avg}_i F_i(z).
$$
Let $K=192$, $a=1/(\pi K)$, and let $Z$ be the sum of two independent uniforms on $[-a/2,a/2]$. Define
$$
                           f(z)=\mathbb E f_0(z+Z).
$$
Then $f$ is continuous, nonincreasing and Lipschitz, $f(z+1)=f(z)-1$, and $\int_0^1 f(z)\,dz=0$. The last identity uses the centered displacement and the periodicity of $f_0(z)+z$.

## 1. Conclusion and full means

Let $f_1=Rf$ in the notation of [RotationIteration](RotationIteration.md). Use (4) of [TransportCost](TransportCost.md) at order two with $f_1$ and its left limit. For $P<576$ and every $|A|\le4.25$ the two conclusions hold with displacement allowance $1.01$ and tolerance
$$
                  \eta_2=\frac1{\pi K}+\frac{C}{\sqrt b}+\frac{100}{b}.
                                                                    \tag{1}
$$
In this table $\delta$ bounds the absolute difference of both $f_0(z)$ and $f(z)$ from $1/2-z$, uniformly in $z$.
$$
\begin{array}{c|rr}
 P &10^3\delta&C\\\hline
 [1,64)    &14&152\\
 [64,128)  &22&144\\
 [128,256) &34&139\\
 [256,512) &53&133\\
 [512,576) &57&118
\end{array}                                                         \tag{2}
$$
For an inverse-time reference on one period with $|z'|\le1.8$ and slope variation at most $1.12$, the argument allowance is $0.001682$ and the displacement error at most $58/\sqrt b$. The details and conventions are in Section 2.

Here is a full mean bound also used at larger $P$. At any positive integer $h$, use the same smoothing with $h$ in place of $K$, translated by $1/(\pi h)$ in either direction. It lies entirely on the chosen side. By monotonicity of the floors and the complete sum estimate [MovingArgument, (3)](MovingArgument.md), the full mean error of $f_0$ is at most
$$
 \frac{1}{\pi h}
   +\frac{P}{\pi\sqrt b}\left[
      \sum_{k=1}^{20h}\frac{\sqrt{k_{\rm odd}}}{k}
                \left(\frac{\sin(k/h)}{k/h}\right)^2
        +\frac{2h^2}{3(20h)^{3/2}}\right].                         \tag{3}
$$
Indeed the reduced denominator is odd, so the common divisor with $k$ divides its odd part $k_{\rm odd}$. The tail uses the integral of $h^2x^{-5/2}$. The same error works for $f$ by taking the centered average of the inequality. The certificate uses the polynomial of FrequencyGrid and outward square roots. Besides (2), useful upper bounds for $10^3\delta$ are
$$
\begin{array}{c|rrrrrrrrrr}
 P\le&640&768&896&1024&1152&1200&1500&2000&2500&3000\\\hline
 10^3\delta&61&68&75&81&88&90&103&123&141&158\\
 h&15&13&12&11&10&10&8&7&6&5\\\hline
 P\le&4000&5000&6000&8000&10000&12000&16000\\\hline
 10^3\delta&188&215&239&284&322&355&420\\
 h&4&4&3&3&2&2&2
\end{array}                                                         \tag{4}
$$
All these are properties of the complete mean. The unaveraged field $f_0$ may be used separately at larger $P$.

## 2. A list of consecutive inputs

Suppose $|z'|\le H\le6$, $\operatorname{Var}(z')\le V$ on the interval used, with an almost everywhere representative. For a consecutive list $I$ of sample times $i/b$ put $T=|I|/b$. We use
$$
  \frac1b\sum_{i\in I}F_i(z(i/b))
       \ge\frac1b\sum_{i\in I} f(z(i/b)+s)-E,\qquad
                  s=a+\frac{3}{4\sqrt b},                           \tag{5}
$$
and the upper bound with $-s,+E$. For passage to the displacement in TransportCost increase $s$ by $10/b$ and take $T$ to be the entire elapsed time. The same error below covers the two partial steps and the multiplier in that passage. It assumes the final integrand after restoration of the integer floors is bounded by eleven. If $1\le c\le4$ and $A_1,A_2$ are the bounds from FrequencyGrid for $H/c$, take
$$
 E=\frac{(cA_1+0.01)T+d_c V+25.4}{\sqrt b},\qquad
                      d_c=\frac{1.01 A_2}{2\pi c}+0.01 .           \tag{6}
$$

**Centering in time.** Write $z_i=z(i/b)$ extended constantly outside the list and take $L_0=\lfloor\sqrt b/8\rfloor$. Use shifts with probabilities $w_j=(L_0-|j|)_+/L_0^2$. As in [SlidingAverage, Section 1](SlidingAverage.md), replacing the sum of $\{z_i+\alpha_i\}$ by the sum of their translates through $j$ costs at most $\mathbb E|j|\le L_0/3$. Also
$$
 \mathbb E_j F_{i+j}(z_{i+j})\ge
             \mathbb E_{j,Z}F_{i+j}(z_i+s+Z)
$$
since $s-a\ge HL_0/b$. In the fractional parts there is the additional real term $\mathbb E_j z_{i+j}-z_i$ after subtracting $z_i$. Its sum in absolute value **after summation over the list** is at most $H L_0^2/b$ by the paired-shift cancellation there. The other direction uses $z_i-s+Z$. Thus we are left with the centered difference of the time-weighted, spatially smoothed average from $f(z_i\pm s)$. Comparing the two directions with this same field uses only the support radius $a$ in each argument.

**Frequency estimates.** Use $g,B_g,n_g$ of FrequencyGrid. In [TaperedAverage, (2)](TaperedAverage.md) the spatial weights are now exactly $a(k)$ of FrequencyGrid. The normalized time coefficient at $0<|v|\le n_g/2$ acquires the multiplier
$$
   W_v=\left|\frac{1}{L_0}\sum_{j=0}^{L_0-1}
                  \exp(2\pi\mathrm i vj/n_g)\right|^2
           \le \min\left(1,\frac{M^2}{v^2 B_g^2}\right),\qquad
                      M=\frac b{2L_0}\le525000 .
$$
This follows by the geometric sum and the sine chord bound. Over a complete set of nonzero frequencies $\sum W_v\le n_g/L_0$ by [FoldedWeights, Section 1](FoldedWeights.md), also when $L_0>n_g$. As usual the constant term cancels.

Use the decomposition of [VariationAverage, Section 3](VariationAverage.md), at $k\le b/128$ and cutoff $c\sqrt k$. Its residual weight is $Q_1$ and its variation kernel times $c^2$ is $Q_2$, at the arguments of FrequencyGrid. Dropping $W_v\le1$ here and using (1) of that note yields $cA_1T$ and $1.01 A_2 V/(2\pi c)$ respectively, in units multiplied by $\sqrt b$. The derivative bound of VariationAverage holds since $4/\sqrt{128b}<0.01/(2\pi)$. Its additional variation charge $10\sum k a(k)/b$ is below $0.01$ by $\sum k a(k)\le2K$.

For the two endpoints keep $W_v$. At a step slope $u$ take the integer closest to $-ku/B_g$ among **all** integers. If it is an included nonzero frequency, its term $B_g/\max(c\sqrt k,|ku+vB_g|)$ is at most $1+H\sqrt k/c$ by the triangle inequality. For the others, after dividing the distances by $B_g$, the $j$-th pair in increasing order of distance is at least $j-1/2$ away. In decreasing order of weights, the $j$-th pair has weight at most $\min(1,M^2/j^2)$. Pairing the largest reciprocals with the largest weights thus costs at most
$$
       2\sum_{j\ge1}\frac{\min(1,M^2/j^2)}{j-1/2}
                      \le 4+2\log(525000)+1.01 .
$$
For $2\le j\le525000$ integrate the convex reciprocal on the interval centered at $j-1/2$. For larger $j$ use $j/(j-1/2)<1.01$ and the integral of $x^{-3}$. Including one from the nearest term the constant is below 33. The $1/b$ in the multiplier costs at most $1/L_0$ per endpoint. Consequently with $W=1.94,L=10$ from FrequencyGrid, both endpoints cost
$$
                  2W/L_0+(33W+1.5L)/\pi<25.3 .
$$

The two time-centering errors above, the final sample removed before expanding in time, and the endpoint conversions of VariationAverage cost together at most $1/24+6/(256\sqrt b)+220/\sqrt b<0.1$ in scaled units. For $k>b/128$ use $2\sqrt b\,T\sum a(k)$ over that tail. Together with the linear charge $12T/\sqrt b$ for the conversion from the count to displacement this is at most $0.01T$. These estimates prove (5)–(6). For the inverse-time assertion use $c=1.5$ in the first row, first pair of FrequencyGrid. In particular $s+10/b<0.001682$.

## 3. Variation along the first rotation

For a rotation solution $Y$ at $A$ with field $f$, use the unwrapped argument $\xi=A+t-Y$ and $\zeta=\xi'$. Time translates of the solution use the translated clock. For intervals of duration $T$,
$$
 |\zeta|\le H=|A+1/2|+1+\delta,\qquad
        \operatorname{Var}(\zeta)\le vT+e .
$$
Choose a zero $z_0$ of $f$. Then $|z_0-1/2|\le\delta$. The following rows suffice:
$$
\begin{array}{c|cc}
 &v&e\\\hline
 A\le-1/2-\delta &2+6\delta-2A&4.25+10\delta\\
 -1/2-\delta\le A\le z_0&3+12\delta&6.25+18\delta\\
 A\ge z_0 &2(A+1+\delta)&4.25+6\delta .
\end{array}                                                        \tag{7}
$$
Here is a verification, including the change of the zero. Within a time period $Y$ first increases weakly and then decreases weakly by the time-translation comparison. In an open spatial strip we have
$$
       \zeta=U+\lfloor Y\rfloor-\lfloor t\rfloor,\qquad
                            U=1-f(\xi).
$$
At an integer height the spatial term may range over $[Y-1,Y]$. In each open-strip arc $\zeta$ has fixed weak sign and is monotone, by the scalar autonomous equation in $\xi$ with nondecreasing Lipschitz right side. Variation of $U$ on a monotone part is at most $|\Delta\xi|+2\delta$. The oscillation of $\zeta$ is at most $2+2\delta$.

If $A\ge z_0$, then $Y'\le1$ by $f(z_0-1)=1$. No integer can be left upwards, since just after a proposed departure the argument in the strip above is at least $A$ by that speed bound. Thus $U$ is nondecreasing. As in VariationAverage, on passing integer heights, the positive changes of $\zeta$ are charged to the increase of $U$ with at most one extra unit for a final wait. Indeed a wait has $\zeta=1$. Arrival from below and departure below use the same open-strip floor. Arrival from above can give no increase on entering a wait, and on leaving it the outgoing floor is no larger than the height term during the wait. The time floor can only increase. This also treats initial waits. Thus the total variation is at most $2(\Delta\xi+2\delta+1)+2+2\delta$. Integrating $1-Y'\le A+1/2+\delta+\{t\}$ gives $\Delta\xi\le(A+1+\delta)T+1/8$.

For $A\le z_0$ no integer can be crossed downwards, by the argument just below it at a putative departure. A contact followed by upward departure must end at a time seam if there was a wait, since the time argument just above the integer only increases within a period. These statements also follow from uniqueness on an open strip and comparison to the constant boundary using the Lipschitz bound. Hence the negative parts of $\zeta$ within a time period form a single nonincreasing portion of $\xi$ with possible flats. Upward crossings increase the spatial term. On this portion the negative variation costs at most $\int(-\zeta)_++2\delta$. The other negative changes cost at most $1+2\delta$ per period piece, including the ending seam when present. At a wait approached from above the incoming slope is at most $A+1/2+\delta+\{t_{\rm in}\}$, using the left fraction. The outgoing one from above at the seam is at least $A+1/2-\delta$. The two decreases through the wait are bounded by their difference when both are decreases. A lone decrease on arrival is at most $1+2\delta$ by $A\le z_0$. A lone decrease on leaving uses $A\ge-1/2-\delta$. Arrival from below cannot decrease to one. These are the same endpoint charges as in Section 4 of VariationAverage.

Consequently $\operatorname{Var}_-(\zeta)\le\int(-\zeta)_++(1+4\delta)(T+2)$. The integrand is at most $(1/2+\delta-A-\{t\})_+$ with integral at most $(1/2+2\delta)T+1/8$ in the middle range, by the centered primitive bound of VariationAverage. In the lower range $A\le-1/2-\delta$ there are no waits. Only actual time seams can decrease the slope outside the directed portions, and continuity of $f$ gives charge at most one per seam. Thus use $2\delta(T+2)+(T+1)$ and $(\delta-A)T+1/8$ instead. Twice the negative variation plus the oscillation bound gives (7).

## 4. Comparing integer displacements

Set
$$
        R=cA_1+0.01+d_c v,\qquad J=25.4+d_c e .
$$
Use (5) on the whole excursion, moving the time floor outside the argument and restoring it afterwards. This is possible since $f(z+1)=f(z)-1$. In [ShiftedSeams, Section 2](ShiftedSeams.md) use $R/\sqrt b$ and $J/\sqrt b$ for the time rate and fixed error. The tolerance, including the angular allowance, is bounded by
$$
          a+\frac{J+qR+0.75}{\sqrt b}+\frac{100}{b},
                             \qquad q=2 .
$$

There is a second choice for $A>1.5+\delta$ or $A<-1.5-\delta$. Use Section 3 of [DoubleAverage](DoubleAverage.md) with the present field $f$. Its primitive correction to the angular surplus has oscillation at most $2\delta\theta$ at angular separation $\theta$, by integrating $f(z)-(1/2-z)$ over a segment of length $\theta$. The absolute jumps of $\zeta$ cost at most one per boundary since the field is continuous. On a cost interval $[u,v_*]$ wholly in one of these ranges take
$$
 (m,l,j)=(u-0.5-\delta,v_*+1+\delta,2.125)
 \quad\text{or}\quad
 (-v_*-1.5-\delta,-u+1+\delta,1.125)
$$
respectively. Then $|\zeta|\ge m$ and the charged boundaries number at most $lT+j$, using the time seams and downward crossings in the first case and upward crossings alone in the second. Apply the reciprocal-slope integration by parts there with $D_m=1/(m(m+1))$. If the denominator is positive this gives the alternative
$$
                  q=\frac{1+2\delta(1/m+jD_m)}{1-2\delta lD_m}.
$$
In both arguments the adverse gap is below $0.01$, since the total tolerance in (1) is below that size. This suffices for the allowance $1.01$ in the displacement estimate.

For each row of (2) the certificate divides $[-4.25,4.25]$ into intervals of length $1/20$, takes upper bounds from (7) for the entire interval including both possibilities for an unknown $z_0$, and the better available $q$. It chooses $c$ among multiples of $1/20$ from one through four satisfying $H/c\le1.5$. It checks $J+qR+0.75<C$ on every interval. This proves (1). $\square$
