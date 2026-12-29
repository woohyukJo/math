# A return with a prescribed sequence of phases

**Status.** Hand comparison at a fixed radix. The [rational checks](../rivers/verify_short_period_band.py) supply signs, velocity bounds and the numbers for the application in [ShortPeriodBand](../rivers/ShortPeriodBand.md). The height argument is real in the existence proof, while the clock already advances in integer steps of the original iteration.

Let $b\ge2048$, $D=b-1$, $M=b^2$. Take a nonzero stable doubling cycle of length $2\le\ell\le10$, in any rotation. Write $\alpha_i=d_i/D$ with $1\le d_i<D$. Use
$$
     F_i(z)=\alpha_i-\lfloor z+\alpha_i\rfloor,\quad
     f(z)=\operatorname{avg}_i F_i(z),\qquad
     \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}.
$$
Subscript $-$ on a function denotes its left limit. With $L=\min_v\operatorname{avg}_i\{v+\alpha_i\}$ we have $L-z\le f(z)\le f_-(z)\le1-\lambda-z$. Let $p_0,q_0$ be the sign endpoints of $f$, and $p,q$ those of $Rf$ in [RotationIteration](RotationIteration.md). Put $d=1+p-q$. We use
$$
 \lambda>0.099,\quad 0.019<p\le1/6,\quad
        0.95<q\le1,\qquad 0.05<d\le1/6,\quad L\ge p .                          \tag{1}
$$
These follow on the stated finite set of rational cycles from the first integral in [CycleThreshold](CycleThreshold.md). We also have $p_0>1/4$ and $q_0<3/4$ by the occurrences of $10$ and $01$ in the binary period. In particular $f(0.2)\ge1/\ell$ and $f_-(0.8)\le-1/\ell$. Indeed the number of fractions above $1/2$ equals $\sum_i\alpha_i$ by doubling.

## 1. A discrete graph

Use time units of $b$ clocks and spatial units $M$. Let $t_i=i/b$, $0\le i\le M$, and linearly interpolate heights $X_i=X(t_i)$. For a real parameter $a$ put
$$
  u(t)=a+\frac{t-X(t)}{D},\qquad z_i=u(t_i)+\{t_i\}-X_i .
$$
At each input use the closed interval of possible increments
$$
 \boxed{\quad
 \frac1{b^2}+\frac D{b^2}\big(F_i(z_i)-\lfloor X_i\rfloor\big)
 \ \le X_{i+1}-X_i\ \le\
 \frac1{b^2}+\frac D{b^2}\big(F_{i,-}(z_i)-\lceil X_i\rceil+1\big).
 \quad}                                                           \tag{2}
$$
We use the same lower or upper rule separately with prescribed moving input costs $u_i$ replacing $u(t_i)$. This is the direct expansion on one interval of $M$ physical clocks with the spatial sum unwrapped above the first two places. In particular (2) does not require an arithmetic relation between $a$ and $X_i$.

The following costs are measured in units $1/b$. Take $r=0.2$ if $L-p\ge0.2$, and $r=0$ otherwise.
$$
 \begin{split}
 \omega_+ &=7.2+\ell/4+1.01(\ell+1)-(2+(\ell+1)/2)r,\\
 \omega_- &=3.2+\ell/4+1.50(\ell+1)-(1+(\ell+1)/2)r,\\
 \omega_0 &=2.2+\ell/4+\ell+1-(1+(\ell+1)/2)r .
 \end{split}
$$

**Return assertion.** For each rotation there is a parameter in the interval
$$
      q-1-(\omega_-+2)/b\ \le a\le\ p+(\omega_++1)/b               \tag{3}
$$
with $X_0=X_M=0$ for a solution of (2). The endpoints of this parameter interval are between $-0.065$ and $0.18$ by the [checks](../rivers/verify_short_period_band.py). On every such return,
$$
 X(t)\ge-0.7,\qquad X(t)\le t+5/b,\qquad
               h=\frac1b\max X(t)<0.05 .                          \tag{4}
$$
We will give a sharper bound on $h$ as a function of $a$. Of particular use is that the whole return, **including its initial phase**, can be translated directly in (2). The phase errors in the bound on $h$ enter only through the two short velocity integrals of Section 5.

## 2. Centered averaging with a variable input cost

Here are the displacement comparisons used below. A reference $Y$ solves the one-digit periodic equation
$$
 f(v+\{s\}-\{Y\})\le Y'\le f_-(v+\{s\}-Y+\lceil Y\rceil-1)
$$
at constant cost $v$. The clock is $s=t+\rho$ for an upper comparison and $s=t-\rho$ for a lower one. In line 3 below take the field $\min(1,f)$ throughout the reference equation.

For the upper rule in (2), require $u_i\ge v+\omega/b$ and start $X$ no higher than $Y$. For the lower rule require $u_i\le v-\omega/b$ and start $X$ no lower than $Y$. Then the adverse difference ($X-Y$ on the upper side or $Y-X$ on the lower side) at samples is below $g/b$ in each row. The initial and final samples can be arbitrary, and the bound includes the last output. In the table $H$ bounds $|1-Y'|$, $V$ bounds $Y'$ on the upper side or $-Y'$ on the lower side, and $R$ is the rate correction below.
$$
\begin{array}{c|c|c|c|r|rrr|r}
 & \text{rule} & v &\omega&\rho&H&V&R&g\\\hline
1&\text{upper}&[-.05,p+.001]&\omega_+&(2.01-r)/D&2.01-r&1.96&2.01-r&5.1-r+\ell/4\\
2&\text{lower}&[.949,1+p]&\omega_-&0&3-r&2-r&0&3.1-r+\ell/4\\
3&\text{lower, clipped}&[-.081,p]&\omega_0&0&2-r&1-r&0&2.1-r+\ell/4\\
4&\text{upper}&[.5,1.007]&28&3.1/D&3.01&1.41&3.1&5.6+\ell/4\\
5&\text{lower}&[-.96,-.80]&20&3/b&2&.2&2&3.3+\ell/4
\end{array}                                                       \tag{5}
$$
The starting difference in rows 3 and 5 may already be adverse by up to $1.2/b$. In row 5 use $v$ in the displayed range, so $f_-(v-1)\le2.861$.

**Proof.** In an upper comparison put $\xi=v+t+\rho-Y(t)$. Suppose a first sample reaches an adverse difference $g/b$ or larger. Starting at the initial sample and ending just before this failure, take the last input step on which $X_i\le\max Y$ over that step. At that step alone replace $X_i$ by the maximum plus a sufficiently small $\varepsilon>0$, keeping the upper graph bound. If the original value is smaller by $h_0\ge0$, the floor difference is at most $h_0+1$, and the change of the unwrapped argument only helps. Including the change of height, this costs at most $D/b^2$ in the output. The input cost here is held at its original value. On the lower side replace $X_i$ by the minimum minus $\varepsilon$ on the last step where it is at least that minimum, keeping the lower graph bound. The same bound holds. From this step onwards the floors are ordered relative to the continuous reference throughout each step. The new initial adverse difference is at most $V/b+\varepsilon$. The strict inequalities in the charges below absorb $\varepsilon$, which may tend to zero. If there is no such step, just use the given initial difference and the already ordered floors.

We detail the averaging. On the upper side move the integer floors out of $F_{i,-}$. Before restoring the clock floor the unwrapped argument is at least $\xi(t_i)+s_0$ where $s_0=(\omega-g)/b-\rho>H(\ell+1)/(2b)$. Use $\xi=v+t-\rho-Y(t)$ and $\xi(t_i)-s_0$ as an upper bound on the argument for the lower rule. For an interval $I$ of whole steps excluding its right endpoint,
$$
 \frac1b\sum_{i:t_i\in I} F_{i,-}(\xi(t_i)+s_0)
   \le \int_I f(\xi(t))\,dt+\ell/(4b)+H\ell^2/(4b^2) .             \tag{6}
$$
The lower bound uses $F_i(\xi(t_i)-s_0)$ and $f_-(\xi(t))$ with the opposite error.

To see this extend $\xi$ constantly beyond $I$. Average at almost every $t$ over the $\ell$ indices whose step centers $(i+1/2)/b$ lie within $\ell/(2b)$ of $t$. The phases cover a whole cycle and $|t_i-t|\le(\ell+1)/(2b)$. Strict angular separation gives the asserted integral bound before removal of this average. After integration on each step we have symmetric weights on index shifts $j$, with $|j|\le\ell/2$ and $\mathbb E|j|\le\ell/4$. These are a centered list of $\ell$ indices or an equal mixture of two such lists. To remove the weights, write $F_i(z)=\{z+\alpha_i\}-z$ and use the left fractional part for $F_{i,-}$. The bounded terms lose at most $\mathbb E|j|$ in the sum by cancellation, and the real terms at most $H\mathbb E j^2/b$ by pairing opposite shifts as in [SlidingAverage, Section 1](SlidingAverage.md). This proves (6).

Restore the integer terms. On the upper side the reference integrand is $f(w)$ at $w=v+\{t+\rho\}-\{Y\}$. The restored rate from (2) is at most
$$
               f(w)+R/b-(D/b)I_-(t),\qquad
               I_-=\lfloor t+\rho\rfloor-\lfloor t\rfloor ,
$$
since $1-f(w)\le 2+v-L\le R$ on the two upper rows. On the lower side use $w=v+\{t-\rho\}-Y+\lceil Y\rceil-1$. The rate is at least $f_-(w)-R/b+(D/b)I_+(t)$ in rows 2 and 5, where $I_+=\lfloor t\rfloor-\lfloor t-\rho\rfloor$. This uses $f_-(w)\le1-\lambda-w$. In row 3, $(1+D f_-(w))/b\ge\min(1,f_-(w))$. The clock mismatch has integral at least $\rho(T-1)$ on any interval of duration $T$ and $D\rho\ge R$. Thus the total loss from the rate correction is at most $R/b$ (use $\int I_\pm\ge0$ also when $T\le1$). On taking $\varepsilon$ down to zero the first sample of failure would have adverse difference at most
$$
       \frac{1+V+R+\ell/4+H\ell^2/(4b)}b<g/b ,
$$
a contradiction. This proves (5).

We will also compare an upper path with the line $Y=t$ at $v=-0.08$, no time shift. Since $f(v)\le1-\lambda-v<1$ and the unwrapped argument is constant, the same proof gives adverse difference below $5/b$ under $u_i\ge v+6/b$.

## 3. Existence and the two endpoints

For every solution starting at zero and every $a$ in (3), the line comparison gives $X(t)\le t+5/b$. Indeed up to a first failure $u_i\ge a-5/(bD)>-0.08+6/b$, and both sides interpolate linearly. We next show that all solutions at the lower endpoint of (3) end strictly positive and all those at the upper endpoint end strictly negative.

At the lower endpoint use a continuous clipped path on row 3 of (5), from zero at $v=p-0.02$. On all these cycles it reaches the next integer by ten periods by the trajectory check in Section 4. A reached integer cannot be crossed downwards, since the argument just below it is at most $v$ in the limit and the field there is positive. Thus the lower comparison gives $X(10)\ge1-4.6/b$. Indeed while $X_i\ge-0.01$ the required cost bound holds since $d>0.05$, and the comparison proves this starting condition by induction. From clock $10$ to the endpoint, use row 2 at $v=q$. The periodic solution from $1-d$ stays in $[1-d,1]$ by [RotationIteration, Section 2](RotationIteration.md). While $X_i\ge0$ we have $u_i\le a+b/D<q-\omega_-/b$. This proves strict positivity through the endpoint.

At the upper endpoint use row 1 at $v=p$. The periodic return from zero lies in $[0,d]$ and is at most the local time within its period. Thus the advanced clock admits the start at zero. The previous line bound gives $u_i>p+\omega_+/b$ throughout. At time $b-1$ we get
$$
                     X(b-1)\le2.01/D+(5.1+\ell/4)/b<0.005.
$$
This upper bound $0.005$ persists. In the last period at any $0<X_i\le0.005$ the argument including the spatial floor is greater than one, so the increment is negative. Here and below this uses $\alpha_i\le1022/1023$ and $b\ge2048$. From $X_i\le0$ the argument on the upper side is at least $a-0.001>0$, giving upward displacement at most $1/b$. On the last $\lfloor0.01b\rfloor$ steps the upper argument is greater than two at positive inputs and greater than one at nonpositive inputs. The former therefore lose at least $(D-1)/b^2$ per step and the latter have strictly negative output. The endpoint must be negative.

Over the closed parameter interval all finite lists of heights starting at zero and obeying (2) form a compact connected set. Indeed each lower bound on the increment is lower semicontinuous and the corresponding upper bound is upper semicontinuous, so adjoining one more height gives a closed graph, bounded on the preceding compact set. The projection has nonempty interval fibers. A disconnection would give a disconnection of the projection since no connected fiber meets both compact parts of a separation. Induct from the parameter interval. The final heights thus include zero.

Every return obeys the lower bound in (4). In the early range $a+t_i/D<0.7$ and before a first drop below $-0.7$, use row 2 with the solution at $q$ translated down by one, from $-d$. This rules out the drop. On the remaining samples, a value below $-0.7$ would stay strictly negative to the end by row 4 at $v=1/2$. Indeed the periodic solution there obtained by translating the return at $p$ by $-1/2-p$ stays in $[-2/3,-1/3]$ by (1) and the formula $d=1+p-q$. While $X_i\le0$, the moving cost is at least $0.7$. This proves the first two bounds in (4). In particular $|X'|\le3$ on a return by (1)–(3), since $-0.066<u(t)<1.19$.

For that same return we use the following endpoint estimates.
$$
 \begin{split}
 & X_{M-s}>-0.65 D/M
       &&(1\le s<\ell),\\
 & X_{M-s}>0
       &&(1\le s<\ell,\ a\ge0.005),\\
 & X_{M-l}>2 D/M &&(b\le l\le0.1M,\quad l\text{ integral}).
 \end{split}                                                       \tag{7}
$$
For the first two statements at any nonpositive input of the last $s$ steps the upper argument is at least $a+1-\ell/b>0.93$, and is greater than one if $a\ge0.005$. In the first case upward motion costs less than $0.07/b$ per step, too little to reach zero from $-0.65D/M$ in at most nine steps. In the second case the increment is strictly negative.

For the last statement suppose $X_{M-l}\le2D/M$. Thereafter at $0<X_i\le0.01$ the upper argument is above $0.8$ since $t_i\ge0.9b$. On any string of such inputs with increments measured in units $1/b$, the sum is bounded by the sum of $1/b+(D/b)F_{i,-}(0.8)$, which is negative over each full cycle and below $0.21$ per edge from above. A fresh entry from a nonpositive input is at most $1.2/b$ since the upper argument there exceeds $-0.17$. Thus $X\le5/b$ throughout by first crossing. On the last $\lfloor b/10\rfloor$ steps even a nonpositive input has upper argument above $0.8$. The same cycle estimate now applies without interruption, forcing a negative endpoint. In detail the decrease in units $1/b$ is at least
$$
       \frac{\lfloor b/10\rfloor-9}{10} \frac Db-0.1-9\cdot0.21>5 .
$$
This proves (7).

## 4. Rational velocity tests

All references used in this note are for $f$ or $\min(f,1)$. To compute a particular path from zero, let $m$ denote the lower integer in a height strip and $z=v+t-y+m$ in local time $t$. The slope of $z$ is $1-f(z)$ or its positive part for the clipped field. Integrate to the first breakpoint $1-\alpha_i$ or its integer translate, the next spatial boundary or the clock end. At a breakpoint take the right slope if positive, keep the argument constant if it is zero, and otherwise take the left slope. At an integer height use the upper strip if $v+t<p_0$, the lower strip if $v+t\ge1+q_0$, and otherwise wait until the latter condition or the end of the period. These choices solve the inclusion almost everywhere, including during waits. The [verification](../rivers/verify_short_period_band.py) checks that these linear motions terminate at each requested period end using rational arithmetic.

For $0\le z\le d$ use two nonnegative rates $v_+(z)$ and $v_-(z)$. These bound ascent at every cost strictly above $p-z$ and descent at every cost strictly below $q+z$ in the one-digit equation. We can use zero at $z=0$ by the sign interval. For a positive rate bound at $z>0$, follow the path at the stated endpoint for $j$ periods. If its signed displacement (height on ascent or negative height on descent) is at most an integer $k$, take $\max(0,k/j)$. Indeed at a strictly more favorable cost we can repeat the tested path, translating by the signed integer at each restart. Order and translation by integers give the bound on the long-time rate from any initial height, and arbitrary clock origin is allowed by dropping two partial end periods. A bound **below** on the signed rate follows in the same way when the signed displacement is at least $k$, with the comparison cost strictly decreased for a lower bound on ascent or increased for a lower bound on descent.

Such a signed rate bound $V$ holds for every reference trajectory at a strictly separated cost on $j'$ whole periods with additive error one, in the required direction. Indeed at that same origin use the opposite extremal displacement on $j'$ periods at an intermediate cost. Superadditivity or subadditivity of that extremum gives the claimed bound there without additive error, by the long-time result. Then compare by translating the initial height by an integer, costing at most one. This is the argument of [RotationIteration, Section 1](RotationIteration.md).

On a noninteger duration the error is at most $1.5$. To see this, take an upper bound $V$ on signed rate through duration $j'+\tau$, where $j'$ is integral and $0\le\tau<1$. Instantaneous signed speeds at time phase $s$ lie between $g(s)$ and $1+g(s)$ almost everywhere, with $g(s)=f(v+s)$ for ascent and $g(s)=-1-f(v+s)$ for descent. Arrange $g$ in decreasing order as $g^\downarrow$ on $[0,1]$, reversing the time coordinate on descent. Restricting to the first $j'$ periods or extending to $j'+1$ bounds the error by one plus the smaller of
$$
 \int_0^\tau(1+g^\downarrow-V),\qquad
                 \int_\tau^1(V-g^\downarrow).
$$
Weight these by $1-\tau,\tau$ respectively. The weighted sum is
$$
 \tau(1-\tau)+\int_0^\tau g^\downarrow-\tau\int_0^1 g
     =\tau(1-\tau)+\int_0^w(f(v+s)+v)\,ds,
$$
with $w=\tau$ for ascent and $w=1-\tau$ for descent. Here $\int_0^1 f(v+s)\,ds=-v$. For each translated fractional part its integral over a length $w$ is at most $w-w^2/2$ by taking the largest possible values. Subtracting $\int_0^w s\,ds=w^2/2$ gives $\int_0^w(f(v+s)+v)\,ds\le w(1-w)$. Thus the extra error is at most $2\tau(1-\tau)\le1/2$. A lower bound follows by changing direction. Combining with (5) yields, on every interval of duration $T$ of a return,
$$
 \begin{array}{ll}
    u\ge p-z+(\omega_++0.05)/b &\Longrightarrow
                              \Delta X\le v_+(z)T+1.52,\\
    u\le q+z-(\omega_-+0.05)/b &\Longrightarrow
                             -\Delta X\le v_-(z)T+1.52 .
 \end{array}                                                       \tag{8}
$$
Use rows 1 and 2 with the required strict change of cost by less than $0.05/b$. The comparison begins at the actual height on the first complete step, with the indicated time shift. The two partial steps cost at most $6/b$ and the adverse error at most $9/b$. The interval may be shorter than one step. The same reasoning with row 4 gives $\Delta X\le-F T+1.52$ if $F>0$ is a tested lower bound on descent at $q+0.006$ and $u\ge q+0.0061+28/b$. Here the reference cost is $q+0.0061$, and one may take the extra $2F/b$ for the two partial steps within $1.52$ since $F\le3$.

## 5. The two areas

Let $x=p-a$, so $-(\omega_++1)/b\le x\le d+(\omega_-+2)/b$. On any grid $0=z_0<\cdots<z_s\le d$ the following are independent bounds for the maximum $h$ in (4).
$$
 \begin{array}{ll}
 x+(\omega_++0.1)/b\le z_s\quad&
 h\le\displaystyle\frac{1.52}b+
       \sum_{i=1}^s\frac{v_+(z_i)(z_i-z_{i-1})+1.52/b}{1-v_+(z_i)},\\
 d-x+(\omega_-+1.1)/b\le z_s\quad&
 h\le\displaystyle\frac{1.52}b+
       \sum_{i=1}^s\frac{v_-(z_i)(z_i-z_{i-1})+1.52/b}{1+v_-(z_i)} .
 \end{array}                                                        \tag{9}
$$
In the first row take all rates below one. Either row may use $s=0$ when its condition holds.

Indeed $X(t)\le t+5/b$ gives $u(t)\ge a-5/(bD)$. On the portion up to a maximum of $X$, consider the levels $p-z_i+(\omega_++0.05)/b$ in increasing order. For the smallest level begin at time zero, since $u$ stays above that level. For each subsequent level take the last time through the maximum with $u$ at or below the level, using time zero for the empty set. Consecutive cuts are ordered. Each nonempty part stays above the corresponding lower level and has net increase $\Delta u$ at most the corresponding mesh length. For the final part after the highest cut use zero rate. Applying (8) with $T=D\Delta u+\Delta X$ gives the first sum, using $D/b<1$.

From the maximum to the endpoint take first attainments of the levels $q+z_i-(\omega_-+0.05)/b$ in increasing order, using the start if already above the level and the end if never attained. Use zero rate on the initial part. Each subsequent nonempty part stays below its assigned upper level and its net increase in $u$ is again at most the corresponding mesh length. If the final level is reached, discard the remainder since $u(b)=a+1+1/D$ is at most that level by the second condition in (9). Thus $\Delta u\le0$ on the discarded portion and $\Delta X\ge0$. The net descent to zero is bounded by the second sum using (8). Neither argument requires monotonicity of $u$.

The arithmetic verification uses the smaller applicable bound, minimizing over partitions of the indicated grid. It gives $h<0.05$ on the full range in (3), proving (4). There is a useful exclusion before the application to integer coefficients. With $F$ from Section 4, a tested upper bound $h\le w$ cannot hold at a return if
$$
                   F(d-x-0.0061-29/b-w)>w+2/b .                      \tag{10}
$$
Indeed on the final interval of length $T=b(d-x-0.0061-29/b-w)$ we have $u(t)\ge a+(t-bw)/D\ge q+0.0061+28/b$. Thus by row 4 the height starts that interval at least $F T-1.52$ above its final zero, contradicting the bound $bw$. $\square$
