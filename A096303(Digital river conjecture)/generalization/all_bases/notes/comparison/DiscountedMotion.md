# A correction determined by future phase errors

**Status.** Hand proof with [scalar arithmetic](verify_discounted_motion.py) for the application. This compares a discrete trajectory to the first rotation of the affine field, uniformly in its initial phase. It uses the exponential kernel on the positive half-line. The sign of the linear term in the equation for the gap determines this choice.

The idea is to solve for a bounded correction **backwards** in time. Its value at a clock is the discounted sum of all subsequent errors. Fourier estimates on this sum have a single endpoint. In addition, the squared derivative of the correction is controlled by the squared error. This allows the reference path to depend on the forcing.

## 1. A criterion at a fixed base

Write $F_i(x)=\alpha_i-\lfloor x+\alpha_i\rfloor$, $f(x)=1/2-x$ and $G=Rf$ as in [RotationIteration](RotationIteration.md). The phases are $\alpha_i=\{a2^i/m\}$ with $m>1$ odd, $(m,a)=1$, $b=dm+1$, $b\ge2^{22}$. Put $\ell=\operatorname{ord}_m(2)$, $P=b/\ell$ and $t_0=\varphi(m)/\ell$. Use either of the two discrete comparisons of [ClockMatching, (1)](ClockMatching.md), with an arbitrary starting phase $l$, real starting height, $|X_{i+1}-X_i|\le11/b$ and cost $A_i$. Thus
$$
 X_{i+1}-X_i\ \gtreqless\
       \frac1{b^2}+\frac{b-1}{b^2}F_{i+l}(A_i+\{i/b\}-\{X_i\}).
$$
The lower side uses $\ge$ and the upper side $\le$.

Take an integer $N\ge2$ with $(k,m)=1$ for $1\le k<N$. Fix $\sigma>0$ and a time radius $h>0$ with $Ph<1/2$ and $2\sigma N\le S=1/(\pi h)$. Define
$$
 \begin{gathered}
 w_k=\frac{1+x(1-x)/4-x^3}{\pi k},\qquad x=k/N,\qquad
 W=\sum_{k=1}^{N-1}w_k,\qquad D=\frac{P}{\sqrt{db}},\\
 p=1+\frac1{12P^2},\qquad q=p+\frac1{2P},\\
 M=\frac1{2N}+\left((1-1/t_0)D+2P/b\right)W+\frac8b,\qquad
 L=M+WD\sqrt{\frac{2q}{3Ph}},\\
 U_k=\sqrt{\left(p+q\frac{(.804+L)^2}{\sigma^2}\right)
          \left(x_k+\frac1{1+x_k}\right)},\qquad x_k=\pi k\sigma/P,\\
 V_k=\frac1{4\pi k\sigma}
                   +\frac{1.5+\log(S/(2k\sigma))}{\pi P},\\
 \delta=M+D\sum_{k=1}^{N-1}w_k(U_k+V_k),\quad
                      E=h/3+5.1h^2 .
 \end{gathered}                                                       \tag{1}
$$

**Theorem.** Assume $\delta\le.02$, $|A|\le3.07$, and $\delta+5.1h+E+25/b\le\eta\le.03$. For every positive integer $n$,
$$
 \begin{aligned}
 A_i\le A-\eta\quad&\Longrightarrow\quad
             X_{nb}-X_0\ge nG(A)-1-2\delta-E-13/b,\\
 A_i\ge A+\eta\quad&\Longrightarrow\quad
             X_{nb}-X_0\le nG_-(A)+1+2\delta+E+13/b
 \end{aligned}                                                       \tag{2}
$$
in the lower and upper rules respectively.

## 2. Constructing the correction

Take a reference $Y$ for the affine field at cost $A$ on $[0,\infty)$ with $Y(0)=X_0$. Use $\xi=A+t-Y(t)$. Then for almost every $t$ one can write
$$
        Y'=f(\xi)+\lfloor t\rfloor-j(t),\qquad
          \lceil Y\rceil-1\le j(t)\le\lfloor Y\rfloor .
$$
In particular $|\xi'|\le4.57$. With $c=A+1/2$ we have
$$
 |\xi'-c|\le \max(\{t\},1-\{t\}),\qquad
               \int_0^\infty e^{-s}|\xi'(t+s)-c|^2\,ds<.804^2 .     \tag{3}
$$
For the last bound fold into one period. The decreasing rearrangement of the right side of the first bound is $1-s/2$ on $(0,1)$ since it is uniform on $[1/2,1]$. Integrating its square against $e^{-s}/(1-e^{-1})$ gives less than $.646$. This rearrangement bound also follows by integrating the superlevel sets against the decreasing weight.

Let $K_h$ be the symmetric triangular density of radius $h$ and put
$$
   \psi(t,z)=\int K_h(u)\left(\{z+\alpha_{\lfloor b(t+u)\rfloor+l}\}
                                                 -\frac12\right)\,du .
$$
At a jump in $z$ allow the interval between the two one-sided values. For $\epsilon=-8/b$ on the lower side and $8/b$ on the upper, use a bounded absolutely continuous correction $e$ solving
$$
         z(t)=\xi(t)+e(t),\qquad e'=e-\psi(t,z(t))-\epsilon            \tag{4}
$$
with a measurable permitted value of $\psi$. The same selection is used throughout.

For existence on a finite time interval prescribe zero terminal value and smooth the graph in $z$ by a nonnegative approximate identity. The usual final-value solution has $|e|\le1/2+8/b$ by the integrating factor, hence a uniform Lipschitz bound. Let the smoothing radius tend to zero and the terminal time tend to infinity. Compactness on bounded intervals gives a solution of (4), since convolution in time is continuous in the finite list of phase weights and the limiting graph at each spatial jump contains the entire interval of one-sided values. Explicitly, integrate the local upper and lower bounds on the approximations about a time of differentiability, then shrink that neighborhood to the time. The selected value is given almost everywhere by (4).

Write $B_t(s)=\psi(t+s,z(t+s))+\epsilon$ and use the norm with density $e^{-s}$ on $s\ge0$. Two consequences of boundedness are
$$
 \boxed{\quad e(t)=\int_0^\infty e^{-s}B_t(s)\,ds,\qquad
    |e(t)|^2+\int_0^\infty e^{-s}|e'(t+s)|^2ds=\|B_t\|_2^2 .\quad}   \tag{5}
$$
The second identity follows by expanding $(e-e')^2$ and integrating the derivative of $e^{-s}e(t+s)^2$.

## 3. The motion of the corrected path

Use the sawtooth polynomials of [OneMeshAverage, Section 1](OneMeshAverage.md) at **zero translation**, namely $p_N(x)\le\{x\}\le 1-p_N(-x)$. Their constant errors are $\mp1/(2N)$ and the paired absolute weights are at most $w_k$ by (4) there. Write
$$
        A_k(t)=\int K_h(u)\mathrm e(k\alpha_{\lfloor b(t+u)\rfloor+l})\,du .
$$
For the time means of these functions we have
$$
              \sum_{k=1}^{N-1} w_k|\bar A_k|
                        \le W((1-1/t_0)D+2P/b).
$$
Indeed (2) of [CosetEnergy](CosetEnergy.md) applies to the difference from the uniform mean on all units. Use decreasing weights. For the latter mean all frequencies used are units, so its magnitude is at most $1/\varphi(m)\le P/b$ by the Ramanujan sum, already enough.

By the complete sum of [PrimitiveAverage, Section 2](PrimitiveAverage.md), at any nonzero time frequency $vP$ the magnitude of the coefficient of $A_k$ is bounded by
$$
              D\left(\frac{\sin(\pi vPh)}{\pi vPh}\right)^2 .
$$
Here $k$ is prime to $m$. The mean square of $A_k-\bar A_k$ on a period is at most $2D^2/(3Ph)$ by Parseval applied to the triangular density periodized with spacing $1/P$. Indeed its copies have disjoint interiors. For a periodic function of period $1/P$, the squared norm on the discounted half-line starting at any point is at most $1/[P(1-e^{-1/P})]$ times its mean square, by summing the geometric series. This factor is at most $q$ by $\coth x\le 1/x+x/3$ for $x>0$, obtained by multiplying by $\sinh x$ and comparing power series.

The two polynomial inequalities now give $\|B_t\|_2\le L$. In fact the oscillatory majorant is $\sum w_k|A_k(t)-\bar A_k|$ for either sign, also at jumps and at variable spatial arguments. By (3) and (5),
$$
           \left(\int_0^\infty e^{-s}|z'(t+s)-c|^2\,ds\right)^{1/2}
                                                     \le .804+L .     \tag{6}
$$

## 4. One endpoint in time

For fixed $t$ and $k>0$ put
$$
 \begin{aligned}
 Z_v&=\int_0^\infty e^{-s}\mathrm e(kz(t+s)+vPs)\,ds,\\
 B_v'&=\int_0^\infty e^{-s}\mathrm e(kz(t+s)+vPs)(z'(t+s)-c)\,ds.
 \end{aligned}
$$
Here the prime in $B_v'$ labels the integral containing the derivative. By folding again into $[0,1/P)$ and applying Parseval,
$$
   \sum_{v\in\mathbb Z}|Z_v|^2\le\frac1{2P}\coth\frac1{2P}\le p,
            \qquad\sum_{v\in\mathbb Z}|B_v'|^2\le q(.804+L)^2 .
$$
For the first bound integrate the square of $e^{-s}/(1-e^{-1/P})$ on this interval and divide by $P$. For the second use Cauchy–Schwarz over the copies with weights $e^{-(s+j/P)}$, whose sum is at most $1/(1-e^{-1/P})$, and then (6).

Set $D_v=1-2\pi\mathrm i(vP+kc)$ and $a=2\pi k\sigma$. Integration by parts gives
$$
 D_vZ_v=\mathrm e(kz(t))+2\pi\mathrm i k B_v',\qquad
 Z_v=\frac{a^2Z_v+2\pi\mathrm i k\overline D_v B_v'}{a^2+|D_v|^2}
                  +\frac{\overline D_v\,\mathrm e(kz(t))}{a^2+|D_v|^2}.
$$
The sum of absolute values of the first term over $v$ is at most $U_k$. Indeed at each $v$ apply Cauchy–Schwarz with components $Z_v,B_v'/\sigma$, then sum by Cauchy–Schwarz and use
$$
     \sum_v\frac{a^2}{a^2+|D_v|^2}
      \le\sum_v \frac{(k\sigma)^2}{(k\sigma)^2+(vP+kc)^2}
      \le x_k\coth x_k\le x_k+\frac1{1+x_k}.
$$
For the middle inequality the periodic sum is largest at zero shift since its Fourier coefficients are $x_k\exp(-2|j|x_k)$, $j\in\mathbb Z$, by the integral of the Cauchy kernel. Summing the geometric series gives the stated value. The last inequality follows from $\exp(2x)\ge1+2x+2x^2$.

For the second term keep the time smoothing. At $y=vP$ it costs at most
$$
          \frac1{2\pi}\min(1,S^2/y^2)
                     \min(1/(2k\sigma),1/|y+kc|).
$$
Use the bounded value of each minimum at a zero denominator. The sum on the lattice is at most its peak majorant $1/(4\pi k\sigma)$ plus $1/P$ times the integral with centers aligned. To see this, write the two factors as integrals of indicators of superlevel intervals. An intersection contains at most one plus its length divided by $P$ grid points, and its length can only increase by aligning the centers. Splitting the integral at $2k\sigma$ and $S$ gives exactly the bound $V_k$ of (1).

Together with the time coefficients of $A_k$, the two polynomial inequalities and the first identity in (5), this proves $|e(t)|\le\delta$ uniformly. In particular $|z'|\le4.57+\delta+1/2+8/b<5.1$.

## 5. Comparison on the original clock

Take the reference height
$$
          Y_*(t)=Y(t)\mp\delta-e(t)
$$
with the minus sign on the lower side. There $Y_*\le Y$, and on the upper side $Y_*\ge Y$. Equation (4) gives
$$
            Y_*'=f(z)+\psi(t,z)+\lfloor t\rfloor-j(t)+\epsilon .
$$
We use one elementary time-smoothing inequality. On any interval $I$,
$$
   \int_I F_{\lfloor bt\rfloor+l}(z(t)-5.1h)\,dt
                      \ge\int_I (f(z)+\psi(t,z))\,dt-E .             \tag{7}
$$
For the upper version use $F_{i,-}(z(t)+5.1h)$, the opposite inequality and $+E$. Extend $z$ constantly at the two ends. Translate by $u$ in the density $K_h$. On the translated interval, monotonicity controls the change in argument by $5.1h$, including the one-sided limits since $|u|<h$ almost surely. Replacing the translated interval by $I$ costs at most $|u|$ for the fractional part. The real linear term for the two opposite translates costs at most $5.1u^2$ on average by pairing at the endpoints. Integrate and use $\int |u|K_h(u)\,du=h/3$. This proves (7) for every selection at the jumps.

Interpolate the discrete heights in time units $b$. On a lower adverse excursion with $12/b\le Y_*-X\le E+13/b$ we have $X_i<Y$ at the containing step and $\lfloor X_i\rfloor\le j(t)$. Writing $t_i=i/b$, we also have
$$
       A_i+t_i-X_i\le \xi+e+\delta-\eta+E+25/b
                         \le z-5.1h .
$$
Here one may first increase $A_i$ to $A-\eta$ by monotonicity. At that cost the original argument has magnitude below $4.1$, so restoring the slope multiplier $(b-1)/b$ and the constant term costs at most $8/b$ per time unit. Thus
$$
      X'\ge F_{\lfloor bt\rfloor+l}(z-5.1h)+\lfloor t\rfloor-j(t)-8/b .
$$
By (7) and $\epsilon=-8/b$ the adverse increase on this excursion is at most $E$. Initially $X_0=Y(0)\ge Y_*(0)$, so the upper end of the excursion band cannot be reached. On the upper side reverse the comparisons using $X_i>Y$, the left limit of $F_i$ and $\epsilon=8/b$. Finally $|Y_*-Y|\le2\delta$. The full-period displacement bounds of [RotationIteration](RotationIteration.md) give (2). $\square$

## 6. Removing entire denominators from the phase scan

In [AllPeriods22](../rivers/AllPeriods22.md) let $B=2^{22}$, $B\le b<2B$, $4Bm>b^2$, so $1\le d\le3$. Use (2) on every denominator satisfying
$$
               t_0\le2,\qquad 2b\ge(t_0+1)B,\qquad
                         1000b\le1009d\varphi(m).                   \tag{8}
$$
The conclusion holds simultaneously for every numerator and every starting phase. More precisely one can take $\eta=.01516$ and displacement allowance $1.032$ in place of $1+2\delta+E+13/b$. Also $g_*/b>.48$ for the fast test.

Take $N=108$, $\sigma=1.15$ and $h=.18/\sqrt b$. The last inequality of (8) gives
$$
       dt_0\le P\le1.009 dt_0,\qquad
               m/\varphi(m)<1.009.
$$
A prime divisor $p<108$ would give $m/\varphi(m)\ge p/(p-1)>1.009$, so the coprimality hypothesis holds. The [rational calculation](verify_discounted_motion.py) uses the lower radix $(t_0+1)B/2$ and the two endpoints for $P$. Here are the outward bounds.

* Use the lower endpoint of $P$ in $p,q$ of (1) and the upper one in $D$. In $L$ the factor $D/\sqrt{Ph}=\sqrt{P/(.18 d\sqrt b)}$ increases with $P$.
* With $y=\pi k\sigma$, the square of the frequency factor in $D U_k$ before dividing by $db$ is $P(y+P^2/(P+y))$, increasing in both $P$ and $y$. In $D V_k$ the term with the logarithm uses $(1.5+\log(c\sqrt b))/\sqrt b$ for $c=1/(.36\pi k\sigma)$. It decreases here because $c\sqrt b>1$.
* In upper bounds use $\lfloor\sqrt b\rfloor$ and $\lfloor\sqrt{db}\rfloor$ in denominators, with the preceding monotonicity for the logarithmic term. The bracket $3.14159<\pi<3.14160$ suffices. The square-root routine rounds upwards on a binary grid. The logarithm uses powers of two and the positive series in $(x-1)/(x+1)$ on $[1,2]$, with a geometric tail. Across all six pairs the largest price rounded upwards to millionths is $.015085$, and the largest excess over unit displacement allowance is $.029407$.
* For the fast bound use the lower sawtooth polynomial at mesh 800 on the reflected full mean. By [CosetEnergy, Sections 1–2](CosetEnergy.md) and partial summation with (4) of OneMeshAverage,
$$
 \lambda\ge \frac12-\frac1{1600}-
         \left((1-1/t_0)D+2P/b\right)\frac{1.125+\log800}{\pi}.
$$
For clarity, on all units the absolute Ramanujan sums at $1\le k\le n$ total at most $n\,2^{\omega(m)}$ by summing $j\mathbf1_{j\mid k}$ over $j\mid m$ with $m/j$ squarefree. After division by $\varphi(m)$ this gives the $2P/b$ coefficient by CosetEnergy. Thus no additional coprimality assumption through 799 is needed. The two losses total less than $.0039$, and [PrimitiveReward](PrimitiveReward.md) gives $g_*/b>.48$.

To use this estimate in Section 2 of AllPeriods22 take the same affine velocity $G$ and the same $h_*=2.72/\sqrt b$ in [ReflectedWindows](ReflectedWindows.md). In the rate $R_*$ there replace $1.013$ by $1.034$, since $1.032\cdot3072/3069<1.034$. The fixed allowance $230/b$ per piece still holds by $14\cdot15+15\cdot1.034<230$. Thus
$$
 R_*=(1.034\cdot3.62/(2h_*)+460)/b,\qquad
          \rho=3R_*<.003,\qquad g_0=R_*+711/b<.001 .
$$
The smaller price pays for the increased rate, since
$$
   .01516+h_*+\frac b{b-1}(\rho+g_0)+1/b
                 <.01522+5.44/\sqrt b+2600/b .
$$
The right side is exactly the cost already allowed in AllPeriods22. Consequently the other parts of that proof are unchanged. Condition (8) suffices without classifying any spatial frequencies. The [current calculation](BlockGrid.md) uses the joint bound of [OrbitAverages](OrbitAverages.md) for all denominators.
