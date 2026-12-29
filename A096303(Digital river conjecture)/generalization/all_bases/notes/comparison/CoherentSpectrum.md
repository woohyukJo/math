# Combining the oscillatory term with the change of slope

**Status.** A hand comparison for every initial phase, with a finite calculation over intervals of slopes and frequency spacings. The [grid proof](CoherentGrid.md) gives the arithmetic behind the estimates. The [script](verify_coherent_spectrum.py) evaluates the sums with [C integer arithmetic](coherent_spectrum.c).

Take $B=2^{24}\le b<2B$ and $P=b/\ell\in[2,48)$ for the period $\ell$ of a nonzero stable doubling cycle. Use the centered continuous field $f$ with $K=88$ and the first velocity $G=Rf$ of [JumpSpectrum](JumpSpectrum.md). Thus the spatial smoothing is the sum of two independent uniforms on $[-a/2,a/2]$ with $a=1/(\pi K)$. Time and height are in units of $b$ and $b^2$ respectively.

**Theorem.** For $|A|\le3.07$ the lower and upper rules of [ClockMatching, (1)](ClockMatching.md) at costs $A-\eta_2,A+\eta_2$ respectively satisfy
$$
      X_{Nb}-X_0\ge N G(A)-1.012,\qquad
      X_{Nb}-X_0\le N G_-(A)+1.012
$$
for every positive integer $N$, with
$$
            \eta_2=a+\frac{C-1.91}{\sqrt b}+\frac{1.91}{4096}
                              +\frac{260}b .                        \tag{1}
$$
Each row includes its lower endpoint. The last column bounds a charge at angular scale $1/4096$ and is rounded up.
$$
\begin{array}{c|r|r@{\qquad}c|r|r}
 P&C&\text{charge}&P&C&\text{charge}\\\hline
 [2,3)&41.4&41.083&[12,16)&42&41.807\\
 [3,4)&42&41.893&[16,20)&42.3&42.164\\
 [4,5)&42&41.855&[20,24)&41&40.776\\
 [5,6)&42.9&42.711&[24,32)&41.4&41.232\\
 [6,8)&42&41.752&[32,40)&41.1&40.930\\
 [8,12)&42.5&42.316&[40,48)&40.7&40.544
\end{array}                                                         \tag{2}
$$

## 1. The residual on a free arc

Take a reference solution $Y$ at $A$ with clock $t'=t\mp\rho$ on the lower and upper sides respectively. Write
$$
     \xi=A+t'-Y,\qquad u=\xi',\qquad a_0(\xi)=-f'(\xi).
$$
Off time seams and integer heights,
$$
         u=1-f(\xi)+\lfloor Y\rfloor-\lfloor t'\rfloor,
                       \qquad u'=a_0(\xi)u .
$$
On an integer wait $u=1$. Use $d,\epsilon,d_s$ for upper bounds on $\|f-(1/2-x)\|_\infty,\|1+f'\|_2,\|1+f'\|_\infty$. Use [CosetEnergy, (3)](CosetEnergy.md) with $P$ at the row's upper endpoint and $h=\lfloor4096/(P_{\max}-1)\rfloor$. In particular $d\le.023$ and $|u|\le H=1+|A+1/2|+d<4.6$.

Apply Section 1 of JumpSpectrum with triangular time radius $L_0=.373/4096$. For the integral over any time interval of duration $T$, this uses angular allowance $a+HL_0$ and end loss $L_0/3+HL_0^2$. The second part of the loss is below $.001/\sqrt b$. The comparison of the linearly interpolated steps costs at most $12T/b$, and a further $20/b$ in the angular allowance suffices in (3) of that note. These facts use the step bound $11/b$ of ClockMatching and do not require its interval of costs to be attained by the original integer comparison.

In the units in which the displacement error is multiplied by $\sqrt b$, use the following weights on the two signs of the spatial frequency $k\ge1$ and every nonzero integer time frequency $v$. With $m$ the reduced phase denominator write
$$
 g=(m,k),\quad n_g=\operatorname{ord}_{m/g}(2),\quad B_g=b/n_g,\quad
  A_k=\frac1{\pi k}\left(\frac{\sin(k/K)}{k/K}\right)^2.
$$
Use order one at modulus one. The weight is at most $A_k B_g/\sqrt g$, with an optional further factor
$$
              W_v=\min(1,3500^2/(vB_g)^2),
$$
since $1/(\pi L_0)<3500$. This is the complete reduced-period coefficient estimate of JumpSpectrum. We use the coset energy bound only on the field of the full mean.

Put $x=(ku-vB_g)/\sqrt k$. For the primitive of the oscillation with phase $k(\xi+\text{constant})-vB_gt$, use multiplier $L(x)/(2\pi\mathrm i\sqrt k)$, with $L$ an odd, continuous, piecewise smooth function possibly taking complex values. Then on a free arc the residual after integration by parts has absolute value at most
$$
 \begin{split}
 R(x,u)&+D(x)|1-a_0(\xi)|\,|u|,\qquad
 D(x)=\frac{|L'(x)|}{2\pi},\\
 R(x,u)&=\left|1-xL(x)+\frac{\mathrm i u}{2\pi}L'(x)\right|.
 \end{split}                                                       \tag{3}
$$
Indeed differentiating the exponential and the multiplier produces the terms $xL(x)$ and $u'L'(x)/(2\pi\mathrm i)$. Replacing $u'$ by $u$ in that expression leaves the stated error. At a knot take the larger of the one-sided estimates. On a level set of $x$ its derivative is zero almost everywhere, so either derivative in the original identity suffices there. For real $L$ the two terms within the modulus are perpendicular. On waits we use only real multipliers, for which $|1-xL(x)|\le R(x,1)$.

The endpoint charge for both ends uses $W_v|L(x)|/(\pi\sqrt k)$ at the worst endpoint. A slope jump may be charged by integrating $D(x)$ over the intervening slopes. At a unit jump we may instead use
$$
   Z(y)=\frac{|L(y+\sqrt k/2)-L(y-\sqrt k/2)|}{2\pi\sqrt k},
   \qquad y=(k u_{\rm mid}-vB_g)/\sqrt k,                           \tag{4}
$$
with $u_{\rm mid}$ the midpoint slope. Use the choice of $L$ throughout the excursion, including at jumps. We may conjugate a complex multiplier on an interval of costs forcing $u<0$ throughout. Then the norms at negative slopes have the bounds for positive slopes by conjugation and oddness, after changing the sign of $v$. For real multipliers this symmetry always holds. In particular the argument of a kernel bound below is the absolute slope, or the absolute midpoint slope in (4).

## 2. A simultaneous angle and clock adjustment

Denote the sums of the four kernels above, including their infinite tails, by $\mathcal R(w)$ at absolute slope $w$, and by uniform upper bounds $D_*,J_*,Z_*$ for the derivative, both endpoints and a unit jump. Use $Z_*\le D_*$ by taking the minimum. We keep the dependence on $w$ in the first sum.

For $\tau,\beta\ge0$, either both zero or both positive, define
$$
  \Phi(w)=\inf_{s\ge0}\big(\tau s+\beta w(1-s)^2\big)
      =\begin{cases}
         \beta w&2\beta w\le\tau,\\
         \tau-\tau^2/(4\beta w)&2\beta w>\tau .
        \end{cases}
$$
Suppose that for the slopes of the given cost
$$
                   \mathcal R(w)\le r_0+k_0 w+\Phi(w)              \tag{5}
$$
with $r_0,k_0$ nonnegative. Reserve angular separation $\theta=\tau/\sqrt b$ in the argument comparison. When $\tau>0$, write $a_\theta$ for the quotient of the resulting surplus by $\theta$, as in [CosetEnergy, Section 3](CosetEnergy.md). Since $f$ is nonincreasing, this quotient is nonnegative. In (5) use $s=a_\theta(\xi)$. Then $\tau a_\theta(\xi)$ is paid by the actual angular surplus in the comparison. For the remaining term we have $\|1-a_\theta\|_2\le\epsilon$. This permits a saving even on a slope range containing zero.

In fact, on a monotone part of $\xi$ of length $l$ in the argument variable,
$$
 \begin{split}
       \int |1-a_0(\xi)|\,|u|\,dt &\le\epsilon(l+1/4),\\
       \int |1-a_\theta(\xi)|^2 |u|\,dt &\le\epsilon^2(l+1).
 \end{split}
$$
The first inequality uses the whole periods and $\sqrt x\le x+1/4$ on a remainder of length $x$. The second also follows by periodicity. Both hold on intervals with flat parts. Consequently the time and continuous variation charges after the angular gain, before counting jumps, are at most
$$
      rT+k\int |u|\,dt+e_0 N_{\rm mon}+J,\quad
 \begin{cases}
    r=r_0+12/4096,\quad J=J_*+.001,\\
    k=k_0+D_*\epsilon+\beta\epsilon^2,\\
    e_0=D_*\epsilon/4+\beta\epsilon^2 ,
 \end{cases}                                                       \tag{6}
$$
where $N_{\rm mon}$ is the number of monotone parts. For a slope interval not containing zero use one, and otherwise use $2(n+1)$ with $n$ interior time seams, as in [SeamVariation, Section 2](SeamVariation.md). Its argument below a zero uses at most one change from a negative slope to a positive one within each period. Above a zero the slope stays nonnegative. The estimate counts no extra expense for subdividing a monotone part at interior jumps of the slope, since the integral is in the continuous variable $\xi$.

## 3. Counting the jumps

Write the resulting error including jumps as $RT+Sn+E$. Begin with (6), adding $e_0$ to $J$ for one monotone part or $2e_0$ to both $J$ and $S$ if using the other bound. The following formulas specify the remaining additions. An individual cost cell is $[a_1,b_1]$. It can be clipped at branch endpoints and tested on each resulting branch separately. Write
$$
             r(M,y)=\frac{y}{1+1/(2M)},\qquad
                  z(M)=\frac{1+1/M}{8(1+1/(2M))}.
$$
At the low costs take $M=1.5-a_1+d$, $y=r(M,1-a_1+d)$ and $z=z(M)$. Then $\Delta Y\le yT+z$, as in JumpSpectrum, Section 3. This bound applies also in the middle case below. At a wait there use the spatial fraction one in the upper velocity bound. This does not affect integration against $Y'$.

**Increasing height**, $b_1\le-.5-d$. Put $l=(1.5+b_1+d)_+$, $v=y-1+l^2$ and $e=z+\mathbf1_{l>0}/4$. We have $\int|u|\le vT+e$ by JumpSpectrum. The jumps cost at most $Z_*(n+\Delta Y+1)$ since the height increases with no waits. At a simultaneous time and spatial seam the two jumps cancel. Add
$$
           (kv+Z_*y,\ Z_*,\ ke+Z_*(z+1))
$$
to $(R,S,E)$.

**Middle costs**, $-.5-d\le A\le.5+d$. We need this branch only below the sign plateau, so $A$ lies below every zero of $f$. Put $l=.5+d-a_1$ and $v=1+l^2$ for $l\le1$, $v=2l$ otherwise. As in SeamVariation,
$$
      \int|u|+\Delta Y\le vT+1/4,\qquad
             \text{total absolute size of jumps}\le n+\Delta Y+2 .
$$
In particular the second estimate includes the arrivals and departures at waits. No integer can be crossed downwards, so $\Delta Y\ge-1$. Add
$$
  \left(kv+(D_*-k)_+y,\quad D_*,\quad
        k/4+2D_*+(D_*-k)_+z+(k-D_*)_+\right).
$$
This uses the coefficient $D_*-k$ of $\Delta Y$ before inserting either bound.

**Increasing argument**, $A\ge.93$. Now take $M=b_1+.5+d$, $y=r(M,b_1+d)$, $z=z(M)$, so $-\Delta Y\le yT+z$. Use $v=1+y$, $e=z$ for the integral of $|u|$. Above $1.5+d$ the height is strictly decreasing. Take $j=Z_*$ and $w=0$ there, counting a double jump at coincidence by the two unit jumps. If the cell can include lower costs take
$$
                       j=D_*,\qquad w=D_*(1.5+d-a_1)_+ .
$$
Add
$$
                  (kv+jy,\quad j+w,\quad ke+j(z+1)+w).
$$
To check the wait term, decreases of the slope cost at most $n-\Delta Y+1$ by SeamVariation. They are charged to time seams and to downward crossings, including any final arrival from above. At a wait the slope is one. An arrival from above followed by a wait costs at most one for the arrival and one more if coincident with a time seam. A departure down after waiting has zero limiting height velocity, because the upper boundary velocity in the lower strip passes continuously through zero. There is no wait just before a time seam since $f(A)<0$, and no integer can be left upwards. An arrival from below on the way up to a wait can increase the slope by at most $(1.5+d-a_1)_+$, by the incoming height velocity. It occurs at most once per reference period piece by the endpoint minimum principle. This accounts for $(n+1)w$ without using the continuous variation bound to pay for a jump.

## 4. From the interval error to displacement

Use the shifted clock of [JumpSpectrum, Section 4](JumpSpectrum.md) with $\rho=(R+S)/\sqrt b$ and angular separation $\tau/\sqrt b$. The two partial mismatch intervals may be trimmed as there. The extra angular separation is favorable on them. The remaining $n$ mismatches each give a full unit gain for duration $\rho$, and $T\le n+1$ after trimming. Thus the required charge, including time centering at the lower radix endpoint, is
$$
                  2R+S+E+\tau+.373(H+1/3).                       \tag{7}
$$
Here the angular separation $\tau$ has already paid for the linear term in the infimum defining $\Phi$.

When $\tau=0$ we may instead use the fixed clock, $n\le T+1$, and the charge
$$
                   q(R+S)+E+S+.373(H+1/3).                       \tag{8}
$$
Use the smallest available $q$ below. We can include $q=2$ in the search since that value of (8) is never smaller than (7).

* If $d_s<1/2$, then $q=1/(1-d_s)$ is available by the uniform slope bound, as in [BlockSpectrum, Section 4](BlockSpectrum.md).
* For the increasing height use [SpatialFeedback](SpatialFeedback.md) from $-A=.90$. Its conditions hold for a selected bound below $43$, since $43/(4096\cdot1.48)<.01$ and $43/4096<.012$.
* If $|u|$ is bounded below by $m_1=a_1-.5-d>0$ in the increasing argument case or by $m_1=-b_1-1.5-d>0$ in the decreasing argument case, use [CosetEnergy, (4)](CosetEnergy.md) with $v,e$ from Section 3. Indeed $|u|$ is bounded below by $m_1+\{t'\}$ or $m_1+1-\{t'\}$, respectively. In that formula take $H_{\rm inv}=\log(1+1/m_1)$ and the primitive oscillation $-\log(m_1 H_{\rm inv})-1+m_1H_{\rm inv}$. The positive parameter $\kappa$ in the check is chosen just above $\sqrt{H_{\rm inv}/v-1/v^2}$ when positive. This gives the factor $(1+E_{\rm inv})/(1-\delta_{\rm inv})$ of that note.
* On the last two directed ranges with no waits one can also use the reciprocal bound of CenteredAverage, Section 4. Namely take $l=1+\max(-a_1,b_1)+d$ and $j=2.125$ on the positive side, $1.125$ on the negative side. Put $\nu=2d/(m_1(m_1+1))$ and use $(1+2d/m_1+j\nu)/(1-l\nu)$ if the denominator is positive.

The checks use cost intervals of length $.01$, including all intervals of $[-3.07,3.07]$ except those strictly inside $(.082+d,.937)$. This is an open interval of zero velocity since $p_1<.082+d$ and $q_1\ge.077+1-.128>.937$, as proved in [FirstDrop](FirstDrop.md). Monotonicity at the two checked boundary cells therefore suffices throughout the omitted cells. This use of FirstDrop only requires the estimates for the full mean.

The least available charge for each branch of every cost interval is bounded as in (2). Since $.373(H+1/3)<1.91$ and $4096\le\sqrt b$, the total tolerance is bounded by (1), including $260/b$ as in JumpSpectrum. The actual height strip has ceiling at most $43/4096+250/B<.012$, as the time centering term is paid in the argument. The finite displacement estimate at an arbitrary time origin of [ShiftedSeams](ShiftedSeams.md) proves the result. $\square$
