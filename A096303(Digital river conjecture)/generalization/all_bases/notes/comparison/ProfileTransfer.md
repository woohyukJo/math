# Passing from an entire digit profile to the integer comparison

**Status.** Hand transfer at a fixed base. The tolerance is paid only for the phase average and for crossing a strip of small vertical gaps. It is independent of the number of clock periods observed.

Use the notation $S_J,C_J,f$ of [DigitProfile](DigitProfile.md), $2\le J\le6$ and $b\ge2^{28}$. Write
$$
  D=b-1,\qquad R=b^{J-1},\qquad
 \gamma=\sum_{\nu=0}^{J-1}b^{-\nu},\qquad
                       N(t)=\sum_{\nu=0}^{J-1}\lfloor t/b^\nu\rfloor .
$$
Use **height units $b^2$ and time units $b$**. Thus a period at the largest scale has length $R$ and height $R$ at the next spatial boundary. We have $S_J(t/R)=\gamma t-N(t)$. For the spatial staircase $M$, take $N$ for the periodic profile or $N(t)-\lfloor t/R\rfloor$ for the unwrapped one. Then $\gamma t-M(t)$ is respectively $S_J(t/R)$ or $C_J(t/R)$. Write $M_-$ for its staircase's left limit.

## 1. The count formula at all levels

To distinguish the integer rule write
$$
             \mathcal D_j(x)=s_b(x\bmod b^j)+\lfloor x/b^j\rfloor .
$$
On one largest period, with local input clock $i$, put $t=i/b$, $X(t)=x_i/b^2$ and use linear interpolation. On the lower side take
$$
 x_{i+1}\ge w_i+\mathcal D_{J+1}(w_i)+1-\delta-\mathcal D_J(i),
 \qquad w_i\ge x_i,\qquad
 x_i\equiv w_i\equiv i+\delta+d_i\pmod D
$$
with $d_i$ the phase representatives. The upper rule reverses both inequalities. Suppose $|w_i-x_i|\le9b$, $|x_{i+1}-x_i|\le11b$ and $-R\le X<R$ at the inputs. In the unwrapped case use only the lower rule with $w_i<b^{J+1}$. At consecutive largest periods allow a new cost and any phase meeting the same conditions.

Put $x_i=i+\delta+d_i+Dk_i$, $\alpha_i=d_i/D$, $\epsilon_i=\lfloor2\alpha_i\rfloor$. With
$$
 H(t)=\frac{\delta+(t-X(t))/R}{D},\qquad
 m_i=\lfloor x_i/b^2\rfloor+\sum_{l=3}^{J+1}\lfloor w_i/b^l\rfloor ,
$$
the lower rule gives
$$
 k_{i+1}-k_i\ge
   \epsilon_i-\lfloor\gamma(t-X(t))+H(t)-N(t)+\alpha_i\rfloor-m_i . \tag{1}
$$
Use the opposite inequality for the upper rule. Indeed $\mathcal D_j(x)=x-D\sum_{l=1}^j\lfloor x/b^l\rfloor$ even for negative $x$. Separate the terms beyond $\mathcal D_2(w_i)$, use monotonicity of $w+\mathcal D_2(w)$ on the progression, and apply (3) of [TransportCost](TransportCost.md). Its unwrapped argument is
$$
      t-X+(\delta+t-X)/D=\gamma(t-X)+H(t).
$$
All higher floors occur with integer coefficients. In particular $|H-\delta/b|\le4/D$ if $|\delta|\le2b$.

## 2. A one-period estimate and the conclusion

Take a reference $Y$ in these same units at cost $A$ with $|A|\le1.2$, and write $\xi=\gamma(t-Y)+A-N(t)$. For a lower comparison it suffices that $Y'\le f_-(\xi+M_-(Y))$ almost everywhere, and for an upper comparison that $Y'\ge f(\xi+M(Y))$. Take $|Y'|,|1-Y'|\le9$ and in the unwrapped case $0\le Y\le2R$. In repeated largest periods use a continuous periodic reference in the periodic case. We keep $A$ fixed throughout each such comparison.

Assume the following phase estimate within **one** interval $[n,n+1]$ of the present time units. With $z=\xi+\mathrm{constant}$ bounding $\gamma(t-X)+H-N(t)$ from above at the inputs, (1) gives the lower displacement estimate
$$
                \Delta X \ge \int(f(z+s)-m_i)\,dt-E                 \tag{2}
$$
on consecutive whole steps. Use the opposite bound on the argument, $f_-(z-s)$ and $+E$ on the upper side. As in [TransportCost, Section 4](TransportCost.md), reserve in $E$ the two partial end steps of a requested subinterval. The multiplier $D/b$ on the right may be retained until the floors are replaced in Section 3. Take $s\ge0$.

For a cycle of period $\ell$ one can always take
$$
                   s=9\gamma\ell/b,\qquad E=\ell/(4b)+80/b .        \tag{3}
$$
Use full groups of $\ell$ inputs with the supremum or infimum of $z$. The oscillation is at most $s$. A final incomplete group costs at most $\ell/4$ in the sum, by the complementary means of fractional parts in [TriangularClock](TriangularClock.md). The phase terms $\epsilon_i-\alpha_i$ telescope. The additional allowance covers the endpoint terms from $i+d_i$ and the telescope ($4/b$), replacing $D/b$ by one in the final bounded integral ($11/b$), and the two incomplete steps ($44/b$). Each final integrand in Section 3 has magnitude below 11.

Put
$$
 \theta=9E,\quad r_*=\theta+20/b,\quad W=17.01E,\qquad
      g=r_*+W,\qquad \eta\ge s+\gamma(g+\theta).
$$
Assume $g<0.001$. On any interval of use the following hold:
$$
 \begin{array}{lll}
    H\le A-\eta,\quad X_{\rm start}\ge Y_{\rm start}-r_*
        &\Longrightarrow& X>Y-g,\\
    H\ge A+\eta,\quad X_{\rm start}\le Y_{\rm start}+r_*
        &\Longrightarrow& X<Y+g .
 \end{array}                                                       \tag{4}
$$
Each implication also holds up to and including the output from the last allowed input. In the application of (3) we may take $\eta=19\ell/b+3200/b$.

## 3. Integer time boundaries of every order

Use the lower comparison first and the gap $Y-X$. On an interval where this gap is in $[r_*,g]$ take $z=\xi-\gamma\theta-s$. This bounds the actual argument from above by the choice of $\eta$. At a whole input step
$$
                            m_i\le M(Y(t)-\theta)
$$
throughout that step by $r_*-\theta=20/b$, covering the argument adjustment and motion of $Y$. For the unwrapped case the omitted top floor on the left is nonpositive. In the upper comparison use the gap $X-Y$ with $z=\xi+\gamma\theta+s$ and $m_i\ge M(Y(t)+\theta)$. Thus the increase of the adverse gap within one time unit is at most $E-\int S_\pm$ with
$$
 \begin{split}
 S_+&=f(\xi-\gamma\theta+M(Y-\theta))-f_-(\xi+M_-(Y)),\\
 S_-&=f(\xi+M(Y))-f_-(\xi+\gamma\theta+M(Y+\theta)).
 \end{split}                                                       \tag{5}
$$
Both are nonnegative. These statements use the integer translation of $f$ to move the entire staircase inside its argument.

Use the corresponding potentials
$$
            K_\pm(t)=\int_0^\theta f\big(\xi(t)\mp\gamma u+
                                         M(Y(t)\mp u)\big)\,du .
$$
Their oscillation is at most $16\theta$. Indeed each argument may be written as $A+S_J(t/R)$ minus the spatial function at $(Y\mp u)/R$, with an additional $\mp2\gamma u$. The spatial function ranges over $[0,J]$ in the periodic case and is between $-0.001$ and $J+1.001$ in the unwrapped case. Use $-z\le f(z)\le1-z$. These bounds also give the integrand bounds used in (2).

Exactly as in [IntegratedDrop, Section 1](IntegratedDrop.md), within a time unit
$$
                  K_\pm(t)-K_\pm(s_0)\ge-9\int_{s_0}^t S_\pm .
$$
For clarity, first take a decreasing step function. The length of the part of the $u$ interval where the argument is below its jump changes by at most $9|\Delta t|$. A shift of this size in $u$ offsets the change of $\xi$ because its linear coefficient is $\gamma$, and offsets the change inside the nondecreasing staircase $M$ as well. At any time where the length is strictly intermediate, the two extreme one-sided arguments straddle the step strictly by the nonzero linear coefficient, so the respective surplus equals one. At a boundary value of the length the derivative is zero almost everywhere on that set. Integrate the resulting inequality over the step measure of $f$. This proof allows jumps of the staircase of any positive integer size.

At an integer time boundary $Y$ is continuous and the clock sum decreases by a positive integer $d$ including $d=J$ at the largest reset. Thus the jump of each potential is exactly $d\theta$ by the integer translation of $f$. The endpoint limits are valid since the exceptional values inside the integral have zero length. On an excursion containing $n$ interior integer times the adverse increase is therefore at most
$$
           (n+1)E-n\theta/9+16\theta/9=17E<W .
$$
This prevents a crossing of $[r_*,g]$ and proves (4). It uses no estimate of the velocities at the intermediate digit levels. $\square$

The [arithmetic checks](verify_profile_transfer.py) test the signed formula, all clock and spatial floors, the one-sided staircase comparison and the common budgets at the two lower endpoints.
