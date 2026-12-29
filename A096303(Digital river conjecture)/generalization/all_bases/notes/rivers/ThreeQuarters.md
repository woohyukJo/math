# The digital river criterion from base $3\cdot2^{22}$

**Status.** Hand proof candidate for all doubling periods, all nonnegative drifts and all permitted starts. The [entrance tests](verify_three_quarters.py) use the finite [frequency estimates](../comparison/PrimitiveSpectrum.md) for a moving argument and the [orbit-dependent weight criterion](OrbitWeights.md). This argument has not been formalized in Lean.

**Theorem.** For every integer $b\ge3\cdot2^{22}=12\,582\,912$, let $m$ be the odd part of $b-1$. Put $T_e(x)=x+s_b(x)+e$ with $s_b$ the digit sum and $e$ a fixed nonnegative integer. For all integers $x,y\ge0$ such that $x+e,y+e>0$,
$$
 \boxed{\quad
 T_e^i(x)=T_e^j(y)\ \text{for some } i,j\ge0
       \quad\Longleftrightarrow\quad
 x+e\equiv 2^k(y+e)\pmod m\ \text{for some } k\ge0 .\quad}
$$

Since $T_e(x)+e\equiv2(x+e)\pmod m$ and two is invertible, the condition is necessary. For sufficiency first use [UniformEntrance](UniformEntrance.md) at $b\ge2^{24}$ and [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label. Let
$$
        B=3\cdot2^{22}\le b<2^{24},\qquad D=b-1,\qquad E=3547 .
$$
Use the negative stable lift of the given nonzero cycle, its period $\ell$ and $P=b/\ell$. For $P\ge48$ apply [CoupledRange](CoupledRange.md). The [reduced denominator theorem](ReducedDenominators.md) also covers every label of denominator less than $D$ here. We prove the two remaining comparisons for $1\le P<40$ and $40\le P<48$, allowing the full denominator.

## 1. Common parameters

Use the order-five construction of CoupledRange, Sections 1 and 4, with target $b^5$, period $b^4$, return cost $a$, rounded width $w$, reduction $r$, and tolerance $\eta$. In particular
$$
      d_-=\lfloor b(a-w-r-\eta)-32\rfloor,\quad
      d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
Both cases give the common early exit at $C$ and the finite-peak bounds $2-d_+\le c_i\le C$. Put $c=\min c_i$, $g_*=\min g_i$ for the first speed-$b$ coefficients, $U=C-c+N+3$ with $N\le1392$ by [CircularReturns](CircularReturns.md). The extra $20/b$ on the signed line fits the recovery time by $16b^3+1<20b^3$, and $505b<b^4/4$.

We give bounds $G,W$ and $\nu,t_*$ such that for some $0\le t\le t_*$,
$$
            (g_*-C)/b\ge G+\nu t,\qquad U/b\le W+t .                \tag{1}
$$
On a radix interval $[b_-,b_+)$ use $\sigma=.973$, $u=\sigma/(W+t)$, $\lambda_0=u/b$. To apply [OrbitWeights, (1)](OrbitWeights.md), check
$$
 \begin{gathered}
      300000\sigma\le b_-W,\qquad 20(W+t_*)\le\sigma,\\
      \log(1+b_+W/\sigma)<\sigma G/W,\quad
                1+\log(1+b_+(W+t_*)/\sigma)<\nu\sigma .             \tag{2}
 \end{gathered}
$$
The derivative of $z\log(1+b_+z/\sigma)$ is then below $\nu\sigma$ on the whole interval of widths, as in CoupledRange.

Write $\delta$ for the bound on the discrepancy of the full mean from $1/2-z$ in [PrimitiveSpectrum](../comparison/PrimitiveSpectrum.md). For the final two rows use its same mean formula at the upper endpoints 44 and 48. We have $g_*/b>1/2-\delta-\beta$ by [RewardShift, Section 4](../comparison/RewardShift.md), since $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}\ge1/2-\delta$ for the phase fractions $\alpha_i$. For the twelve rows there in increasing order of $P$ and then for $[40,44),[44,48)$ the values of $\beta$ in millionths are
$$
  27762,\ 27762,\ 27762,\ 17930,\ 12997,\ 10345,\ 7683,\
              5677,\ 4885,\ 4468,\ 4206,\ 3882,\ 3692,\ 3616 .
$$
Use $K=104$, $H=\lceil2\sqrt b\rceil$, $L=\lfloor b/13\rfloor$ in RewardShift. The checks bound $\sqrt b$ below by $E$ in the normalized estimates and take the better full-period estimate from $P=4$ if it improves the bound.

## 2. The moving-argument comparison for $P<40$

Take the centered field and the displacement estimate of PrimitiveSpectrum. The sign, area and profile arguments of [ReducedDenominators, Section 2](ReducedDenominators.md) apply as follows.

The full-mean bound satisfies $\delta<.023$. The primitive and square-mean bounds use $P/\sqrt b\le40/E<48/4096$, so the same three higher fractional parts can be used, with $q_2-1>q=\max(.0018,.0163-\delta)$ and $p_2<.055$. Take $r=.000124$. For depth 19 the two-hit numerators are 183 and 1547 in units $1/B$. This works at $r-2/D$ before $1/10$ in the next units. The width and endpoint estimates are
$$
              w_3\le46/B+t,\qquad Q_3\ge q_2-2r-46/B+35t,
                         \qquad 0\le t\le.0225/36 .
$$
Indeed the same 24-cell integral with error $45/B$ gives the rate $1/8$ through the preceding width. The order-five launch is available since $.0018>3r+46/B$.

For the displacement allowance $1.013$ use [ReflectedWindows](../comparison/ReflectedWindows.md) with
$$
  h=2.72/\sqrt b,\quad R_*=(1.014\cdot3.62/(2h)+460)/b,\quad
                  \rho=3R_*,\quad g_0=R_*+711/b .
$$
Here $bh/3.62>2500$, $1.013\cdot5000/4997<1.014$ and $14\cdot15+15\cdot1.013<230$ on each piece. Thus the same transfer with $\rho<.003$, $g_0<.001$ holds at tolerance
$$
             \eta=\eta_2+5.43/\sqrt b+2600/b
$$
with $\eta_2$ from PrimitiveSpectrum, (1). In particular the angular adjustment stays within the cost domain $[-3.07,3.07]$ by $a<.055$ and positivity of $a-w-r$. The three comparisons at the upper return, the reverse return and the signed launch of ReducedDenominators are valid unchanged.

Take
$$
 \begin{split}
      G&=.5-\delta+q-3r-\eta-\beta-100/B,\\
      W&=r+2\eta+1500/B,\qquad \nu=35,\quad t_*=.0225/36 .
 \end{split}
$$
For (2) use the upper bound on $\eta$ at $b_-$ and the six successive radix intervals with endpoints $B/192$ times
$$
                     192,\ 193,\ 194,\ 200,\ 216,\ 240,\ 256 .
$$

## 3. Aligning the clocks for $40\le P<48$

Use the two rows $[40,44)$ and $[44,48)$ on the full radix interval. At a left endpoint $P_0$ take the simultaneous velocity of [ClockMatching](../comparison/ClockMatching.md) with
$$
  C_0=1.026,\qquad \eta_2=.5/P_0+20/B,\qquad
        e_c=1.34/P_0+1000/B,\quad e_g=2.84/P_0+1000/B .
$$
In fact $C_0>1+1/P_0+500/B$. For location at speeds 3 and 6 check the two inequalities in CoupledRange, Section 3, with these new errors. Use drop denominator $k=5$ in that argument. Its two radii satisfy $R_k<.1$, $R_k+R_{2k}+2e_c<d_{\min}$, and the same-sign bound exceeds $1/k$. The seed and velocity intercept are still bounded by $.066,.85$. Use $r=.000160$ with the two-hit numerators 239 and 2003 at depth 19. The four-cell proof of (8) there with rounding allowance $26/B$ therefore gives
$$
 w_3\le52/B+t,\qquad
             Q_3\ge\bar q_2-2r-52/B+(52/3)t,\qquad 0\le t\le.066\cdot3/55 .
$$

Use ReflectedWindows with $h=.001$, $V=4$, and
$$
 \begin{split}
 R_*&=(1.027\cdot2/h+520)/B,\qquad \rho=5R_*,\quad
                    g_0=R_*+801/B ,\\
 \eta&=\eta_2+h+B(\rho+g_0)/(B-1)+2/B .
 \end{split}
$$
The factor $1.027$ covers $1.026\cdot6000/5997$ since $Bh/4>3000$. The fixed allowance of $260/b$ on a piece covers $14\cdot16/b+15\cdot1.026/b$. Both $\rho<.003$ and $g_0<.001$ hold. The remaining bounds of CoupledRange, Section 3.3, give the same integer transfer with
$$
  G=.5163-2\delta-e_c-\beta-\eta-3r-120/B,\quad
       W=r+2\eta+1500/B,\qquad \nu=52/3,\quad t_*=.066\cdot3/55 .
$$

## 4. Conclusion

In each case the bound $w+20/b<.01$ leaves the launch valid at the shortened endpoint. The entry from clock zero or one, the prefix reductions and the unbounded-order inductions of CoupledRange give the stated exit and peak estimates. We have $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i(g_i-c)<.68b$ since $d_++10<.18b$ and $g_i\le\lceil b/2\rceil+8$. All 72 frequency-based and two aligned tests meet (2). The least difference $\sigma G/W-\log(1+b_+W/\sigma)$ exceeds $.0032$. Thus OrbitWeights proves the theorem. $\square$

**Reproduction.** Run the [orbit-weight checks](verify_orbit_weights.py) and [entrance checks](verify_three_quarters.py) with assertions enabled, and the full grid command in [PrimitiveSpectrum](../comparison/PrimitiveSpectrum.md).
