# Meeting for periods at most one forty-eighth of the radix

**Status.** Hand proof candidate with [integer and rational checks](verify_aligned_entrance.py). The tests use parameter intervals and do not enumerate individual radices.

**Theorem.** Let $b\ge2^{25}$ be an integer. Put $T_e(x)=x+s_b(x)+e$ at any fixed integer $e\ge0$ and $x\ge0$ with $x+e>0$. If $x+e$ and $y+e$ belong to the same nonzero cycle of doubling modulo the odd part of $b-1$ and this cycle has length $\ell\le b/48$, then $T_e^i(x)=T_e^j(y)$ for some $i,j\ge0$.

Use [SignedEntrance](SignedEntrance.md) for $b\ge2^{26}$. Put $B=2^{25}$ and consider $B\le b<2B$, with $P=b/\ell\ge48$. Take $D=b-1$ and the phase fractions $\alpha_i$ on the negative stable lift of this label. Write
$$
 \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\},\qquad
 f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor).
$$
We use the integer costs (2), signed initial comparison of Section 2 and unbounded-order induction of Section 8 of SignedEntrance. In both profile regimes take $E=150/B$ by [RoundedDescent](../comparison/RoundedDescent.md) in (8)–(11) of [DigitProfile](../comparison/DigitProfile.md). We use $N\le3\cdot26^2$ by [CircularReturns](CircularReturns.md).

## 1. A lower bound from one Fourier coefficient

Use $p_1,q_1,d_1$ of the first rotation of $f_0$ and put $\omega=\lambda+q_1-1$. We claim
$$
 \omega\ge\max\left\{\frac1{52},\ \frac7{16}-\delta,\
      \min(d_1,.07),\ \min(d_1-.018,.104),\
      \min\left(.07,\frac7{66}(1-P/\sqrt b)\right)\right\},        \tag{1}
$$
where $\delta$ bounds $|f_0(x)-(1/2-x)|$. The first, second and fourth bounds are from [SignedEntrance, Section 3](SignedEntrance.md) with at most 26 binary digits.

Take a minimizing $z$ and let $H=\int_0^{1/2} f_0$, $J_0=H/(1+2H)$. By [TransportComparison, Section 1](TransportComparison.md), $1-q_1\le J_0$ and $\omega-d_1\ge\lambda-2J_0$. For $z\le1/2$ we have $\lambda\ge2J_0$. For $z>1/2$ put $\epsilon=1-z$, $k=\lceil\log_2(1+1/\epsilon)\rceil$. At $k\ge7$ the same inequality follows from $\lambda+\epsilon\ge\max(2H,1/k)$ and $2^{k-1}-1>k(k+1)$. Thus in both cases $\omega\ge\max(d_1,\lambda/2)$. For $k\le4$ use $\lambda\ge1/6$, and for $k=5,6$ use $\lambda>1/k-1/(2^{k-1}-1)$. Since $1-q_1<1/16$ this gives $\omega>.07$.

For $t\ge0$ one has $1-\cos t\le3t/4$. It suffices to check through $8/3$ where the only possible interior minimum of $3t/4-1+\cos t$ is at $\pi-\arcsin(3/4)$. Use $\sin(.85)>3/4$ and $3(\pi-.85)/4>1+\sqrt7/4$. Apply this to $t=2\pi\{z-\alpha_i\}$. The complete sum bound of [MovingArgument, (3)](../comparison/MovingArgument.md) at frequency one gives
$$
       1-P/\sqrt b
         \le 1-\operatorname{Re}\operatorname{avg}_i
                    \exp(2\pi\mathrm i(z-\alpha_i))
         \le (3\pi/2)\lambda < (33/7)\lambda .
$$
This proves (1).

We also use these lower bounds.
$$
\begin{array}{r|rrrrr}
 P\text{ at most}&4100&4700&6000&9000&12000\\
 s&13&13&14&15&16\\
 10^3 v&64&62&59&53&49\\
 10^4\omega\text{ at least}&339&328&310&278&255
\end{array}
$$
Use the three-state word count of [LayeredComparison, Section 2](LayeredComparison.md) on 26-bit words with weight $1/s$. The cycle supplies at least $B/P$ different words. The checks give the lower bounds $v$ for the frequency of the last two zeros before a one, counting both when present. For $z\le1/8$ this gives $\lambda\ge v$ and hence $\omega\ge v-v/(2+2v)$ by [RelativeWidth, Section 1](../comparison/RelativeWidth.md). For $1/8<z\le1/2$ use $\lambda\ge z$ and $1-q_1<1/16$. For $z>1/2$ apply the preceding estimates for $k\le6$ and [BinaryWidth](../comparison/BinaryWidth.md) for $k=7,8$, giving at least $1/24$. For $k\ge9$ the count of zeros with weight $1/8$ gives $\lambda+\epsilon>.09$, so $\omega>.09/2-1/255$.

## 2. Direct profiles at $P\ge512$

Start with the original field. For a starting height plus cost reduction equal to $u>0$, the first-level gain per period is at least $u/(2+u)$ unless the next integer has been reached. Indeed for $s<p_1$ we have $f_0(s)\ge0$ and $f_0(s+1)=f_0(s)-1$. Thus the two reciprocal integrands differ by at least $1/2$ when finite, on the entire interval $[p_1-u,p_1]$. An infinite first integral gives the full gain. Otherwise integrate as in [VelocityBounds, Section 1](../comparison/VelocityBounds.md) to get a time integral at least $1+u/2$ and apply the map $x\mapsto 1-1/x$. One may take a limit from smaller $u$ at a jump.

At the successive transitions to indices $2,\ldots,6$ use
$$
                 10^6(r_2,r_3,r_4,r_5,r_6)=(3,15,95,455,1730).
$$
In part A of DigitProfile, Section 3 use $r_{j+1}$ to construct the return at index $j+1$. Its inequality (10) gives $Q_{j+1}\ge Q_j-r_{j+1}-151/B$. For the last launch at index $J$ subtract $r_J$ again. With 32 subdivisions and grid depth 20 the one-hit tests in units of $1/B$ require numerators at most $70,498,3169,15214,57923$, each below the corresponding $B(r_j-2/D)$. The hit times are below $1/100$ in the next time units. The margins below ensure $\sum_{i=2}^Jr_i+r_J+151J/B<\omega$ and $a_J-w_J>-.11$. Now [OneCrossing, Section 1](OneCrossing.md) gives the final positive reserve.

On an interval starting at $P_0$ take
$$
       \eta=(J/2+.90)/P_0+600/B,\qquad
       g_0=1/(4P_0)+3/P_0^2+433/B .
$$
As in SignedEntrance the bound $(J+1.2)b/D$ on the argument speed fits this angular allowance together with the gap $g_0$ and time shift $108/b$. We have $g_0<.001$ and $w_J+4/b<.01$ throughout. The comparison at order $J+1$ therefore has the required signed passage and upper return.

For $512\le P<1900$ use $d_1\le13/72$, the second term of (1), and [CenteredAverage, (3)](../comparison/CenteredAverage.md) at the upper endpoint using the displayed smoothing size $h$. The columns include the lower endpoint and exclude the upper one.
$$
 \begin{array}{r|rrrrrrrrr}
 P_0&512&560&640&768&960&1250&1500&1700&1850\\
 P_{\rm upper}&560&640&768&960&1250&1500&1700&1850&1900\\
 h&5&5&4&4&3&3&2&2&2\\
 J&5&5&6&6&6&6&6&6&6
 \end{array}
$$
For $P\ge1900$ use the following choices.

* At $d_1>.118$ use $J=6$ and $\omega\ge.100$ on this whole range.
* Otherwise use $J=5$. Through $P<2250$ take the seed $.118$, split at $2100$ and use $h=2$ in the same mean estimate.
* From $2250$ use the seed $.118$ and margin $.07$ when $d_1>.08$. For $d_1\le.08$ use seed $.08$ up to $3350$, splitting at $2450,2750,3000$ and taking the last term of (1) at each right endpoint.
* From $3350$ use the seed $.08$ with margin $.045$ when $.045<d_1\le.08$. For the remaining widths use seed $.045$ and the last term of (1) up to $3900$, splitting at $3650,3800$. From $3900$ use the five word bounds successively and from $12000$ use $1/52$.

With $m_0$ the prescribed lower bound on $\omega$, use [DriftPenalty](../comparison/DriftPenalty.md) as in SignedEntrance to set
$$
  G_*=m_0-\sum_{i=2}^Jr_i-r_J-151J/B-\eta-.80/P_0-128/B,\qquad
             W_*=w_J+r_J+2\eta+2058/B .                            \tag{2}
$$
In particular $\lambda>.03$ by BinaryWidth and the fast potential size is below the bound in DriftPenalty.

## 3. Matching clocks at $48\le P<512$

Use $G=Rf_0$. In [ClockMatching](../comparison/ClockMatching.md) take
$$
 \eta_2=1/(2P_0)+20/B,\qquad C_0=1.022,\qquad
       e_c=1.32/P_0+1000/B,\qquad e_g=2.82/P_0+1000/B .
$$
The displacement estimates hold at tolerance $\eta_2$ with a common velocity $F$ lying between $G(x+e)$ and $G(x-e)$ for $e=e_g$ everywhere and $e=e_c$ on $|x|\le1.26$. Indeed the matching inequality of Section 1 there needs $C_0\ge1+1/P_0+500/B$. In its location argument use $H=3$ at $|x|\le1.27+e_c$ and $H=6$ at $|x|\le4.26+e_g$, using the following table of mean errors from CenteredAverage. In each case $H$ exceeds $|x+1/2|+1+\delta$ and
$$
           H/(2P_0)+1/(4P_0)+3/P_0^2+600/B<\eta_2+e .
$$
The height loss $1/(4P_0)+3/P_0^2+133/B$ fits within $1/P_0$. These are the numerical conditions for the centered-period estimate and median selection at this smaller radix. All starting rotations and all observation lengths are allowed.

We list $h$ for the means, the drop denominator $k_0$, a seed $s$ for the first width of the four remaining digits, a bound $M_0+x$ for their initial negative speed, and an upper bound for the last rounded width.
$$
\begin{array}{rr|rrr|rrr}
 P_0&P_{\rm upper}&h&10^3\delta&k_0&10^3s&10^3 M_0&10^6w_4\\\hline
 48&50&25&36&5&62&691&670\\
 50&56&23&39&6&62&694&690\\
 56&80&18&49&6&63&704&700\\
 80&128&13&65&6&63&714&720\\
 128&256&8&101&7&63&766&830\\
 256&384&6&130&8&62&808&890\\
 384&512&5&155&9&63&833&950
\end{array}
$$
Here are details of the sign estimates at the larger discrepancies. Write bars for the endpoints of $F,RF$. By monotonicity of the rotation intervals, $p_2\le p_1\le1/6$ and $q_2\ge q_1>15/16$. Combine the estimates in [LayeredProfile, (1)](../comparison/LayeredProfile.md) and [ReturnSeparation, Section 3](../comparison/ReturnSeparation.md) with these bounds. We have
$$
 \begin{split}
       \bar p_2 &\le\min(1/6,.031408+\delta)+e_c,\\
       \bar q_2-1 &\ge\max(-1/16,.0163-\delta)-e_c,\\
       \bar d_2 &\le(d_1+2e_c)(1+2\delta+2e_g)/4 .
 \end{split}                                                       \tag{3}
$$
The reciprocal integrals fit in the central interval by $p_2\le1/6$ and $p_2>.0314-\delta$. The geometric argument uses affine constants $1/2\pm(\delta+e_g)$ for the located field. Use the smaller of $13/72$ and $x-\log(1+x)$ at $x=.582+2\delta$ for $d_1$ in (3). The choice of $M_0$ exceeds $1/2+\bar p_2+\delta+e_g$.

For the drop (9) of SignedEntrance take $L=1+(1-2\delta)/(.582+2\delta)$. The expansion on radii below $0.1$ remains valid since $p_1+.1<.5-\delta$ and $q_1+.1<1.5-\delta$. The sum of $1/(L^{k_0}-1)$ and $1/(L^{k_0-1}-1)$ plus $2e_c$ is smaller than $x-\log(1+x)$ at $x=.581-2\delta$, a lower bound on $d_1$. Both radii are below $.1$ and the same-sign bound $1/2-\delta-2e_g$ exceeds $1/k_0$. Thus Section 6 of SignedEntrance applies, including the gain $\min(u,1/2)/(k_0+2)$.

Use 22 levels and eight subdivisions for the two-hit tests. In Section 7 of SignedEntrance take speed bound $5.2$, group tolerance $.001$ and
$$
 \begin{array}{r|rrrrr}
 k_0&5&6&7&8&9\\\hline
 10^6r&395&440&485&525&565\\
 10^6(\eta-\eta_2)&2150&2340&2520&2710&2890
 \end{array}
$$
The arguments before clock displacement are within $[-4.18,4.18]$ by (3), $a_4-w_4-r>-.11$ and $\bar p_2<.172$. Both speeds before the factor $b/D$ are below $5.15$ since $4.18+.5+\delta+e_g<5.15$. The argument adjustment on the mismatched interval still lies in $[-4.25,4.25]$ by the same lowest-fraction observation there. For the first two rows in $P$ split the radix at $\lfloor4B/3\rfloor$. On the upper part take group tolerance $.00088$ and decrease $\eta-\eta_2$ by $.00028$. With $h_0$ the group tolerance, set
$$
 R_*=(1.023\cdot5.2/h_0+800)/b,\qquad \rho=k_0 R_*,
                       \qquad g_0=R_*+1221/b .
$$
These satisfy $\rho<.003$, $g_0<.001$ and $h_0+b(\rho+g_0)/D+1/b<\eta-\eta_2$. The order-six argument therefore gives the upper return and signed passage with these tolerances.

Now $g_*/b>\lambda-.0023$ by [RewardShift, Section 4](../comparison/RewardShift.md). Use (3) with $\lambda\ge1/2-\delta$ to take
$$
 G_*=\max(.5163-2\delta,.4375-\delta)-e_c-.0023-\eta-4r-700/B,
                 \qquad W_*=w_4+r+2\eta+2058/B .                   \tag{4}
$$

## 4. Conclusion

In (2) and (4) the quantities $G_*,W_*$ bound $(g_*-C)/b$ from below and $(C-c+N+3)/b$ from above for the coefficients in SignedEntrance. In (4) the term $700/B$ covers four losses of $151/B$ and integer rounding. The common exit, finite-peak lower bound and size checks use exactly the argument there with orders six and seven. In particular $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i(g_i-c)<.68b$. For the last bound use $g_i\le\lceil b/2\rceil+8$ and the checked upper bound $d_++10<.18b$.

In [HarmonicEntrance](HarmonicEntrance.md) use $\exp(-u/b)$. The checks choose $u$ in tenths so that $\log(1+b_+/u)<uG_*$ for the radix upper bound $b_+$. They verify
$$
             qu\le B,\qquad u\ge\log q+4,\qquad uW_*<\sigma(q,j).
$$
For (2) choose the first pair fitting $qu\le B$ from
$$
 (1000000,6275),\quad(500000,3392),\quad(100000,833),\quad
                   (30000,301),\quad(10000,123).
$$
For (4) use $(500000,3392)$ throughout. The 27 direct tests have largest charge at most $.911316$ and each passes its own harmonic bound. The nine matched tests have largest charge at most $.927801$ against a lower bound $.9328$. This proves the theorem. $\square$
