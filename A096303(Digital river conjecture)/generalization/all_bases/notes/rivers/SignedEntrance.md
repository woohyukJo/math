# The meeting criterion from base $2^{26}$

**Status.** Hand proof candidate with rational and integer interval bounds. The proof covers arbitrary phase periods. The calculations do not enumerate the radices in the new interval. No Lean verification of this argument is claimed.

**Theorem.** For an integer $b\ge2^{26}$ write $D=b-1=2^\alpha m$ with $m$ odd. Let $e\ge0$ be an integer, $s_b$ the base-$b$ digit sum and $T_e(x)=x+s_b(x)+e$. For nonnegative integers $x,y$ with $x+e,y+e>0$,
$$
 \boxed{\quad\exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
          x+e\equiv2^l(y+e)\pmod m\ \text{for some }l\ge0 .\quad}    \tag{1}
$$

Use [CommonDepth](CommonDepth.md) at $b\ge2^{27}$. We work throughout with
$$
                     B_0=2^{26}\le b<2B_0 .
$$
The main simplification is to use the signed comparison even at the very first ordinary start. The common exit criterion allows a bounded initial interval of failures, however large that interval is at the fixed radix. This removes a separate initial ascent estimate at the bottom digit. Two other ingredients are the harmonic time bound of [HarmonicEntrance](HarmonicEntrance.md) and the clipped multiplier of [ClippedFrequencies](../comparison/ClippedFrequencies.md).

## 1. Quantities used in the comparison

Fix any nonzero label. Use the negative stable lift, the phase fractions $\alpha_i$, their period $\ell$, $P=b/\ell$ and the notation of [ClockComparison, Section 1](ClockComparison.md), in particular
$$
    f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),
       \qquad \lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}.
$$
All widths and rotation endpoints below use [RotationIteration](../comparison/RotationIteration.md). On the minimal rotation orbits write $c_i$ for the exact finite-peak thresholds, $g_i$ for the first speed-$b$ coefficients and $c,g_*$ for their respective minima. Let $N$ be the length from [CircularReturns](CircularReturns.md), so $N\le3\cdot27^2$.

As in [ShortProfiles](ShortProfiles.md), in the integer comparison $x'=x+s_b(x)+1-d-s_b(i)$ we use two costs
$$
     d_-=\lfloor b(a-w-r-\eta)-16\rfloor,\quad
     d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .                   \tag{2}
$$
Here $a$ is the cost of a returning profile, $w$ its maximum rounded up on the grid of step $1/b$, $r$ the cost reduction for a positive launch, and $\eta$ the tolerance in transferring the profile to integers. We will get the common early exit at $C$ and $c_i\ge2-d_+$. Throughout $C\le\lceil b/3\rceil$, $d_+/b<0.175$ and $g_i\le\lceil b/2\rceil+8$. Thus $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i(g_i-c)<0.68b$.

The [scalar checks](verify_signed_entrance.py) use an upper endpoint $b_+$ on the radix range under consideration. Write $U=C-c+N+3$. For lower and upper bounds $G_*,W_*$ on $(g_*-C)/b,U/b$, respectively, they verify
$$
       \log(1+b_+/u)<uG_*,\qquad uW_*<\sigma(q,j),\qquad
                qu\le B_0,\qquad u\ge\log q+4 .                    \tag{3}
$$
The weight in HarmonicEntrance is $\exp(-u/b)$ and its digit sum is bounded by $1+b/u$. We reserve $E_*=(30+3\cdot27^2)/B_0$ in $W_*$ for integer costs and the run length. Here and below $q,j$ in (3) are the harmonic parameters, distinct from the phase period and the number of digits in a profile.

We need the fast lower bound $g_*/b>\lambda-\gamma$. For $P<24$ use $\gamma=0.037$. Indeed $\lambda>0.45$ by ClippedFrequencies, (2). In [DriftPenalty](../comparison/DriftPenalty.md) take the triangle of length $\lfloor b/55\rfloor$ and $\mu=\lambda-0.030$. The time charge is at most
$$
      0.001+2.5\cdot56/\sqrt b+(1.002/55)0.58+(1.002/55)^2<0.030 ,
$$
and the spatial loss is below $0.007$. For $24\le P<320$ use $\gamma=0.60/P_0+64/B_0$ on a row beginning at $P_0$. The full-period proof there with $\mu=\lambda-0.34/P$ works from $P=24$, using $\lambda>0.40$ and $\mu>0.40$ where the lower endpoint is below 32. In general on these rows $\mu>0.40$ by the displayed mean bounds here and in ClippedFrequencies. The time term is at most $(0.501\cdot0.60+0.501^2/24)/P$. For $P\ge320$ use the same proof with $\gamma=0.80/P_0+64/B_0$. The bound $\lambda>0.03$ follows from [BinaryWidth](../comparison/BinaryWidth.md). All the potential sizes are covered by $M+1<2^{34}$ in DriftPenalty.

## 2. Starting with the signed comparison

Write $B=b^k$, $M=B/b$ where $k=6$ or $7$ is the order in the integer comparison. Use the envelopes of [EffectiveTail, Section 1](EffectiveTail.md), signed below zero for the lower rule. Keep the entry and waiting conventions of [LayeredComparison, Section 5](LayeredComparison.md). In particular a signed launch can start nonnegative after an omission of up to $w+4/b$ of the initial period of $M$ clocks. It reaches $B$ **strictly before** clock $B$ while remaining above $-B$ in the local chart. The sections below prove this claim in the two profile regimes.

For the ordinary initial passage take $I=M+1$ in [WeightedBridge, Section 1](WeightedBridge.md). From clock zero or one, stop on reaching $B$. If the path has a first negative output by $M$ the bounded failure clause is satisfied. Otherwise compare to the signed launch through $M$, beginning at the same clock. The actual path on the nonnegative inputs dominates that lower envelope. Its end height at $M$ leaves the reserve needed for the following periods. On them the transferred lower references start at height at least $1/b$ in units of $B$ and remain strictly positive after the error and the short initial omission. Thus the ordinary path reaches $B$ with the required strict lead. This argument needs **no** lower estimate at small positive times of a launch starting exactly at zero.

All initial heights at least $B$ through clock $I<B$ already give distinct blocks with the position ahead, or attain the proposed target. In either case, and after any earlier acquisition of the strict lead, continue as in EffectiveTail, Section 3. In that argument the reverse comparison and the subsequent signed launches handle every fall at an intervening high carry. They give positivity and attainment by the deadline of the large target. Hence both clauses of the common early exit condition hold. The size $I$ is fixed as the target order tends to infinity.

## 3. A bound of $1/16$ for the first descending loss

Here use $f_0$ itself and write $\theta=p_1$, $g=1-q_1$, $d_1=\theta+g$, $H=\int_0^{1/2} f_0$. Then
$$
                         \boxed{g<1/16.}                            \tag{4}
$$
We include the argument since it supplies useful slack even for short phase periods. In [EightRotations, Section 1](../comparison/EightRotations.md) take $x$ and $y$ to be the mean values of $f_0$ on $[0,\theta]$ and $[\theta,1/2]$. A term with coefficient $\theta=0$ can be dropped. The two integral identities there and Jensen's inequality give
$$
 \begin{split}
       g &\le H/(1+2H)-\theta/(2-x),\\
       g+\theta&\ge(1/2-\theta)y/(1-y),\qquad
                         H=\theta x+(1/2-\theta)y .
 \end{split}
$$
For $g\ge1/16$ this gives $y\le(g+\theta)/(1/2+g)$. At $v=39/50$, use
$$
     \frac H{1+2H}\le v^2 H+(1-v)^2/2,\qquad
                v^2 x-\frac1{2-x}\le2v^2-2v .
$$
The second inequality maximizes the left side over $x<2$. Consequently
$$
 g\le \frac{(1-v)^2}2+
       v^2(1/2-\theta)\frac{g+\theta}{1/2+g}+(2v^2-2v)\theta .
$$
The derivative of the right side in $g$ is below one. At $g=1/16$ its maximum over $\theta$ is $0.06190625$, strictly below $1/16$. This proves (4).

Write $\omega=\lambda+q_1-1$. With $\delta$ a bound on the deviation of $f_0$ from $1/2-z$, we obtain
$$
 \omega\ge\max\{1/54,\ 7/16-\delta,\ \min(d_1,0.06),\
                                     \min(d_1-0.018,0.104)\}.       \tag{5}
$$
The first and third bounds are BinaryWidth and OneCrossing, Section 2, whose arguments use at most 27 bits here. The second follows from (4). For the last use [RelativeWidth, (2)](../comparison/RelativeWidth.md). When $\lambda\ge1/6$ use (4) again. Otherwise $\lambda\ge3H/2$ and $g+d_1\le2H/(1+2H)$. The inequality $t/(1+t)-3t/4<0.018$ at $t=2H$ suffices.

On the three ranges $P\le4000,5500,12000$ the lower bounds $0.037,0.035,0.028$ on $\omega$ hold as well. Use the three-state count of [LayeredComparison, Section 2](LayeredComparison.md) on $27$-bit words, with weights $1/12,1/13,1/15$. There are at least $B_0/P$ distinct words. The frequencies of the last two zeros before ones are above $0.071,0.066,0.055$ respectively. For a low minimizing representative use the same $v-v/(2+2v)$ at these frequencies as in OneCrossing. For a high one use the gap argument there up to length eight, and the frequency of zeros above $0.09$ for longer gaps, using weight $1/8$. The scalar checks include these weighted counts.

## 4. Direct profiles at $P\ge448$

Use the notation of [DigitProfile](../comparison/DigitProfile.md) with the original field $f_0$, including the costs $a_J$ and rounded widths $w_J$. Set $k=J+1$, $a=a_J$, $w=w_J$ in (2). Take
$$
 r_5=0.00032,\qquad r_6=0.00130,\qquad r=r_J,\qquad
                     \eta=(J/2+0.90)/P_0+600/B_0 .
$$
On $448\le P<2800$ take $d_1\le13/72$ and apply $7/16-\delta$ from (5), using [CenteredAverage, (3)](../comparison/CenteredAverage.md) for the mean at the right endpoint of each interval. The columns give the left endpoints.
$$
\begin{array}{c|rrrrrrrrr}
 P_0&448&480&550&640&768&1000&1400&2000&2500\\
 P_{\rm upper}&480&550&640&768&1000&1400&2000&2500&2800\\
 h&7&6&6&5&4&3&3&2&2\\
 J&5&5&6&6&6&6&6&6&6
\end{array}
$$
At $P\ge2800$ use the following lower bounds $m_0$ on $\omega$. The first two mean estimates in this table use $h=2$ at $P=3550,3200$.
$$
\begin{array}{l|r|l|l}
 \text{first width}&J&P_0&m_0\\\hline
 d_1\le.045&5&2800,3550,4000,5500,12000&.047,.037,.035,.028,1/54\\
 .045<d_1\le.08&5&2800,3200&.070,.045\\
 .08<d_1\le.118&5&2800&.062\\
 .118<d_1&6&2800&.100
\end{array}
$$

The direct profile proof of OneCrossing, Sections 1 and 3, now needs only its single hit at time less than $1/100$, the bound (3) there on the last part of a return and the ordinary comparison error on a whole excursion. The first-scale count in DigitProfile uses grid depth 23 with eight subdivisions so $B_0$ is divisible by all denominators. The one-hit tests hold at $r-2/D$. With $E=2620/B_0$ the checks give
$$
        J(r+E+1/B_0)<m_0,\qquad
                a-w>-0.11,\qquad w+4/b<0.01 .
$$
These justify construction of the return and the upper line at all levels by (10) of DigitProfile. The lower bound on the last part of a return uses only the occurrence of $01$ at least once per 54 positions on average. In particular after reaching one lower strip the shifted launch finishes above $1/b+0.02/b^{J-1}$ in the top units, even on the shortened part through $1-w-4/b$.

For the direct integer transfer use [SlidingAverage, Section 2](../comparison/SlidingAverage.md) as in OneCrossing. With $\beta=b/D$, the argument speed bound $(J+1.2)\beta$ and
$$
 g_0=1/(4P_0)+3/P_0^2+433/B_0,\qquad
   (J+1.2)\beta/(2P_0)+10/b+\beta(g_0+108/b)<\eta
$$
give the adverse height bound $g_0/b^{J-1}$ in top units. We have $g_0<0.001$. The same profile as in [ShortProfiles, (7)](ShortProfiles.md) works for the signed start, using the line of length $w+4/b$ followed by the positive launch. Its argument on the line is $a-r-1$, which permits speed one. On each later period of index $i$ translate the launch by $i/b$ and the cost by the same amount, absorbing the clock prefix. The reserve $0.02-g_0$ in the lowest units suffices at each endpoint and gives strict passage on the last period by continuity, using the same bound already before its end. Section 2 here replaces all the ordinary initial protection tests. The signed gap bound also keeps the height above $-1$ in the signed chart.

These comparisons, the upper and reverse bounds and the unbounded-order inductions are those of ShortProfiles, Sections 2–4. On these rows (3) uses $b_+=2B_0$ and
$$
 G_*=m_0-J(r+2621/B_0)-\eta-0.80/P_0-128/B_0,\qquad
                     W_*=w+r+2\eta+E_* .                          \tag{6}
$$

## 5. Choosing a common velocity for $P<448$

Take $f$ from ClippedFrequencies for $P<128$ and $f=f_0$ otherwise. Write $G=Rf$. As in [LayeredProfile](../comparison/LayeredProfile.md), $p_1,q_1,d_1$ now refer to this first rotation. We use a velocity $F$ in (2) of [ClockMatching](../comparison/ClockMatching.md) with cost allowance $\eta_2$ and displacement allowance $C_0$. Require
$$
             G(x+e)\le F(x)\le G(x-e)                               \tag{7}
$$
with $e=e_g$ everywhere and $e=e_c$ on $|x|\le1.26$.

For $P<48$ take $F=G$, $\eta_2$ from (1) of ClippedFrequencies, $C_0=1.01$, $e_c=e_g=0$. On the rest take $C_0=1.022$. The table uses units of $10^{-3}$ for $\delta$ and $10^{-6}$ for the last three entries.
$$
\begin{array}{r|r|r|r|rrr}
 P_0&P_{\rm upper}&h&10^3\delta&10^6\eta_2&10^6e_c&10^6e_g\\\hline
 48&64&27&34&10450&1700&1700\\
 64&128&17&53&7850&4500&4500\\
 128&192&13&68&3950&9700&22000\\
 192&256&11&81&2650&6500&15000\\
 256&320&9&93&2000&4900&11000\\
 320&448&7&115&1600&3900&9000
\end{array}
$$

Indeed $\eta_2\ge1/(2P_0)+20/b$ and $C_0\ge1+1/P_0+500/b$ on each row. Use the equal-length and unequal-length comparisons of ClockMatching to get its nonempty interval of velocities. Select the median with $G$ and use right limits as in OneCrossing, Section 4. In the first two rows ClippedFrequencies gives the comparison with $G$ at tolerance at most $\eta_2+e_c$. In the remaining rows the complete centered period argument of ClockMatching gives cost
$$
                   H/(2P_0)+1/(4P_0)+3/P_0^2+600/B_0 .
$$
For the central comparison $H=2.9$ suffices through $1.27+e_c$ and for the global comparison $H=6$ through $4.26+e_g$, since $H$ need only majorize $|x+1/2|+1+\delta$. The displayed cost is at most $\eta_2+e_c$ or $\eta_2+e_g$, respectively. All test arguments, including a neighborhood for the right limits, are in the ranges of those estimates. This proves (7).

## 6. Obtaining the launch from a drop alone

Use bars for the sign data of $F,RF$. The estimates for $\bar p_2,\bar q_2$ and $\bar d_2$ in [ReturnSeparation, Section 3](../comparison/ReturnSeparation.md) depend only on (7) and the central argument range. Thus
$$
 \bar p_2<0.031408+\delta+e_c,\quad \bar q_2-1>0.0163-\delta-e_c,
       \qquad \bar d_2\le(d_1+2e_c)(1+2\delta+2e_g)/4 .             \tag{8}
$$
Here the first two comparisons with the uniform field are those of LayeredProfile, (1), and the first width uses $1+p_1-q_1$ for the current field. The needed integration ranges fit the central interval by $0.081-\delta<p_1<0.082+\delta$ and (8) for the original rotations. The exponential bounds of that note apply with $1/2-\delta-e_g$ and $1/2+\delta+e_g$ as the two affine constants.

Take $k_0=4$ for $P<48$ and $k_0=8$ otherwise. We claim
$$
             F(x)-F_-(x+1+\theta)\ge 1/k_0\qquad(\theta>0).          \tag{9}
$$
Use the expansion factor $L=1+(1-2\delta)/(0.582+2\delta)$ of ReturnSeparation. The proof there of expansion at the two sign endpoints applies through $\delta=0.115$ since $p_1+0.1<0.5-\delta$ and $q_1+0.1<1.5-\delta$. For a positive excursion, $L^{k_0}s>1+s$ gives speed at least $1/k_0$ at $p_1-s$. Start from an integer at a time seam and repeat every $k_0$ periods, using protection from below. In the negative direction allow one preparatory period, then $k_0-1$ gain periods from the upper integer at $q_1+s$. The reached lower integer cannot be crossed upwards. These are the seam-to-seam counts of OneCrossing, Section 5.

The two radii can consequently be taken just larger than $1/(L^{k_0}-1)$ and $1/(L^{k_0-1}-1)$, respectively. Each is below $0.1$. Their sum plus $2e_c$ is strictly less than the lower bound on $d_1$ below. Hence at least one of the two comparisons in (7) gives the required magnitude for opposite signs, by monotonicity even when the given argument lies farther out than the central range. For equal signs the geometric and linear bounds of ReturnSeparation give at least $1/2-\delta-2e_g>1/k_0$. This proves (9).

Apply DigitProfile to the input $F$ with four fractional parts, starting at $a_1=\bar p_2$, $Q_1=\bar q_2$. The first positive gain can be taken to be $\min(u,1/2)/(k_0+2)$. To see this, write $\phi(s)=1/(1-F(s))$ where $F(s)<1$, with value infinity otherwise. For $s<\bar p_2$ the first value $F(s)$ is nonnegative since $\bar p_2\le\bar p_1$. At continuity points the drop (9) gives
$$
                 \phi(s)-\phi(s+1)\ge 1/(k_0+1)
$$
when finite, by taking the smallest first value zero. In using this inequality it suffices to integrate over $s=\bar p_2-x$, $0<x<1/2$. The second value is nonpositive there since $\bar d_1<1/2$ and $s+1>\bar p_2+1/2\ge\bar q_1-1/2>\bar p_1$. An infinite first integral gives the full gain. Thus the reciprocal-time integral at $\bar p_2-u$ is at least $1+\min(u,1/2)/(k_0+1)$, using its value one at $\bar p_2$. The usual gain $1-1/B$ at integral $B$ proves the assertion. This use of (9) does not need a separate lower bound on $\bar p_1-\bar p_2$.

## 7. Transfer of the four higher digits

The following are the width bounds for the argument in Section 6. For the first row use $\delta=0.028$. The columns after the period show a strict lower and upper bound for $d_1$, a seed for $\bar d_2$, the intercept $M_0$ for the descending velocity bound $M_0+x$, and an upper bound for the last rounded width.
$$
\begin{array}{r|rr|rr|r}
 P_0&d_{\rm lo}&d_{\rm hi}&\text{seed}&M_0&10^6 w_4\\\hline
 1  &.103&.145&.039&.59&220\\
 48 &.098&.150&.042&.61&270\\
 64 &.086&.166&.050&.65&450\\
 128&.076&.177&.059&.71&650\\
 192&.069&.188&.061&.72&750\\
 256&.062&.199&.064&.74&850\\
 320&.050&.218&.071&.78&1150
\end{array}
$$
The first two bounds follow by $x-\log(1+x)$ at $0.581-2\delta$ and $0.582+2\delta$. The seed uses (8), and $M_0>0.531408+2\delta+e_c+e_g$ as in LayeredProfile. Use grid depth 23 for the initial gains, as in Section 4. The positive tests now use two hits, giving at least $2/b$ for all times from $1/10$ through one in the unwrapped launch. The bounds on the cost keep $a_4-w_4>-0.11$ and $a_4<0.151$. The straight line stays an upper comparison on all launches by the geometric bound, and the line in the signed reference has upper velocity at least one by (7) and $G(x)\ge1$ for $x<-1/2-\delta$.

Apply Section 3 of LayeredProfile with $a=a_4$, $w=w_4$, $k=6$, $R=b^3$ and the following choices. The last three columns are in millionths.
$$
\begin{array}{l|r|r|rrr}
        & C_0&V&10^6 h&10^6 r&10^6(\eta-\eta_2)\\\hline
 P<48&1.01&4.63&600&210&1280\\
 48\le P<448&1.022&5.2&850&310&1820
\end{array}
$$
The bound $V$ is on variation per unit time of the continuous argument while its staircase terms are fixed. For the first row the arguments lie between $-4.06,4.06$ since $\delta\le0.028$, and both $|Y'|,|1-Y'|$ are below $4.60$ by the geometric bounds with affine constants $0.5\pm0.028$. For the other row $|x|\le4.16$ on the arguments before the clock shift, and the same bounds, using $e_g\le0.022$, are below $5.17$. The small factor $b/(b-1)$ therefore fits $V$ on each row. The adjusted arguments, including the extra unit on a mismatched clock interval, lie in $[-4.25,4.25]$ by the same lowest-fraction check as in LayeredProfile.

With these choices put
$$
 R_*=\big((C_0+0.001)V/h+800\big)/b,\qquad
          \rho=k_0 R_*,\qquad g_0=R_*+1221/b .
$$
On one piece there are at most seven changes of the height floor, since there are at most two monotone parts and total variation at most $5.17$. At most 18 omitted blocks cost $18/b$ each and at most 19 runs cost an additional $19C_0/b$ in total. Thus $400/b$ suffices on one piece. On an excursion of duration $T$, the bound of $2T+3$ pieces and the drop (9) give the claimed gap $g_0$ as in OneCrossing. In detail the charge is at most $R_*T+1200/b$ before the gain from the mismatched clock intervals, which is at least $(\rho T-\rho)/k_0$. Use an initial gap of $20/b$. The checks give
$$
      h+\frac bD(\rho+g_0)+1/b<\eta-\eta_2,\qquad
                          \rho<0.003,\qquad g_0<0.001 .
$$
The allowance on the displacement in (1) of ClippedFrequencies is already included in $C_0$.

Use the upper periodic return translated by $1/b$ and the reversed one translated by $1-w_4-1/b$, as in LayeredComparison, Section 5. They apply to every fresh height at most $B/(4b)$, also across arbitrarily many consecutive whole periods. The signed launch starts with the line of length $w_4+4/b$, then follows the unwrapped launch. The reference clock on this side is delayed by $\rho/R$ in top units. Its initial omission costs at most $11\rho/R$ in height and the first period ends with height at least $2/b-g_0/R$, unless already successful. The next launch at index $i$ is translated by $i/b$ in height and cost. Its initial reserve $1/b-g_0/R$ pays for the same short omission, and its height stays positive. This gives the strict lead of Section 2 by the last period. There is no requirement that the adverse error fit inside a small positive gain in the first part of the first period.

## 8. Unbounded orders and the weight test

The upper, reversed and signed profiles give the two integer conclusions of Section 1. For precision, use the upper-floor induction and higher-carry argument of ShortProfiles, Section 4, with fresh allowance $B/(4b)$ in both regimes. Its small-entry reverse estimate at a period end allows deficit plus one at most $(w+1/b+g_0/R)B$, where $R=b^{J-1}$ in the direct case. This fits the signed line of length $w+4/b$. When the initial deficit at a larger carry exceeds the fresh allowance, the bound $2b^{v+1}$ from a reverse floor $b^v$ in [TransportComparison, Section 6](TransportComparison.md) gives recovery on the nonnegative side in at most $16b^3+1<4M/b$ steps, with $M=B/b$. The auxiliary bound $(100k+5)b<B/(4b)$ holds at both $k=6,7$. These are the required size tests. The waiting and arbitrary-floor inductions use the same prefixes and stable residues as in LayeredComparison, with the initial ordinary clause now supplied by Section 2.

For $P<448$ take
$$
 \begin{split}
       G_*&=0.5163-2\delta-e_c-\gamma-\eta-4r-10514/B_0 ,\\
       W_*&=w_4+r+2\eta+E_* .
 \end{split}                                                       \tag{10}
$$
Use $\lambda\ge1/2-\delta$, (8), and the three profile losses at most $r+2621/B_0$ each as in ClockComparison, Section 3. On the first seven intervals of ClippedFrequencies, (2), the checks use the individual $\delta$ for (10). There we split the radix range at $9B_0/8$, use each lower endpoint in (1) of that note, and take the corresponding upper endpoint for $b_+$. On the remaining six rows of Section 5 and on the direct intervals take $b_+=2B_0$.

In (3) the certificate chooses $u$ in tenths using upper bounds on the logarithm and tries the pairs
$$
 (q,j)=(2000000,11666),(1800000,10600),(1000000,6275),
 (500000,3392),(100000,833),(30000,301),(10000,123)
$$
in that order, using the first with $qu\le B_0$. The 18 direct, 14 spectral and six matched cases pass, with largest upper bound on $uW_*$ equal to $0.928179$ rounded upwards. Each charge is compared to its own harmonic bound. This proves the required hypotheses on all nonzero labels. HarmonicEntrance gives sufficiency, and the zero label follows from [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Necessity holds since $T_e(x)+e\equiv2(x+e)\pmod m$. This proves (1). $\square$
