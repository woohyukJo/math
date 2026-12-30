# A common depth for every integer base from $2^{27}$

**Status.** Hand proof candidate. Two fixed [Poisson integrals](../comparison/DivisorEnvelope.md) and [elementary scalar bounds](verify_common_depth.py) suffice. There is no search over integer bases, denominators, phase lists or values of the depth. This argument has not been formalized in Lean.

**Theorem.** Let $b\ge 2^{27}$ be an integer, let $m$ be the odd part of $b-1$, and let $T_e(x)=x+s_b(x)+e$ for any fixed nonnegative integer $e$. For nonnegative integers $x,y$ with $x+e,y+e>0$,
$$
    (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
                  \quad\Longleftrightarrow\quad
    (\exists k\ge0)\ x+e\equiv2^k(y+e)\pmod m .
$$

Necessity follows by reducing $T_e(x)+e$ modulo $m$ and using invertibility of two. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. Take a nonzero cycle and the stable lift of its negative. Let $\alpha_i$ be the fractions of its phase representatives modulo $D=b-1$ in doubling order. Write $\ell$ for the period, $P=b/\ell$, and put
$$
 \begin{gathered}
 B=2^{27},\quad L=1+\log_2 b,\quad z=L/28,\qquad
 J=\min\{j\ge4:24\cdot3^{j-4}\ge .75L-3\},\\
                     A=24\cdot3^{J-4},\qquad V=J+5 .
 \end{gathered}
$$
In particular $J\le4+4\log z\le4z$. The first increase requires $L>36$, with $4\log(36/28)>1$. The successive transition points increase by factors greater than two.

All periods use the **same** clock length $b^J$ and height $b^{J+1}$. For $P\le262z^4$ we first take the velocity on the lowest clock and retain $J-1$ fractional parts. For $P>262z^4$ we compare all $J$ fractional parts directly. The common depth is possible because the final width of the comparison interval also gives a lower bound on the increase in its upper endpoint.

## 1. The mean and the first fast coefficient

Write
$$
 f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor),
 \quad f_{\rm u}(x)=1/2-x,\quad
 \lambda=\min_y\operatorname{avg}_i\{y-\alpha_i\}.
$$
Let $g_*=\min_i g_i$ be the least first coefficient of speed $b$ over the minimal rotation orbits. We use
$$
   g_*/b>\lambda-.0045,\qquad
   g_*/b>\lambda-.60/P-(2L+20)/b\quad(P\ge262z^4).                  \tag{1}
$$
For the first bound use (2) of [PrimitiveReward](../comparison/PrimitiveReward.md) with $h=.0015$, $u=1/5000$, $t_0=1/24000$. Then $U<.0006$, $V_{\rm penalty}<.21$ and $Z<.000163$. Take $X=.00137b$. The potential error there gives the displayed loss. If its parameter is nonpositive the conclusion follows already from $g_i\ge2$. For the second bound use [RewardShift, (2)](../comparison/RewardShift.md) with $X=\ell/4$. There $E\le1/(4P)+(10+\log b)/b<.001$ and $J_{\rm penalty}(r)\le r^2/(6(1-r))$ at $r=\ell/D$. The positive-parameter condition follows from [BinaryWidth, (2)](../comparison/BinaryWidth.md), since $\lambda\ge1/L-2^{1-\lceil\log_2 D\rceil}$.

For $P\le6100z^4$ use
$$
      \|f_0-f_{\rm u}\|_\infty\le
          d_b(P)=\frac{P}{\pi\sqrt b}
             (\log(\sqrt b/P)+1.845)+\frac{2P}{b}.                 \tag{2}
$$
This follows from [CosetEnergy, (3)](../comparison/CosetEnergy.md) at $h=\sqrt b/P\ge1$. Thus $\lambda\ge.5-d_b(P)$. For fixed $b$ the right side of (2) increases in this range, and $P d_b(P)$ is convex by differentiation. For $1\le x\le6100$ and $0\le s\le4$ it satisfies
$$
 d_b(xz^s)\le d(x)=\frac{x}{11585\pi}
                (\log(11585/x)+1.845)+\frac{2x}B.
$$
Indeed $z^4\le \sqrt{b/B}$ and $(\log u+1.845)/u$ decreases for $u\ge1$. In particular $d(45)<.0092$ and $d(262)<.0406$.

## 2. One velocity on the lowest clock

Assume $P\le262z^4$. Set $G=R f_{\rm u}$ in the notation of [RotationIteration](../comparison/RotationIteration.md). We will supply a nonincreasing right-continuous velocity $F$ for the ordered discrete comparisons of [DivisorEnvelope](../comparison/DivisorEnvelope.md). In (1) there replace $G$ by $F$ and use the same displacement allowance $1.1$. There is a price $\eta_2$ and a central error $e_c$ with
$$
 \begin{array}{c|cc}
       &\eta_2\text{ at most}&e_c\text{ at most}\\\hline
   P\le45z^{3/2}&.0145/z^{3/2}&.002\\
   45z^{3/2}<P\le262z^4&.01112/z^{3/2}&.046
 \end{array}
$$
The location bounds are
$$
      G(x-u)\ge F(x)\ge G(x+u)
       \quad\begin{cases}
             u=e_c&(|x|\le1.26),\\
             u=.075&(\text{all }x).
            \end{cases}                                            \tag{3}
$$

For $P\le34.6z^{3/2}$ take $F=G$ by the first integral of DivisorEnvelope. Its cost domain is $|x|\le J-.93$. For larger $P$ the domain we use is $|x|\le J-.84$. Choose
$$
     \eta_2=.0145/z^{3/2}\quad(P\le45z^{3/2}),\qquad
     \eta_2=.5/P+2V/b\quad(P>45z^{3/2}).
$$
In both cases $\eta_2\ge .5/P+2V/b$. We use [ClockMatching, Section 1](../comparison/ClockMatching.md). Its order comparison is valid here with the step bound $V/b$ and gap $2V/b$ since the phase delay in inputs is strictly below $\ell$. Its end charge is at most $1+1/P+2V/b<1.1$. At the trial costs $|x|\le J-.84$ the equality rule has increments within the allowed step bound. Arbitrary starting phases are allowed at the cuts between repetitions. This yields a simultaneous velocity.

To obtain (3) it suffices to locate the two displacement bounds at slightly displaced costs as in ClockMatching, Section 2. Through $45z^{3/2}$ use the second integral of DivisorEnvelope with the price difference $.002/z^{3/2}$. Its domain extends to $J-.75$. For larger $P$ the following calculation proves the location. Write $Y$ for an affine reference at cost $A$ and take $H\ge |A+.5|+1$. Put
$$
  s=(H+.001)/(2P),\qquad U=1/(4P)+H/(4P^2).
$$
The symmetric full-period estimate of [PathBounds, Section 1](../comparison/PathBounds.md) applies at this $H$. The displacement bounds for $G(A)$ follow with allowance $1+U+(V+2)/b<1.1$ and price
$$
                d_b(P)+s+U+(3V+3)/b .                             \tag{4}
$$
In fact the proof of [CyclicBlocks, (7)](../comparison/CyclicBlocks.md) applies on the gap strip from $(V+1)/b$ to $U+(V+2)/b$. On the lower side compare the unwrapped argument at each step to $A+t-Y$ reduced by $s+d_b(P)+V/b$. The interpolation costs $(V+1)/b$. The spatial floors are ordered on the gap strip. After the symmetric shift, replacing $f_0$ by the affine field costs $d_b(P)$, and the remaining $V/b$ pays for the step multiplier by the unit slope. Thus adverse growth is at most $U$. The upper side has the opposite signs.

For the central bound use $H=3$, and globally through the needed domain use $H=J+.8$. In both cases the trials have $A=x\pm u$ as in (3), with a little room at the endpoints. The differences between (4) and $\eta_2$ are at most
$$
       d_b(P)+1.31/P+.00001,\qquad
       d_b(P)+2.30z/P+.00001 ,
$$
respectively. By (2) these are below $.046$ and $.075$ on $45z^{3/2}\le P\le262z^4$. Multiply each inequality by $P$ and check its two endpoints by convexity. The median and right-limit construction of [SignedClockShifts, Section 3](SignedClockShifts.md) now proves (3), with the extension outside the stated domain.

## 3. Returns with a variable number of digits

Let $s$ denote the number of fractional parts of [DigitProfile](../comparison/DigitProfile.md). There are two inputs to the same construction.

* In the rotated case $P\le262z^4$, take $s=J-1$ and field $F$ of Section 2. The return starts at cost $a_1=\bar p_2$ with $Q_1=\bar q_2$ and width $w_1=\bar d_2$, the sign data of $RF$.
* In the direct case $P>262z^4$, take $s=J$ and field $f_0$. Use $a_1=p_1,Q_1=q_1,w_1=d_1$, the sign data of $Rf_0$.

Use unwrapped returns $Y_j$, costs $a_j$, rounded widths $w_j$ and endpoints $Q_j=1+a_j-w_j$. The equations, the minimum principle and their translations are those of Sections 1–3 of DigitProfile. For the rotated input the same proofs apply as in [LayeredProfile, Section 2](../comparison/LayeredProfile.md). They use monotonicity, the one-sided bounds at jumps and the straight upper comparison $Y_j(t)\le t$ when the field is strictly below one at the chosen cost. On the last level take a launch $Z$ with cost $a_s-\tau$.

### The two initial intervals

In the rotated case, the two-radius argument of [CoupledRange, Section 3.1](CoupledRange.md) at zero affine error, using (3), gives
$$
 \begin{aligned}
       F(x)-F_-(x+1+\theta)&\ge1/4\quad(\theta>0),\\
       \bar p_2&<.031408+e_c\le.077408,\qquad
       \bar q_2-1>.0163-e_c,\qquad \bar d_2<.062.                    \tag{5}
 \end{aligned}
$$
Indeed take $u=.581$, $v=.582$, $l=1+1/v$, $d_0=u-\log(1+u)$. For $R_j=\max(1/(l^j-1),(1-d_0)/((1+u)l^{j-1}-1))$ we have $R_4<.1$ and $R_4+R_8+.092<d_0$. For equal signs use $.5-2\cdot.075>1/4$. The upper width is at most $(v-\log(1+v)+.092)(1+.15)/4$. We will also use $-(x-.425)_+\le F(x)\le(.575-x)_+$ by the geometric bounds in LayeredProfile and (3).

In the direct case $0<p_1\le1/6$, $q_1>15/16$, $d_1\le.181$ by [EightRotations](../comparison/EightRotations.md) and [SignedEntrance, Section 3](SignedEntrance.md). Write $\Gamma=\lambda+q_1-1$. From BinaryWidth and (2),
$$
       \Gamma\ge1/(2L),\qquad
           \Gamma\ge 7/16-d_b(P)\quad(P\le6100z^4).                 \tag{6}
$$

### Integer counts for ascent

Take $u_1=1$, $n_1=\lfloor5L\rfloor$ in the rotated case and $n_1=\lfloor2L\rfloor$ in the direct case. Define
$$
   u_{j+1}=u_j+n_j+1,\qquad n_{j+1}=\lfloor.75 L n_j\rfloor .
$$
Use reductions $r_j=u_j/b$ for $2\le j\le s$. Take $\tau=(u_s+n_{s-1})/b$ after rotation and $\tau=u_s/b$ in the direct case. We claim $n_j$ periods suffice to reach the next integer at cost $a_j-u_j/b$ for every $j<s$.

At level one write $v$ for the fractional starting height plus $1/b$. In the rotated case one period gains at least $\min(v,1/2)/6$ unless the top is reached by [SignedEntrance, Section 6](SignedEntrance.md) and (5). The growth factor is at least $7/6$ until $v\ge1/2$, with at most seven further periods needed. In the direct case the gain is at least $v/(2+v)$ by the unit translation of $f_0$, as in [AlignedEntrance, Section 2](AlignedEntrance.md). For $v\le1$,
$$
       \log(1+1/(2+v))\ge\log(3/2)-v/6 .
$$
On successive periods ending below $v=1$ the sum of the starting $v$ is at most three since each increase is at least $v/3$. Thus at most $(\log b+.5)/\log(3/2)+3$ periods suffice. Both initial counts fit $n_1$.

For the next return use (5) of DigitProfile with $s$ there equal to $u_j/b$. For a subsequent period at the next level, let $i$ denote the integer part of the fractional height in units $1/b$. The same smaller cost reduction permits at least
$$
        \min(1+\lfloor i/n_j\rfloor,\ \lfloor(b-1)/n_j\rfloor)
$$
further units or a hit, by (6) of DigitProfile. Indeed the cost slack is strict by $u_{j+1}=u_j+n_j+1$. As in [LogarithmicDepth, Section 2](LogarithmicDepth.md), the resulting count is at most $3+(n_j+1)\log b+2n_j^2/b<n_{j+1}$ since $n_j\ge56$ and $n_j/b<.0002$. On the final launch take two hits after rotation and one in the direct case, valid by the definition of $\tau$.

Here are the bounds on these counts including their dependence on $J$. In the two cases respectively the final $n_{s-1}$ is bounded by
$$
        5L(.75L)^{J-3}<.000022 b/z^4,\qquad
        2L(.75L)^{J-2}<.000185 b/z^4 .
$$
Substitute $J\le4+4\log z$. After multiplying either left side by $z^4$, its logarithmic derivative with respect to $\log z$ is at most $7+4\log21+8\log z<28z\log2$. Therefore it suffices to check $z=1$. Denote the applicable left side by $n_*$. The geometric sum of the upper counts is at most $1.05n_*$. Thus
$$
   b\sum_{j=2}^s r_j\le J^2+1.1025 n_*,\qquad
   b\tau\le J+\begin{cases}2.05n_*&\text{after rotation},\\
                           1.05n_*&\text{directly}.
                \end{cases}                                        \tag{7}
$$

### Width and endpoint

Set $\varepsilon=(2J+20)/b$ and $y_j=1+a_{j+1}-Q_j$. The elementary induction used below is
$$
 \begin{gathered}
   -r_{j+1}\le y_j\le w_j,\qquad Q_{j+1}-Q_j=y_j-w_{j+1},\\
                 w_{j+1}\le (y_j)_+/k_j+\varepsilon .               \tag{8}
 \end{gathered}
$$
The factors $k_j$ in the rotated case are $4,6$ followed by threes. In the direct case they are $3,3,4$ followed by threes. For (8) use the descent estimate (10) of DigitProfile with $M_j\le1/(k_j-1)$ through $w_j$. The increasing argument speed through one is at most $J+4$ by $Q_j\le7/6$ and the lower bounds on the fields. With up to four cells [RoundedDescent](../comparison/RoundedDescent.md) gives the stated $\varepsilon$ including width rounding.

In the rotated case repeat the inverse-time argument of CoupledRange, Section 3.2. Here $.5+\bar p_2+.075<.66$ and the width is below $.062$. Thus with $H(x)=\log(1+x/1.66)$ the inverse thresholds $h_1=H(.938)$, $h_{i+1}=H(h_i-.062)$ exceed $.44,.20,.08$, respectively. This gives the four descending bounds $1/3,1/2,1,2$ through $.08,.20,.44,1$. The last follows from the geometric estimate $M_1(x)\le.66+x$. Hence $w_2<.016$. Form the integral of $1/(1+M_1)$ using these step bounds and subtract $\varepsilon<.00001$ after each application. Its fifth iterate from one exceeds $.062+.016$, so $M_2\le1/5$ through $w_2$ by (11) of DigitProfile.

In the direct case the first three factors follow from [InverseSeams, Section 3](../comparison/InverseSeams.md). Its uniform bound $M_j(x)\le1+x$ uses the reflected cycle. At all subsequent levels in both regimes even the constant bound $13/6$ through one suffices in the velocity update. Indeed the second iterate of $x\mapsto6x/19-\varepsilon$ exceeds $.09$, while the sum of the current and next widths is below $.09$ by (8) and the preceding factors. This gives the factor three thereafter.

Each endpoint loss is at most $r_{j+1}+\varepsilon$. In particular (7) guarantees all the margins in the construction inductively. In the direct case $\sum r_j+\tau+J\varepsilon<.00043/z^4<1/(2L)$, so all lower costs are above $-\lambda$ and exceed $-.11$. In the rotated case the loss is below $.00012/z^4$ and every lower cost exceeds $-.031$ by (5). The geometric upper bound on $F$ at those costs is strictly below one, as required.

Let $A'=\prod_{j<s}k_j$, equal to $A$ in the rotated case and $3A/2$ in the direct one. Put $t=(w_s-2\varepsilon)_+$. Reading (8) backwards gives
$$
 \boxed{\quad
 t\le w_1/A',\qquad w_s\le t+2\varepsilon,\qquad
 Q_s\ge Q_1-\sum_{j=2}^s r_j-J\varepsilon+(A'-1)t .
 \quad}                                                             \tag{9}
$$
Indeed $w_{j+1}\ge v+2\varepsilon$ for $v>0$ implies $w_j\ge y_j\ge k_j(v+\varepsilon)$, so the corresponding endpoint increment is at least $(k_j-1)v$. These increments telescope in the backwards estimate. For $t=0$ use the individual bounds.

## 4. Integer comparisons and all higher carries

At the common clock and height set
$$
 M=b^J,\qquad B_*=b^{J+1},\qquad
 d_-=\lfloor b(a_s-w_s-\tau-\eta)-32\rfloor,\quad
 d_+=\lceil b(a_s+\eta)+8\rceil,\quad C=1-d_- .
$$
We require common early exit at $C$ in the sense of [WeightedBridge](WeightedBridge.md) and $2-d_+\le c_i\le C$ on every rotation orbit. Here $c_i$ is the exact finite-peak threshold on that orbit. In either case use the periodic upper and reverse heights, the signed first period and the successive spatial translations by $i/b$ of [ProfileEntrance, Sections 3–4](ProfileEntrance.md). Its waiting, recovery and upper pivot argument at unbounded orders uses only the integer controls proved below. We give the transfer details since the two continuous clocks have different units.

### Direct comparison

Use $H=J+1.2$ for the unwrapped speed bound since $-x\le f_0(x)\le1-x$ and $-.11<a_s-\tau\le a_s\le1/6$. The multiplier $b/(b-1)$ fits the same bound by (2) and the growth of $J$, or directly by $J+1+1/6$ before multiplication. Take
$$
 s_0=(H+.001)/(2P),\qquad U=1/(4P)+H/(4P^2),\qquad
 \omega=s_0+U,\qquad \eta=\omega+9V/b .
$$
These are the full-period path estimates of Section 2 with zero rate. We have $2\omega\le 5.73 z/P$ and $U+(4V+1+2V^2)/b<.05$.

The final one-hit launch has $Z(v)>1/b+.05/b^{J-1}$ from $v=.96$ through one. Indeed (7) of DigitProfile gives $Z(v)\ge1/b+Y_J(v-n_{J-1}/b)$ after the hit time. On $.94\le u\le 1-L/b^{J-1}$ a return height in $(0,.05/b^{J-1}]$ would have spatial sum at most $.05b/D$ and argument above $3/4$. There $f_{0,-}\le-1/(2L)$ by the frequency of $01$ in the binary word, as in [OneCrossing, Section 1](OneCrossing.md). A fall to zero would follow too soon, and zero could not be left upwards or persist to the endpoint. Thus $Y_J(u)>.05/b^{J-1}$ there. Use $L/b^{J-1}<1/b\le n_{J-1}/b<.01$. This verifies (1)–(2) of ProfileEntrance, since also $w_s+20/b<.01$. Its transfer theorem yields the assertions.

### Comparison after taking one velocity

Here $s=J-1$ and the final two-hit launch gives $Z(v)\ge2/b$ for $.01\le v\le1$ by (7) of DigitProfile. Use the inner units $b^2$ in time and $b^3$ in height. The top period and height in these units are both $R=b^{J-2}$. Set
$$
 \begin{aligned}
 h_*&=3.4\sqrt{z/b},\qquad D_*=240z^2,\qquad
       R_*=(1.102 J/(2h_*)+2D_*)/b,\\
 \rho&=4R_*,\qquad g_0=R_*+(3D_*+2J+12)/b,\qquad
                   \eta=\eta_2+.00060/z^{3/2} .
 \end{aligned}
$$
Then $\rho<.003$, $g_0<.001$ and
$$
       h_*+(b/D)(\rho+g_0)+2/b
        \le6.65\sqrt{z/b}+3300z^2/b\le\eta-\eta_2 .
$$
We prove the same adverse-gap bound $g_0/R$ in top units as in [SignedClockShifts, Section 4](SignedClockShifts.md).

Use $\gamma=\sum_{l=0}^{J-2}b^{-l}$, $N(t)=\sum_{l=0}^{J-2}\lfloor t/b^l\rfloor$ and the spatial staircase $N$ or $N(x)-\lfloor x/R\rfloor$. The ordered integer envelopes of ProfileEntrance differ from the input by at most $(J+2)b$ at optimization and their steps have size at most $Vb$. For a local integer cost $d$, time $t=i/b^2$ and height $X=x_i/b^3$, put $H_{\rm in}=(d+(t-X)/R)/D$ as in that proof. In a group of whole blocks of $b$ inputs starting at $i=Qb$ within an integer time unit take a fixed upper bound $m'$ for $\sum_{l=3}^{J+1}\lfloor w_i/b^l\rfloor$ on the lower side, a lower bound on the upper side. Here $w_i$ is the optimizing integer input. By the floor identity of [LayeredProfile, Section 3](../comparison/LayeredProfile.md), the lowest-clock cost is
$$
      \frac{d+Q+D(m'-N(t))+bt-Q-bX}{D}
                    =H_{\rm in}+\gamma(t-X)-N(t)+m' .
$$
This uses $b/D=\gamma+1/(RD)$ and preserves the actual rotation. The displacement estimate in Section 2 therefore applies to whole blocks at the indicated moving costs.

Shift the reference clock by $-\rho$ on the lower side and $+\rho$ on the upper. On an excursion from $(2J+11)/b$ towards $g_0$, the height gap suffices to order the spatial floors at each input, including the optimization and interpolation errors. Use the lower left staircase or the upper right one as in LayeredProfile. On a time mismatch the gain of one in the argument gives a velocity gain at least $1/4$ by (5), with an extra argument separation $1/b$. The geometric bounds on the field and $-.031<a_s-\tau\le a_s<.078$ imply $|Y'|,|1-Y'|<J-.34$ for the untranslated paths, hence speed at most $J$ for the continuous argument including $\gamma$. Spatial translations cancel the prescribed cost changes. On the negative line the argument is $a_s-\tau-1$, where $F\ge1$ by (3). Before the mismatch adjustment all other arguments have magnitude at most $J-1+.078$. The lowest clock fraction pays all but $\rho$ of the additional unit in the argument. Thus the domain $J-.84$ suffices. On the first range of DivisorEnvelope the tighter bound $0<a_s-\tau\le a_s<.032$ gives the required $J-.93$ domain.

Cut at the actual and shifted time seams. On each piece the reference has at most two monotone parts and variation below $J$, hence at most $J+2$ changes of the spatial staircase, including both sides of a contact. At most $2J+6$ omitted blocks cost at most $(2J+6)/b$ apiece since $V+J+1/4<2J+6$. At most $2J+7$ remaining runs each cost $1.1/b$ in addition to their time rate. The combined fixed cost fits $D_*/b$. By [ReflectedWindows](../comparison/ReflectedWindows.md) with $b h_*/J\ge1500$, the rate on the runs is at most $1.102 J/(2b h_*)$. With at most $2T+3$ pieces the adverse increase is at most
$$
           R_* T+3D_*/b-(\rho T-\rho)/4
                                  < g_0-(2J+11)/b .
$$
This proves the comparison for repeated returns as well as the signed launch. In top units the omitted initial portion costs at most $V\rho/R$, smaller than the available $1/b-g_0/R$ from a two-hit launch. The signed line has length $w_s+20/b<.01$. The first period therefore fits the same reversal and the last period reaches its target strictly before the deadline. The identical continuation at larger orders proves both required integer assertions.

## 5. The entrance test

Write $c=\min c_i$, $N_*$ for the length in [CircularReturns, (2)](CircularReturns.md) and $U_*=C-c+N_*+3$. We may take $N_*\le3L^2$. We have $C\le\lceil b/3\rceil$ and $d_+/b<.179$ by the cost estimates above. Together with $g_i\le\lceil b/2\rceil+8$ by [FastLines](../comparison/FastLines.md) this gives $c+D-1\ge\lceil b/2\rceil+8$ and $g_i-c<.68b$. Both applications below use the same entrance implication, namely Section 5 of [EntranceChain](EntranceChain.md) with the indicated upper bound on early motion.

In both cases take a weight $\exp(-1/n)$ with
$$
             n=\frac b\sigma (W+t),\qquad t\ \text{from (9)}.
$$
We will show $U_*/b\le W+t$ and $n\log(1+n)\le g_*-C$. For the latter check the term at $t=0$ and use the increase $(A'-1)bt$ in the speed gap to pay for the derivative. In fact $n/b<.036$ below, so $1+\log(1+n)<.694 L-3$.

### Rotated case

Use (1), (5), (7), (9) and the integer bounds. They give
$$
 \begin{aligned}
   U_*/b&\le t+2\eta+.00008/z^4,\\
   (g_*-C)/b&\ge .5163-d_b(P)-e_c-.0045-\eta-.00012/z^4+(A-1)t .
 \end{aligned}                                                       \tag{10}
$$
The first small term pays for $\tau+2\varepsilon+(N_*+44)/b$, the second for $\sum r_j+\tau+J\varepsilon+34/b$. Use
$$
   \sigma=.94+1/L,\qquad
   W=\begin{cases}.0304/z^{3/2}&P\le45z^{3/2},\\
                   .0236/z^{3/2}&45z^{3/2}<P\le262z^4 .
    \end{cases}
$$
Indeed $\eta$ is at most $.01510/z^{3/2}$ and $.01172/z^{3/2}$ respectively. In (10) the corresponding bounds on $d_b(P),e_c$ are $.0092,.002$ and $.0406,.046$.

For the weight fraction use [AutomaticWeight](AutomaticWeight.md) with $q=2^{21}$, $j=8192$, $a'=.70L$ for its auxiliary scalar. We have $n\ge q$, $(N_*+3)/n<.002$ and $n/b<.036$ by $t\le .062/A$. In (3)–(4) of that note one can retain $(N_*+3)/n$ as in [LogarithmicDepth, Section 5](LogarithmicDepth.md) since the actual exponent is at most $1/n$. The two lines there are bounded below by $.941+.028\mu$ and $.814+.264\mu$ using $\log j+.54<H_j<\log j+.579$. For the first through $\mu=.55$ and the second thereafter,
$$
        .70L(E-.94)-.70>\sigma(\mu+.002-E)
$$
with $E$ the indicated lower line. Check the endpoints by linearity using $L\ge28$ and $\sigma\ge.94$ on the negative right sides. Thus $U_*\le n\sigma$ suffices. The other size tests in AutomaticWeight hold by $n/b<.036$ and the logarithm bound above.

At $t=0$, $W/\sigma<.0324$ so $\log(1+bW/\sigma)<.694 L-4.1$. The bound $W(.694L-4.1)/\sigma$ is largest at $L=28$ since the logarithmic derivative of $(.694 L-4.1)/\sigma$ in $\log L$ is below $1.5$. Substitution in (10) leaves margins greater than $.0076$ and $.0425$ respectively. Also $(A-1)\sigma\ge(.75L-4)\sigma>.694 L-3$. This proves the speed inequality on the whole interval of $t$.

### Direct case

Put $x=\min(P/z^4,6100)$ so $262\le x\le6100$. Take
$$
         \sigma=.88,\qquad W=\frac{5.73/x+.00022}{z^3}.
$$
In this case $A'=3A/2$. From (1), (6), (7), (9) and $2\omega\le5.73z/P$ we obtain
$$
 \begin{aligned}
        U_*/b&\le W+t,\\
        (g_*-C)/b&\ge
            \Gamma-\frac{3.465/x+.00043}{z^3}+(A'-1)t .             \tag{11}
 \end{aligned}
$$
Here $.00022/z^4$ covers $\tau+2\varepsilon+(N_*+44+18V)/b$. The second small error covers $\sum r_j+\tau+J\varepsilon+(9V+2L+54)/b$. Use [HarmonicEntrance](HarmonicEntrance.md) with $q=10000$, $j=123$, whose fraction exceeds $.88$. We have $n\ge10000$ and $n/b<.036$ by $t\le .181/36$. The mass at the chosen weight is at most $1+n$. Finally $(A'-1)\sigma\ge(1.125L-5.5)\sigma>.694L-3$, so again only $t=0$ needs checking.

Write $w(x)=(5.73/x+.00022)/.88$. Then
$$
              \log(1+bw(x)/z^3)\le z^2\log(1+B w(x)).
$$
Indeed the left side is at most $\log(1+B w(x))+28(z-1)\log2$, and $2\log(1+B w(6100))>28\log2$. It suffices by (11) that
$$
       w(x)\log(1+B w(x))+3.465/x+.00043<z\Gamma .                  \tag{12}
$$
When $P\le6100z^4$ the right side is at least $7/16-d(x)$ by (6). Multiply the proposed inequality by $x$. The term $xw(x)\log(1+B w(x))$ is convex in $x$ since $v\log(1+Bv)$ is convex and $w(x)$ is affine in $1/x$. The term $x d(x)$ is convex as well. Hence both endpoints suffice. At 262 and 6100 the left sides of (12) before multiplication are below $.390951$ and $.016917$, respectively. Both pass. The last bound is also below $1/56$, which proves (12) for the entire range $P\ge6100z^4$ by $\Gamma\ge1/(2L)$.

This proves the entrance hypotheses in both cases and completes the proof. $\square$

**Reproduction.** Run [the fixed integral checks](../comparison/verify_divisor_envelope.py) and [the scalar checks](verify_common_depth.py) with assertions enabled. The first uses 280 real grid locations for each of two integrals. The second checks the inequalities at the stated endpoints, including the factors in the two weight criteria. Neither program generates phases or iterates a river.
