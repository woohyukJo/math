# Choosing seven or eight digit scales

**Status.** Hand proof candidate with rational checks of the common numerical inequalities. This extends [EightScales](EightScales.md). It also uses that proof for the larger bases. The argument has not been formalized in Lean.

**Theorem.** Let $b\ge2^{96}$ be an integer, $D=b-1=2^\alpha m$ with $m$ odd, and $T_e(x)=x+s_b(x)+e$ for fixed $e\ge0$ on $x\ge0$, $x+e>0$. Then
$$
      \boxed{\quad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
           \quad\Longleftrightarrow\quad
       \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
           \quad}                                                  \tag{1}
$$
No minimality of the stated bound is claimed.

We treat $2^{96}\le b<2^{128}$. Use the stable negative lift of any nonzero label and the notation of [RelativeWidth](../comparison/RelativeWidth.md):
$$
    \ell=\text{period},\quad R=\lceil\log_2 D\rceil,\quad
    d_j=1+p_j-q_j,\qquad \omega=\lambda+\Lambda ,
$$
where $\lambda=\min_z\operatorname{avg}\{z-x_i\}$ uses the phase fractions and $\Lambda$ is the limiting sign cost. We have
$$
            \omega\ge\max(1/256,d_1/3),\qquad
                   d_6\le\min(2^{-13},3\omega/2048) .                \tag{2}
$$
These bounds are from Section 1 there, which needs only $12\le R\le128$ for (2). For the fast coefficients and the long periods use [FrequencyWeights](../comparison/FrequencyWeights.md).

## 1. The three choices

Fix the comparison parameters as follows. The decision uses just a period bound and a continuous width. The proof needs no determination of which particular labels meet either test.
$$
 \begin{array}{c|c|c|c}
      \text{condition}& h&\varepsilon &\tau\\\hline
 \ell\le b\,2^{-24},\ d_1\le1/32 &7&2^{-17}&2^{-23}\\
 \ell\le b\,2^{-24},\ d_1>1/32   &8&2^{-16}&2^{-22}\\
 \ell>b\,2^{-24}                 &8&2^{-10}&2^{-22}
 \end{array}                                                       \tag{3}
$$
Take the two costs
$$
     \delta_-=\lfloor b(q_{h-2}-1-\varepsilon)\rfloor,\qquad
     \delta_+=\lceil b(p_{h-2}+\varepsilon)\rceil .
$$
Again it suffices to prove a common early exit at $C=1-\delta_-$ and a linear peak bound at $1-\delta_+$. Indeed with $c$ the minimum exact finite-peak threshold, $g_*$ the minimum first fast coefficient and $d=d_{h-2}$ we then have
$$
             C-c\le b(d+2\varepsilon)+1,\qquad
            g_*-c>b(\omega-2^{-12}-d-\varepsilon)-2                \tag{4}
$$
as in Section 1 of EightScales.

In the first row, apply the integer enclosure of [EightRotations](../comparison/EightRotations.md) starting with $w_1=1/64$ or $1/32$. The first choice gives $d_5<1/430000$ if $d_1\le1/64$. The second gives $d_5\le d_1/2700\le\omega/900$ otherwise, by the proportionality calculation in RelativeWidth. In the latter case $\omega>1/192$. In the second row $\omega>1/96$, and in the last row $\omega>0.43$ by FrequencyWeights.

For the weight $r=b^{-1/(g_*-c)}$, $U=C-c+N+1$, use $\log b<89$, $N\le3\cdot128^2$ in [WiderGap](WiderGap.md). The [arithmetic checks](verify_seven_or_eight.py) give
$$
                          U\log(1/r)<0.44
$$
in all the cases from (2)–(4). All remaining numerical requirements there follow as in EightScales, using $d\le2^{-13}$, $\varepsilon\le2^{-10}$ and $-1/8\le\Lambda\le1/6$. Thus the two comparisons imply (1).

## 2. Period and velocity bounds

Keep the signed rules, domain (5), local time $v$, reference speed bound $V=20$ and period assertion of EightScales. Replace its parameters by
$$
 \begin{gathered}
    N_j=2^{66}\ (2\le j\le h-2),\qquad
    N_{h-1}=N_h=2^{42},\qquad G=2^{-39},\qquad G_s=32G/\varepsilon,\\
    e_2=\varepsilon/8,\qquad
    \eta_2=\begin{cases}
       7\varepsilon/32 &\ell\le b\,2^{-24},\\
       \varepsilon/2 &\ell>b\,2^{-24},
    \end{cases}\qquad
    e_j=\eta_{j-1}+\tau/2,\quad \eta_j=e_j+7\tau/2\ (j>2).
 \end{gathered}                                                     \tag{5}
$$
The original domain bounds on the costs, absolute heights, increments and argument adjustments remain valid. We have
$$
        e_j+2\tau<5\varepsilon/8,\qquad
         N_2/b\le\tau/128,\qquad 4/G<b\varepsilon/32 .
$$
For $1\le j\le h-2$ at distance $\varepsilon/8$ or more on the appropriate side of $\Lambda$ or $\Lambda+1$, the speed bound is at least $G_s$ in magnitude by [VelocityBounds, (1)](../comparison/VelocityBounds.md). In the first row of (3) use its estimate at $2^{-20}$ through step five. In the second and third rows use the estimate at $2^{-19}$ through step six. These are bounds on both relevant one-sided limits as required.

## 3. First-scale estimates

We prove (6) of EightScales on every subinterval of a period with $E_2$ as follows:
$$
 \begin{array}{c|c}
        \ell\le b\,2^{-24} &E_2=2^{-31}\\
        \ell>b\,2^{-24}    &E_2=\varepsilon/30 .
 \end{array}
$$
For short periods take complete phase cycles with at most one incomplete final piece. For long ones use cells of $\lfloor b\varepsilon/128\rfloor$ clocks. As in EightScales the integer part is retained at every step, and conversion from counts to heights is made once per subinterval. The adjustment in the floor argument is at most $32N_2/b\le2^{-25}$, and the oscillation of $Z$ on each cell is at most $12\varepsilon/128$ in both cases. These together fit $e_2$. From (1) of FrequencyWeights the normalized discrepancy on a cell, including the telescoping phase difference, is at most $2^{-32}+1/b$. In the short case only the incomplete piece pays this error. In the long case there are at most $129/\varepsilon$ cells. Both claims follow, including an allowance $200/b$ for the conversion and the two partial inputs.

To compare through $N_2$ periods on the short case take the comparison strip with $\tau_2=\varepsilon/32$ in Section 3 of EightScales. We have $\eta_2=e_2+3\tau_2$, $4E_2<\tau_2/(4V)$ and $5E_2<\tau_2$, so its proof applies unchanged.

For long periods there is a stronger comparison directly on the strip. By FrequencyWeights the first velocity $f_0(z)$ and its left limit differ from $1/2-z$ by at most $0.08\varepsilon$ at every argument. For a lower comparison let $Y$ be the reference at $a+\eta_2$ and use
$$
                       \varepsilon/64\le Y-X\le\varepsilon/8 .
$$
In (6) of EightScales the input integer part $m_i$ is at most $\lceil Y\rceil-1$ throughout each whole step. The difference between the argument for the upper velocity of $Y$ and that for the lower estimate on $X$ is at least $\eta_2-e_2-\varepsilon/8=\varepsilon/4$. Thus the surplus is at least $0.09\varepsilon$ at all times in the integral estimate. For an upper comparison at $a-\eta_2$ use $\varepsilon/64\le X-Y\le\varepsilon/8$, $m_i\ge\lfloor Y\rfloor$ and the same argument difference with signs reversed. The two partial endpoint steps fit the allowance $200/b$. Every complete period within the strip now decreases the gap, and the two partial ends increase it by at most $2E_2<7\varepsilon/64$ in total. Thus the reference estimate holds with allowance $\varepsilon/8$. For both period ranges the error in the complete-period assertion including the finite velocity endpoint is at most $1+\varepsilon/8$.

## 4. The remaining digit scales

Use the shortened groups of Section 4 of EightScales. At a higher scale the rounding in the normalized translated cost is at most $32N_2/b\le\tau/4$, and the oscillations of $Z$ and $Y$ are at most $12\tau/128$ and $20\tau/128$. The integer floor comparison remains valid with argument correction at most $9/b$. The slack $e_j-\eta_{j-1}=\tau/2$ and $\eta_j-e_j=7\tau/2$ therefore give the same local and surplus inequalities. The error per complete or partial time period is at most
$$
   E_j=2/N_{j-1},\qquad
 (1+\max(\varepsilon/8,2\tau))(1/N_{j-1}+1/b)+100/b<E_j .
$$
For $3\le j\le h-2$ we use [FourPeriods](../comparison/FourPeriods.md). Its drop condition at radius $\tau/2\ge2^{-24}$ holds with $c=2\cdot 2^{-27}/\tau$ by VelocityBounds, since $j-2\le4$. In particular
$$
                   4E_j=4\cdot2^{-65}<2^{-27}\tau/(8V),
                            \qquad 5E_j<\tau.
$$
For $j=h-1$ we only need $N_j E_j=2^{-23}$. This is less than $\tau$ in the two cases with $h=8$. At $h=7$ use the same drop bound as before for this last comparison too, since $j-2=4$. This proves the period assertion whenever needed, with error at most $1+2\tau$ at scales above two. Finally $E_h=2^{-41}=G/4$.

## 5. From signed comparisons to arbitrary powers

Here are the changes in Section 5 of EightScales. At levels $j\ge3$ the reference at $\Lambda-\varepsilon/4$ has velocity at least $G_s$ through local time $\varepsilon/16$. Its end height is at least $G_s\varepsilon/16$ by the positive integral in [LinearMargins, Section 2](../comparison/LinearMargins.md), integrating over distances from $\varepsilon/8$ to $\varepsilon/4$. Consequently concavity gives height at least $2G$ from time $\varepsilon/16$ through one. The comparison strip with gap at most $\tau$ has strict parameter slack, since
$$
      e_j+2\tau<5\varepsilon/8
       \qquad\text{and the actual cost is at most }\Lambda-7\varepsilon/8.
$$
This uses $q_{h-2}-1\le\Lambda$. The initial omitted time of at most $b^{-1/2}$ and $E_j$ sum to at most $G/2$, so each completed period of the initial climb gains at least $G$.

At level two the first quarter is protected by the digit count, and the comparison with the same initial reference uses a gap up to $\varepsilon/8$ in both period ranges. For the short case its height is at least $\varepsilon v/16$ in local time $v$ by [ThirdMargin, (8)](../comparison/ThirdMargin.md). For the long case the end height is at least $\varepsilon/(8+\varepsilon)>\varepsilon/9$ by the integral proof there. Up to time $1/4$ the velocity of this reference is at least $1/16$, since its argument is at most $1/6+1/4$ and (2) of FrequencyWeights applies. Thus its height stays above $\varepsilon/9$ from the first quarter onwards by concavity. These estimates dominate the loss $E_2+b^{-1/2}$ and also leave enough for the next period's initial loss.

For the protective strips at the preceding scale use the intermediate targets $(1-\xi_j)b^j$ with
$$
       \xi_2=\varepsilon/128,\qquad
       \xi_j=\varepsilon\big(1/10+(j-3)/128\big)\quad(3\le j\le h).
$$
The last target is still $b^h$ itself. The first strip width exceeds $2E_2+22/b$ and all the later widths exceed $2E_{j-1}+22/b$ for $j\ge4$. The normalized cost argument across each such strip is below
$$
          \Lambda-\varepsilon+\varepsilon/16+\xi_j+5\varepsilon/8
                                  +1/b<\Lambda-\varepsilon/8 .
$$
This gives gain on full periods by $G_s$ above the first scale. At the first scale use $f_0(\Lambda-\varepsilon/8)\ge\varepsilon/16$. Thus the two incomplete ends cannot permit the early fall. The remaining initial ascent uses $4/G$ periods as before.

The lower signed estimates at scale $h$ use $q_{h-2}-1-7\varepsilon/8$ as the largest normalized cost, and the upper estimates use $p_{h-2}+\varepsilon$ as the smallest. With slack $e_h+2\tau<5\varepsilon/8$ they give the required signs throughout and speed at least $G_s$ in magnitude in the respective first or last $\varepsilon/8$ of a period. The gain of the shortened first signed period after recovery is at least $G_s\varepsilon/16=2G$, just as in EightScales. Use $M=b^{h-1}$, $B=b^h$, $\rho=\varepsilon/32$. The higher-carry and floor bounds of [EffectiveTail](EffectiveTail.md) apply since $(100h+5)b<\rho B/4$, $8\rho^{-1}b^3+1<(\varepsilon/32)M$ and $\log_{10}(2(v+5))\le v/100$ for $v\ge700$. Thus the lower passage and the upper linear bound in Section 1 hold on all rotation orbits of the chosen cycle.

The weight implication of Section 1 now proves meeting on each nonzero label. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label and reduction modulo $m$ for necessity. This proves (1). $\square$

The [checks](verify_seven_or_eight.py) are independent of any list of phase cycles or of radices to classify. Only common constants, continuous widths and integer choices of period lengths are checked.
