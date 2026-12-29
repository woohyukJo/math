# One lower-strip crossing suffices for the initial ascent

**Status.** Hand proof candidate with [rational checks](verify_one_crossing.py). This argument extends [ClockComparison](ClockComparison.md) to the next interval of radices. It uses the time-seam estimate of [SeamVariation](../comparison/SeamVariation.md) and the same frequency sums already checked for ClockComparison. No new list of individual bases or phase cycles is needed.

**Theorem.** For every integer $b\ge2^{27}$, write $D=b-1=2^\alpha m$ with $m$ odd. For fixed $e\in\mathbb Z_{\ge0}$ use $T_e(x)=x+s_b(x)+e$ at $x\ge0$, $x+e>0$. Then
$$
             \boxed{\quad
 T_e^i(x)=T_e^j(y)\text{ for some }i,j\ge0
       \quad\Longleftrightarrow\quad
 x+e\equiv 2^l(y+e)\pmod m\text{ for some }l\ge0 .
                    \quad}                                        \tag{1}
$$

Use ClockComparison at $b\ge2^{28}$. Below, $B_0=2^{27}\le b<2^{28}$. Fix a nonzero label and the stable lift of its negative. Retain $\alpha_i,\ell,P=b/\ell,\lambda,f_0,c,g_*,C,d_-,d_+$ of Section 1 there. For $N$ of CircularReturns we have $N\le3\cdot28^2$. As before $C=1-d_-$, $c\ge2-d_+$ once the common early passage and upper peak bound are proved. Use [DelayedWidth](DelayedWidth.md) with weight $\exp(-u/b)$. The tests are
$$
         1+2^{28}/u<\exp(u(g_*-C)/b),\qquad
             \frac{u(C-c+N+3)}b\le\sigma .                          \tag{2}
$$
Use $\sigma=0.89$ for $10^6u\le B_0$ and $\sigma=0.86$ otherwise, when $10^5u\le B_0$. All choices have $u\ge18$. The certificate uses the exponential series through degree 80 for a lower bound.

## 1. One hit and a positive remainder

First consider the direct profiles of [DigitProfile](../comparison/DigitProfile.md) for the unaveraged field $f_0$. Use an unwrapped return $Y_J$ with cost $a_J>-0.11$ and a launch $Z_J$ at $a_J-r$. Take $J\ge3$ and $R=b^{J-1}$. The following bound applies whenever the construction of the profile is valid:
$$
           Y_J(t)>0.02/R\qquad (0.96\le t\le1-2/R).                \tag{3}
$$

Indeed every binary run in the stable phase word has length below $n=\lceil\log_2 D\rceil\le28$ by [BinaryWidth](../comparison/BinaryWidth.md). The occurrence frequency of $01$ is at least $1/(2n)$, by pairing each zero run with the following one run. At an argument strictly above $3/4$ we have $f_{0,-}\le-1/(2n)$. The high phases already cancel the mean of $\alpha_i$, equal to the frequency of ones. Every $01$ gives another fraction strictly between $1/4$ and $1/2$, hence another floor.

When $0<Y_J(t)\le0.02/R$ and $t\ge0.96$, the spatial sum is at most $0.02b/D$ while the clock sum is at least $t$. Thus the argument exceeds $3/4$ and the height decreases at speed at least $1/(2n)$. A zero reached in this range cannot be left upwards by the same bound just above zero. It cannot persist to the endpoint either. On the last open time cell the clock sum tends to $J$ while the spatial left sum at zero is $J-1$, forcing strictly negative upper velocity on a terminal interval. Since $Y_J\ge0$ and $0.02\cdot2n<2$, this proves (3).

In the last positive test of DigitProfile, (6), use just **one** hit at time $l/b<0.01$. Then the translation in (7) there gives
$$
                Z_J(t)\ge1/b+Y_J(t-l/b),\qquad l/b\le t\le1 .
$$
Indeed the shift is an integer number of smaller periods and the argument comparison remains strict. The launch is at most $t$ by the straight upper line. Hence $Z_J(t)>1/b+0.02/R$ throughout $0.98\le t\le1$, including the endpoint by continuity and (3), since $l\ge1$.

This replaces the two-strip assertion of [ShortProfiles](ShortProfiles.md) whenever the adverse error in top units is less than $0.02/R$. It holds after the signed initial time loss $w_J+4/b<0.01$ and in each ordinary period after translating by $i/b$. The unwrapped profiles are used up to the actual hit. The comparison can start at each new period with the full height $i/b$. In the last one the target is reached strictly before the deadline. The proof also gives the endpoint bound $1/b$ at every smaller launch with at least two fractional parts, sufficient for the prefix minimum argument in DigitProfile, (13). Thus the tests at all preceding levels can use one hit too.

## 2. The fast estimate and the short-cycle margin

The last two options of [DriftPenalty](../comparison/DriftPenalty.md) still hold. The proof uses $M+1<2^{34}$ and a mass loss bounded by $(B_*+36)/b$, with $B_*$ the expected absolute shift there. All numerical comparisons remain valid at $B_0$. For $\lambda\ge0.45$ we also have $g_*/b>\lambda-0.032$. Use the triangular law with length $\lfloor b/65\rfloor$ and $\mu=\lambda-0.026$. Its total time charge in (2) of that note is controlled by
$$
       0.001+2.5\cdot66/\sqrt b+(1.002/65)\cdot0.576+
                           (1.002/65)^2<0.026 ,
$$
and its spatial loss is below $0.006$.

Let $p_1,q_1,d_1$ first refer to $Rf_0$, the first rotation of the original field. Write $\omega_0=\lambda+q_1-1$. We have
$$
       \omega_0\ge\min(d_1,0.06),\qquad
       \omega_0\ge
       \begin{cases}
            0.038 & P\le5500,\\
            0.030 & P\le16384 .
       \end{cases}                                                  \tag{4}
$$
Use the proof of [TransportComparison, Section 1](TransportComparison.md). At a minimizing representative $z\le1/2$ it gives $\omega_0\ge d_1$. At $z>1/2$ write $\epsilon=1-z$, $k=\lceil\log_2(1+1/\epsilon)\rceil$. For $k\ge7$ it also gives $\omega_0\ge d_1$. For $k\le4$ use $\lambda\ge1/6$ and $1-q_1<0.102$ by ClockComparison. For $k=6$ use $1/6-1/31-1/14>0.06$ in BinaryWidth. For $k=5$ and $\epsilon\le1/20$ use $1/5-1/20-1/12>0.06$. Otherwise $\lambda+\epsilon\ge1/4$ by the pairing of gaps of length five with their successors in [RelativeWidth, Section 1](../comparison/RelativeWidth.md). This gives $1/4-1/15-1/10>0.06$.

For the second assertion in (4) use the three-state word count from [LayeredComparison, Section 2](LayeredComparison.md) with words of length 28, numbering at least $B_0/P$ on the cycle. At the two upper endpoints use weights $1/12,1/15$ to bound the proportion of the last two zeros before a one below by $0.072,0.057$, respectively. Their contributions give the required margins when $z\le1/2$. For $z>1/2$ use the estimates just proved through $k=6$, the bound $1/24$ of BinaryWidth for $k=7,8$ and the weight on individual zeros $1/8$ for $k\ge9$. In the latter case the proportion of zeros exceeds $0.09$ and the margin is at least $0.09/2-1/255$.

The following upper errors $\delta$ for $|f_0(x)-(1/2-x)|$ follow by [CenteredAverage, (3)](../comparison/CenteredAverage.md) with the displayed smoothing parameters $h$. Use also the two checks in [SeamVariation](../comparison/verify_seam_variation.py) and [this note](verify_one_crossing.py).
$$
\begin{array}{r|rrrrrrrr}
 P\le&16&32&64&192&320&448&640&768\\
 10^3\delta&11&17&27&55&75&93&116&130\\
 h&80&52&34&16&12&9&7&6\\\hline
 P\le&1024&1500&2000&3000&3700\\
 10^3\delta&155&195&232&294&330\\
 h&6&4&3&3&2
\end{array}                                                         \tag{5}
$$

## 3. Direct comparison for $P\ge640$

The following margins are lower bounds for $\omega_0$. In the first six rows use $0.398-\delta$ by ClockComparison, (6). In the rest use (4) or $1/(2n)$ from BinaryWidth.
$$
\begin{array}{r|rrr}
 P\ \text{and condition}&J&\text{margin}&u\\\hline
 [640,768)&6&0.268&62\\
 [768,1024)&6&0.243&68\\
 [1024,1500)&6&0.203&80\\
 [1500,2000)&6&0.166&97\\
 [2000,3000)&6&0.104&151\\
 [3000,3700)&6&0.068&228\\
 [3700,5500),\ d_1\le0.06&5&0.038&385\\
 [5500,16384),\ d_1\le0.06&5&0.030&490\\
 [16384,\infty),\ d_1\le0.06&5&1/56&790\\
 [3700,\infty),\ d_1>0.06&6&0.060&260
\end{array}
$$
Use Section 5 of ClockComparison with these changes. For a row beginning at $P_0$ take
$$
 \begin{split}
     r&=\max(0.70/P_0+0.00001,r_J),\quad
             r_5=0.00019,\quad r_6=0.00077,\\
     \eta&=(0.9+J/2)/P_0+600/B_0 .
 \end{split}
$$
Use initial width $13/72$ for $J=6$ and $0.06$ for $J=5$. The one-hit tests of Section 1 are checked at $r-2/D$, with $l/b<0.01$. We have $J(r+2621/B_0)<\omega_0$ and $a_J-w_J>-0.11$. The profile error $g=1/(4P_0)+3/P_0^2+433/B_0$ satisfies $g<0.001$ and $g<(r-2/D)/(2+r-2/D)$. The speed bound for the argument is $(J+1.2)b/D$, from the same slope calculation of OrbitComparison, Section 2, so the centered list comparison fits $\eta$ at both values of $J$.

For the first lowest period take $\beta=r+1.42/P_0<0.004$. Use the centered list estimate of [SlidingAverage, (1)](../comparison/SlidingAverage.md) with argument speed $2.2$. Thus the argument charge is $1.1/P_0+10/b$ and the vertical error is covered by $E_2=1/(4P_0)+3/P_0^2+200/B_0$. The positive reference at $p_1-\beta$ has gain at least $\beta/(2+\beta)$ with the corresponding proportional lower bound on an initial segment. The certificate verifies $E_2<\beta/(4(2+\beta))$ and $\beta-r+1.1/P_0+2E_2+100/B_0<\eta$. This and the exact count through the first quarter give protection as in LayeredComparison. Section 1 gives the remaining gain, including after a signed start. All other comparisons use the same periods and the costs of ShortProfiles.

In (2) take the bounds of ClockComparison, Section 5 at $t=28$ and $B_0$ here, with fast loss $0.80/P_0+64/B_0$. Thus all the direct rows satisfy the two tests.

## 4. Selecting a velocity on the remaining range

Write $f$ for the centered field of SeamVariation if $P<192$, and $f_0$ otherwise. Put $G=Rf$. We need a common velocity $F$ giving (2) of ClockMatching on $|A|\le4.25$ with cost allowance $\eta_2$ and displacement allowance $C_0$. The following table gives the values, together with the angular locations $e_c,e_g$ of [ReturnSeparation, Section 3](../comparison/ReturnSeparation.md). All entries other than $P,C_0,u$ are in millionths.
$$
\begin{array}{r|rrrrr}
 P&10^6\eta_2&C_0&10^6e_c&10^6e_g&u\\\hline
 [1,16)&10930&1.01&0&0&35.5\\
 [16,32)&10770&1.01&0&0&36.3\\
 [32,64)&10500&1.01&0&0&36.9\\
 [64,192)&8200&1.02&2600&2600&42\\
 [192,320)&5000&1.02&4200&12200&46\\
 [320,448)&4200&1.02&1400&6200&50\\
 [448,640)&4200&1.02&0&3500&57
\end{array}                                                         \tag{6}
$$
In the first three rows use $F=G$ by SeamVariation. In the last four apply the proof of ClockMatching, (3)–(5), with **the displayed** $\eta_2,C_0$. Indeed $\eta_2\ge1/(2P)+20/b$, $C_0\ge1+1/P+500/b$. Thus the equal-length comparison and the subdivision of unequal intervals give its two bounds $B_+(A)\le B_-(A)$ on the velocity.

Here is the additional location argument. If the comparison with $G$ holds at $x=A\pm e'$ with cost tolerance at most $\eta_2+e'$ and displacement allowance at most $C_0$, then
$$
                  B_+(A)\le G_-(A-e'),\qquad
                  B_-(A)\ge G(A+e').
$$
This follows by nesting the feasible sets of the two rules. Thus taking the median with $G(A)$ and then right limits gives the required location. For $64\le P<192$ use SeamVariation at both shifted arguments, since $0.01077<0.0082+0.0026$. For $192\le P<640$ use the centered full-period calculation of ClockMatching with its cost $H/(2P)+1/(4P)+3/P^2+600/b$. Through $|A|\le1.27$ use $H=2.9$ and $e'=e_c$, and through $|A|\le4.26$ use $H=6$ and $e'=e_g$. Those bounds on the speed hold by $H\ge|x+1/2|+1+\delta$. The checks use the lower period endpoint on each row. Extend the velocity beyond the required range as in ClockMatching. This establishes both location estimates without an assumption on the distribution of the starting rotation.

## 5. Return and initial protection

We detail the parameter checks for applying the four-digit argument of ReturnSeparation and [LayeredProfile](../comparison/LayeredProfile.md). Write $p_1,q_1,p_2$ for the sign data of $G,RG$ and use bars for the corresponding data of $F,RF$. The table gives upper errors on $f$, bounds $l<d_1<w$, separation $p_1-p_2>X$, an upper seed $d$ on $\bar d_2$, the intercept $M$ of the velocity majorant $M+x$ and an upper bound on $w_4$. The last column is in millionths.
$$
\begin{array}{r|rrrrrrr}
 P_{\min}&\delta&l&w&X&d&M&10^6 w_4\\\hline
 1&.027&.103&.144&.020&.038&.59&200\\
 64&.055&.085&.167&.016&.049&.65&400\\
 192&.075&.072&.183&.013&.060&.72&750\\
 320&.093&.062&.199&.011&.061&.75&800\\
 448&.116&.049&.219&.008&.069&.78&1100
\end{array}                                                        \tag{7}
$$
The logarithmic expansion comparison of ReturnSeparation, Section 1, is valid through $\delta=0.116$ here. Indeed $p_1+0.1<1/2-\delta$, $q_1+0.1<1.5-\delta$, and all reciprocal denominators used there are positive. The same 100-rectangle calculation gives the listed $X$. By (6) we have $p_1-\bar p_2\ge0.008$. The seeds use $(w+2e_c)(1+2\delta+2e_g)/4$. The geometric estimates use $1/2-\delta-e_g$ and $1/2+\delta+e_g$. In particular $M>0.531408+2\delta+e_c+e_g$. The returned costs stay above $-0.11$ and below $0.149$.

For the first row of (7), the positive sign bound is $1/5$ at radius $0.018$, and the negative one is $1/5$ at radius $0.05$. In fact the expansion factor of ReturnSeparation gives a hit in five full periods from an integer at a time seam on the positive side. The next integer cannot be lost. Repeat at each fifth seam and use the finite displacement bounds and strict slack in the expansion test. On the negative side use one preparatory period and four gain periods from the upper integer, then repeat by protection from upward crossing. This way of counting avoids two partial periods in the velocity bound. Consequently $F\ge1/5$ through $\bar p_2+0.00090$ and the drop across $1+\theta$ is at least $1/5$ for $\theta>0$, using $l/2>0.05$ and the same-sign argument there. For the other rows $X-2e_c-0.00090>0.003$ and $l/2-e_c>0.02$. Use nine and eight gain periods respectively with the two usual extra periods. Thus the initial bound is $1/11$ and the drop is at least $1/10$ there.

Use $(k,L,h,r,\eta-\eta_2)$ equal to
$$
 \begin{cases}
    (5,5,0.00052,0.00047,0.00104)&P<64,\\
    (10,11,0.00065,0.00090,0.00142)&64\le P<640 .
 \end{cases}
$$
Here $k$ is the reciprocal drop, $L$ the reciprocal positive bound. At the first level use gain $\min(x,1/2)/L$. The usual two-hit tests at $r-2/D$ suffice throughout the four-digit argument. Use
$$
     R_*=\frac{(C_0+0.001)5.2/h+800}{b},\qquad
                \rho=kR_*,\qquad g=R_*+1221/b .
$$
Indeed the two speeds are bounded by $5.17$ using $0.149$ and $e_g\le0.0122$ in the argument bounds, including the unit line on the signed part. Hence $5.2$ bounds the argument speed within a group. On a piece of the comparison in LayeredProfile, Section 3, there are at most seven changes of the integer height floor, since the variation is at most $5.17$ and there are at most two monotone parts. At most 18 blocks are omitted at floor changes or ends, each costing below $18/b$ by the integer speed bound eleven and the reference speed bound. The additional charge for at most 19 runs is $19C_0/b$. Thus $400/b$ per piece suffices, giving the stated rate and fixed allowance by the $2T+3$ count there.

The checks give $g<(r-2/D)/L$, $g<0.00090/L$, $h+(b/D)(g+\rho)+1/b<\eta-\eta_2$ and $\rho+0.00090+1/b<0.002$. This proves the gap estimate and the positive launch bound after that initial time by ReturnSeparation, Section 4. The two-hit gain after the first tenth of a period is unchanged.

For the initial protection use LayeredProfile, Section 4. Take the inverse-time path at $p_1-\beta$. For $P<192$ take $\beta=0.0065$, angular allowance $0.00312$ and error $45/\sqrt b+80/b$ by SeamVariation. The argument speed is at most $1.8$ and its variation at most $1.12$ by (5). Otherwise take $\beta=0.004$, angular allowance $1.1/192+10/b$ and error $1/(4\cdot192)+3/192^2+280/b$ by SlidingAverage. These costs including $\beta$ and $6000/b$ are below $\eta_2+0.008$ in both cases. The difference of reciprocal integrands on the added segment is at least $0.70$ and $0.65$, respectively, by $f(p_1)\ge0.30$ and $f(p_1)\ge0.18$ in the two ranges. This leaves more than $0.0003$ in height at the end after the error. The initial speed through time $0.15$ is at least $0.03$, also sufficient by concavity and the first-quarter count. Reach $0.94b^2$ within 4000 periods. Protect on the strip between $0.84b^2$ and $0.94b^2$ through time $0.002$ in the next units. Here the argument is at most $0.16+1-0.84$ before the small step allowance. The fixed-translate bound is at least $0.384-0.35-2.5/128>0$, using triangular length $\lceil128\sqrt b\rceil$ and removing the weights at cost below $0.004$.

Apply Section 3 of ClockComparison with the same costs $d_-,d_+$ using these $r,\eta,w_4$. The two-hit gain covers the omitted time even after the signed restart. In both profile comparisons the large-entry inequalities $16b^3+1<4b^4$ and $705b<b^5/4$ hold. The cutoff $I\le40$ and the upper, reverse and arbitrary-floor arguments of LayeredComparison are unchanged. The checks retain $C\le\lceil b/3\rceil$ and $d_+/b<0.174$.

For (2) take $\gamma=0.032$ in the first two rows of (6), $0.60/P_0+64/B_0$ through the row beginning at 320, and $0.80/P_0+64/B_0$ on the last row. Use
$$
 \begin{split}
 (g_*-C)/b&>0.5163-2\delta-e_c-\gamma-\eta-4r-(4\cdot2621+30)/B_0,\\
 U/b&\le w_4+r+2\eta+(30+3\cdot28^2)/B_0 ,
 \end{split}
$$
where $U=C-c+N+3$, $P_0$ is the lower endpoint and $\delta$ uses (5) at the upper endpoint. The seven rows give $uU/b\le0.882372$ and use $\sigma=0.89$. Together with Section 3 this verifies all requirements of DelayedWidth on every nonzero label. The zero label follows from [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Necessity follows by reducing $T_e(x)+e$ modulo $m$. This proves (1). $\square$
