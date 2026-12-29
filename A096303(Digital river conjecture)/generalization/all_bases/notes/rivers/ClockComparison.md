# The meeting criterion from base $2^{28}$

**Status.** Hand proof candidate with interval calculations. The argument below has not been formalized in Lean. The phase periods and coefficients range over intervals. The finite calculations do not enumerate the labels at each radix.

**Theorem.** Let $b\ge2^{28}$ be an integer and write $b-1=D=2^\alpha m$ with $m$ odd. Fix an integer $e\ge0$, and put $T_e(x)=x+s_b(x)+e$ on the nonnegative integers with $x+e>0$. For any two allowed starts,
$$
 \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
       \qquad}                                                      \tag{1}
$$
The [previous result from $2^{30}$](LayeredComparison.md) leaves the interval $2^{28}\le b<2^{30}$. We work in that interval. The new width criterion counts consecutive spatial crossings within a single clock cell. At medium periods we align the actual phase orders of two comparisons, and at long periods we use a shorter range of spatial frequencies.

## 1. Common notation and tests

Take any nonzero label. As in LayeredComparison use the stable lift of its negative, the phase fractions $\alpha_i$, their period $\ell$, $P=b/\ell$ and
$$
    \lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\},\qquad
    f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor).
$$
Use the same exact finite-peak thresholds $c_i$, first fast coefficients $g_i$, minima $c,g_*$ and common early exit coefficient $C=1-d_-$. As before, $d_-$ is the integer cost of the lower comparison, and $d_+$ is the cost for the linear peak bound, giving $c_i\ge2-d_+$. We have $C\le\lceil b/3\rceil$ and $d_+/b<0.174$, so $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i g_i-c<0.68 b$.

Use [DelayedWidth](DelayedWidth.md), writing its logarithmic weight parameter as $u/b$. Put $B_0=2^{28}$, $b<2^t$ and $U=C-c+N+3$ with $N\le3t^2$ by [CircularReturns](CircularReturns.md). The [rational checks](verify_clock_comparison.py) prove
$$
        1+2^t/u<\exp(u(g_*-C)/b),\qquad uU/b\le\sigma,\quad u\ge18   \tag{2}
$$
at weights $e^{-u/b}$. This suffices since the digit weight sum is at most $1+b/u$. Use $\sigma=0.90,0.89,0.86$ when $u/b$ is at most $1/4000000,1/1000000,1/100000$, respectively. The certificate chooses a valid row using the lower endpoint of the radix interval. The largest upper bound on $uU/b$ among the 27 tests, rounded up to a millionth, is $0.885170$.

Throughout let $\delta$ bound $|f_0(z)-(1/2-z)|$. We use [CenteredAverage, (3)](../comparison/CenteredAverage.md) with $\sqrt b\ge16384$. The [mean and frequency checks](../comparison/verify_clock_average.py) give the following values, including the smoothing parameter $h$ in that formula.
$$
\begin{array}{r|rrrrrrr}
 P\le&32&64&128&192&256&320&384\\
 10^3\delta&14&22&34&44&53&60&68\\
 h&68&43&27&21&17&15&13\\\hline
 P\le&448&512&576&640&768&896&1024\\
 10^3\delta&75&81&87&93&105&115&125\\
 h&12&11&10&9&8&7&7\\\hline
 P\le&1200&1500&2000&3000&4000&4750&5500\\
 10^3\delta&138&158&188&239&284&314&338\\
 h&6&5&4&3&3&2&2
\end{array}                                                         \tag{3}
$$
In particular $\lambda\ge1/2-\delta$. We use the fast bounds of [DriftPenalty](../comparison/DriftPenalty.md) at the applicable endpoints.

## 2. The two comparisons at order two

Here $P<640$. For all $|A|\le4.25$ we require the two bounds (4) of [TransportCost](../comparison/TransportCost.md) at order two with displacement allowance $1.01$ and a single velocity field $F$. It will be the input to the four remaining digits.

**Long periods, $P<192$.** Use the centered field $f$ of CenteredAverage with $K=104$ and take $F=Rf$. The proof of [FrequencyGrid](../comparison/FrequencyGrid.md) applies without change in the ranges of spacing and slope. All uses of the base bound there require only the upper bound $2^{34}$ on the modulus and the existence of the stable phase. The spatial coefficients change. Use Taylor degree $168$ for the sine quotient with remainder $y^{170}/171!$, and bounds $W=1.74$, $L=7.3$ for the two moments. The two tails for spatial frequencies above 4096 cost at most $0.10,0.26$. The same interval calculation gives the following pairs, first at $|u'|/c'\le5/4$ and then at $|u'|/c'\le3/2$, with $u',c'$ denoting slope and cutoff. The final column is the charge in (1) of CenteredAverage.
$$
\begin{array}{r|rr|rr|r}
 P_{\min}& A_1&A_2&A_1&A_2&\text{charge}\\\hline
 1&12.0&33.4&12.6&33.7&114\\
 32&11.3&31.1&11.7&31.8&109\\
 64&10.6&29.2&11.1&29.9&105\\
 128&9.6&26.4&10.2&27.3&100
\end{array}                                                         \tag{4}
$$
For completeness, the centered time length is at least 2048. The time multiplier cutoff $b/(2\lfloor\sqrt b/8\rfloor)$ is below 525000, and
$$
                   2W/2048+(33W+1.5L)/\pi+0.1<22 .
$$
Use 22 in place of 25.4 in (6) there. The tail, derivative and endpoint inequalities still fit the same $0.01$ and $0.1$ allowances at $B_0$. The same cost subdivisions give (4) with the upper endpoint discrepancy of each interval in (3). Thus the tolerance is $1/(\pi K)+\text{charge}/\sqrt b+100/b$. For the initial inverse-time reference take $c'=1.5$ and the first pair of (4), giving angular allowance $0.00311$ and error $45/\sqrt b$ for $|z'|\le1.8$, $\operatorname{Var}(z')\le1.12$. Run `python -B verify_clock_average.py --grid --jobs 14` in the comparison directory to include the [integer lattice summation](../comparison/frequency_grid.c) in the checks.

**Intermediate periods, $192\le P<640$.** Use [ClockMatching](../comparison/ClockMatching.md) with the actual phase list and $f=f_0$. Its field $F$ gives the two required estimates at tolerance $1/(2P)+20/b<0.0054$, with allowance $1+1/P+500/b<1.01$. This field is between translates of $Rf_0$ through $2.8/P+1000/b$, or $e_c=1.3/P+1000/b$ on $|A|\le1.26$. This is enough to control the first two return costs. Take $e_c=0$ on the long periods.

## 3. Four higher digits

Take the following parameters in [ReturnSeparation](../comparison/ReturnSeparation.md). The two pairs in each row give $10^6\eta_2,u$ for $2^{28}\le b<2^{29}$ and $2^{29}\le b<2^{30}$ respectively, with $t=29,30$ in (2).
$$
\begin{array}{r|rr|rr}
 P & 10^6\eta_2 & u &10^6\eta_2 &u\\\hline
 [1,32) &10050&37&8100&39\\
 [32,64)&9730&38&8100&39\\
 [64,128)&9500&39&8100&41\\
 [128,192)&9180&41&8100&43\\
 [192,320)&5400&45&5400&47\\
 [320,512)&5400&51&5400&53\\
 [512,640)&5400&54&5400&56
\end{array}                                                         \tag{5}
$$
The tolerances cover Section 2. In the first four rows use the first case of ReturnSeparation, (5), with $\delta\le0.044$. In the last three use its next three cases. Put $r=0.00071$ and $\eta=\eta_2+0.00108$. For the cost $A_0$ and width $w_4$ of (8) there choose
$$
       d_-=\lfloor b(A_0-w_4-r-\eta)-16\rfloor,\qquad
       d_+=\lceil b(A_0+\eta)+8\rceil .
$$

We give the application to the integer path to clarify the role of the chosen field. Use [LayeredProfile, (6)](../comparison/LayeredProfile.md) on groups of whole blocks of $b$ inputs to compare with the first rotation velocity in the long case, or the common velocity of ClockMatching in the intermediate case. The time shift and the gap estimate use the drop in ReturnSeparation, (7), and all group arguments stay in $[-4.25,4.25]$. In the coordinates of LayeredProfile the adverse gap is below $0.000064$ and the shift is below $0.0005$. Section 4 of ReturnSeparation gives protection from the initial count through local time $0.002$, which includes the beginning of the positive bound in (8) there after the shift.

Now use the upper, reversed and signed references in Section 5 of LayeredComparison with $B=b^6$ and $M=b^5$. The returning height is at most $w_4<0.001$. The periodic upper and reversed heights are translated by $1/b$ and $1-w_4-1/b$, respectively. They apply across arbitrarily many periods, in particular with fresh heights at most $B/(4b)$ in the original coordinates. The reverse bound at a period end is $(w_4+1/b+g/b^3)B$ for the deficit plus one, with $g<0.000064$. The ordinary launch and the signed launch preceded by the unit line of length $w_4+4/b$ both give end height at least $(2/b-g/b^3)B$. This uses the two-hit bound in ReturnSeparation, (8), and the line at argument $A_0-r-1<-0.8$. The next periods use the same translations by $i/b$ to absorb prefix $i$. The initial reserve $1/b-g/b^3$ exceeds the cost in height of the omitted time, at most $11\cdot0.0005/b^3$. Thus the target is hit strictly before the end of the last period. For the higher-order inductions the bounds $16b^3+1<4b^4$ and $705b<b^5/4$ suffice, with the same digit estimates as in LayeredComparison. This proves the two integer assertions in Section 1.

For a row beginning at $P_0$ let $\gamma=0.026$ on the first row and $\gamma=0.60/P_0+64/B_0$ elsewhere. By (3), DriftPenalty gives $g_*/b>\lambda-\gamma$. Put $w=0.00035$ on the first four rows and $0.001$ on the others. The bounds used in (2) are
$$
 \begin{split}
   (g_*-C)/b&>0.5163-2\delta-e_c-\gamma-\eta-4r-(4\cdot2621+30)/B_0,\\
       U/b&\le w+r+2\eta+(30+3t^2)/B_0 .
 \end{split}
$$
Here $e_c$ is bounded using $P_0,B_0$ and $\delta$ in the weight check uses the actual upper endpoint in (3), also in the first four rows.

## 4. A stronger lower margin for the direct profile

For $P\ge640$ we will use $f_0$ itself as the input of [DigitProfile](../comparison/DigitProfile.md). Write $p_1,q_1,d_1$ for the first rotation thresholds and width of this field. We claim
$$
   1-q_1<0.102,\qquad
   \lambda+q_1-1\ge
     \begin{cases}
          0.035 & P\le8192,\\
          0.030 & P\le16384 .
     \end{cases}                                                   \tag{6}
$$
In addition, at $P\le8192$ and $d_1>0.05$ the margin is at least $0.05$.

For the first bound put $H=\frac12\operatorname{avg}\|\alpha_i\|$ and $\theta=p_1$, $J=H/(1+2H)$. Use [EightRotations, Section 1](../comparison/EightRotations.md), giving $H\le1/6$, $1-q_1\le J-\theta/2$ and $d_1\le J+\theta/2$. On $[\theta,1/2]$ the integral of $f_0$ is at least $H-\theta$, since $\theta\ge0$ and $f_0\le1$ on $[0,\theta]$. If $\theta<5H^2/3$, this is positive. Then $f_0/(1-f_0)\ge f_0+f_0^2$ on that interval and Cauchy–Schwarz gives
$$
           d_1\ge H-\theta+2(H-\theta)^2 .
$$
It follows that $3\theta/2\ge H-J+2(H-\theta)^2\ge(3/2+2(1-5/18)^2)H^2>5H^2/2$, a contradiction. Hence $\theta\ge5H^2/3$ and
$$
             1-q_1\le J-5H^2/6\le1/8-5/216<0.102
$$
by monotonicity up to $1/6$.

For the word argument of LayeredComparison, Section 2 take $n=\lceil\log_2 D\rceil$ between 28 and 30 and weight $1/13$ in its three-state sum. For $P\le2^l$, $l=13,14$, the word count is above $2^{n-1-l}$. Thus the proportion of the last two zeros before ones is above $0.066,0.057$ respectively by the certificate. At a minimizing representative $z\le1/2$ these lower bounds on $\lambda$ give the stated margins by $\lambda-\lambda/(2+2\lambda)$ when $\lambda<1/4$. Here also the margin is at least $d_1$ by [TransportComparison, Section 1](TransportComparison.md).

At $z>1/2$ use $\epsilon=1-z$ and the gap parameter $k=\lceil\log_2(1+1/\epsilon)\rceil$ from BinaryWidth. For $k\le4$, $\lambda\ge1/6$ so use the new bound on $1-q_1$. For $5\le k\le8$ the estimate there gives
$$
       \lambda+q_1-1>
              1/k-1/(2^{k-1}-1)-1/(2(k+1))\ge0.05 .
$$
For $k\ge9$ the number $v=\lambda+\epsilon$ is at least the proportion of all zeros and is at least $2H$. When $P\le8192$ use the weight $1/8$ on zeros to see that their proportion exceeds $0.11$. Thus the margin exceeds $0.11/2-1/255>0.05$. For $8192<P\le16384$ the proportion of zeros is at least the proportion counted by the three-state sum. For this case use the stronger $0.09$ bound on all zeros by the same weight $1/8$ with the smaller word count. This gives $0.09/2-1/255>0.03$. This proves (6).

## 5. Direct profiles and conclusion

Take $t=30$ and use the following lower bounds $\omega_0$ on $\lambda+q_1-1$. Use $J$ digits and the indicated exponent $u$.
$$
\begin{array}{l|rrr}
 P\ \text{and condition}&J&\omega_0&u\\\hline
 [640,768)&6&0.293&61\\
 [768,1024)&6&0.273&67\\
 [1024,1500)&6&0.240&75\\
 [1500,2000)&6&0.210&84\\
 [2000,3000)&6&0.159&110\\
 [3000,4000)&6&0.114&150\\
 [4000,4750)&6&0.084&205\\
 [4750,5500)&6&0.060&285\\
 [5500,8192),\ d_1\le0.05&5&0.035&450\\
 [8192,16384),\ d_1\le0.05&5&0.030&520\\
 [16384,\infty),\ d_1\le0.05&5&1/60&920\\
 [5500,8192),\ d_1>0.05&6&0.050&337\\
 [8192,\infty),\ d_1>0.05&6&0.041&412
\end{array}                                                        \tag{7}
$$
The first eight rows use $0.398-\delta$ by (3) and (6). The others follow from (6) and the two bounds $1/(2t)$ and $\min(d_1,1/24)$ of TransportComparison, Section 1.

Use LayeredComparison, Section 3 and its costs from ShortProfiles. At the lower endpoint $P_0$ use
$$
 r=\max(0.9/P_0+0.00002,r_J),\qquad r_5=0.00017,\quad r_6=0.00070,
                       \qquad \eta=4.06/P_0+600/B_0.
$$
Start the descent bound at $0.05$ for $J=5$ and $13/72$ for $J=6$. The two-hit tests at $r-2/D$ and the lower cost test $J(r+2621/B_0)<\omega_0$ hold on every row. The new bound on $1-q_1$ gives $a_J-w_J>-0.11$. The same full-profile error $g=1/(4P_0)+3/P_0^2+433/B_0$ satisfies $g<0.001$ and $g<(r-2/D)/(2+r-2/D)$. The argument allowance including this error fits in $\eta$ as in LayeredComparison.

On the first row take $\beta=r+0.95/P_0$ for the initial lowest period. By (3) its inverse-time reference has speed at least $0.395-1/6-1/5>0.025$ through time $1/5$. The end gain is at least $\beta/(2+\beta)$. By concavity the height from the first quarter on therefore exceeds $2(1/(4P_0)+200/B_0)+100/B_0$. With $2.17/P_0$ for the argument variation this suffices for the same protection and launch. On all remaining rows use $\beta=r+1.3/P_0$ and the initial test of LayeredComparison, Section 3. The cost, high-carry and upper-floor inequalities hold with these parameters as checked in the certificate. Thus both integer assertions follow also on (7).

Use DriftPenalty with $\gamma=0.80/P_0+64/B_0$ and the bounds
$$
 \begin{split}
    (g_*-C)/b&>\omega_0-J(r+2621/B_0)-\eta-0.80/P_0-100/B_0,\\
    U/b&\le w_J+r+2\eta+(30+3t^2)/B_0 .
 \end{split}
$$
This completes (2) and the application of DelayedWidth. For the zero label apply [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Necessity follows by reduction of $T_e(x)+e$ modulo $m$, proving (1). $\square$
