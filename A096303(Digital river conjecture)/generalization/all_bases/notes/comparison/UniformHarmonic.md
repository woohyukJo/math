# The harmonic passage law without a lower bound on the cycle moment

Let $b$ tend to infinity through arbitrary integer radices with a **nonzero** stable cycle modulo $D=b-1$. Use any initial rotation. As in [HarmonicPassage](HarmonicPassage.md), take the upper limits in the digit height at the fixed base first. Write $P=b^h$, $Q=P/b$, $R=Q/b$, $L=\log b$ and
$$
        \beta=\Xi+\Lambda,\qquad K=\beta b/L,\qquad
        x=\frac{a-a_0+b\,y(0)/P}{K}.
$$
Here $a_0$ is the full-cycle ordered upper threshold and $C$ the raised coefficient. By [RelativeSpeedB](RelativeSpeedB.md) and [FasterMargin](FasterMargin.md),
$$
         b/L^3\ll K\le 2b/(3L),\qquad C-a_0=o(K).
$$

**Theorem.** For $a\ge C$, $0\le y(0)<P$, $x=O(1)$, let $T$ be the first hitting time of $P$ on the exact comparison
$$
                  y'=y+s_b(y)+a-s_b(t)
$$
with the phase and signed conventions of HarmonicPassage. Then uniformly in the cycle, for any fixed $\epsilon>0$,
$$
                 T/P=1+o(1)\quad(x\le1-\epsilon),\qquad
            T/(KQ)=\Phi(x)+o(1)\quad(x\ge1+\epsilon).              \tag{1}
$$
For $H_k=\sum_{i=1}^k1/i$ the function is $\Phi(x)=(1+H_k-x)/k$ on $[H_k,H_{k+1}]$ and equals one on $[0,1]$. The lower time bounds (3) of [HarmonicBound](HarmonicBound.md) hold under their original hypotheses on initial heights, phases and coefficient $a\ge a_0$, including $x=1$, now on every nonzero cycle.

The point is that the two endpoint errors can both be made small relative to $\beta$. An additive $o(1)$ error in $\Xi$ would be insufficient when the cycle concentrates near zero.

## 1. The lower time estimate

Fix $0<\eta<1/100$. In HarmonicBound use
$$
     K_-=(1-\eta)K,\quad
 B_0=\lfloor(1-\eta/2)\beta b\rfloor,\qquad
 B_1=\lfloor(1-\eta/4)\beta b\rfloor .
$$
We check the only use of a separation from the speed-$b$ endpoint. In (3) of RelativeSpeedB use $\eta/64$ for its parameter. Then $\omega'=(1-\eta/32+o(1))\beta$. For coefficients $a_0+j$ with $0\le j\le B_1$, the initial distance in [SpeedEnvelope, (9)](SpeedEnvelope.md) with this new origin satisfies
$$
                       D_*=\omega'-j/b\ge\eta\beta/8\gg_\eta L^{-2}.
$$
Thus its exponent $\lambda_0D_*/2$ is at least a positive multiple of $\eta L$, and $D_*$ itself costs at most a power of $L$. The exclusion of this first positive distance from zero proves $m(p')\ge b^\zeta$ through $B_1$ in (4) of HarmonicBound, for some fixed $\zeta>0$ depending on $\eta$. The distance being tested may depend on $b$ since the record limit is taken at fixed $b$.

The two-digit inequalities (5) there are unchanged. In the comparison to $r_{K_-}$ in its Section 2,
$$
                B_0/K_-=\frac{1-\eta/2}{1-\eta}L+o(1)
$$
gives $r_{K_-}(B_0-2K-2)=o(1)$ also now. The final stretch has length $B_1-B_0\gg_\eta b/L^2$, still much greater than $1+b^{1-\zeta}$, so the eight changes used to contradict equality remain available. Thus (6)–(7) there hold. For an initial fraction $\theta$ with $(a-a_0+b\theta)/K$ bounded, the number of omitted first grid levels is $O(K)=o(B_0)$. The same comparison through $B_0$ now bounds $T/Q$ below by
$$
                    (1-\eta)K\Phi((x+1/K)/(1-\eta))-1-o_h(1),
$$
using $b\theta$ in $x$. For $x\le1-\epsilon$ and $\eta<\epsilon/2$ the initial group parameter is below $K_-$, which excludes an unchanged transition throughout. This gives $T/P\ge1-o(1)$ and from a polynomial start the stronger $(b-2)Q-o_h(P)$ lower bound. Sending $\eta$ to zero gives the required lower estimates. The argument at every fixed height limit still concerns the full ordered upper rule.

## 2. A schedule uniform down to small $\beta$

For the faster direction use the schedule of HarmonicPassage with the following parameters in place of its (3):
$$
 \begin{gathered}
 K_+=\lceil(1+\eta)K\rceil,\qquad
 A=\lceil b(-\Lambda+L^{-5})\rceil,\qquad
 B=\lceil b(\Xi+\eta\beta/3)\rceil,\qquad W=B-A,\\
                        \sigma=L^{-3},\qquad J=\lceil L^8\rceil .
 \end{gathered}
$$
Here $\sigma$ replaces the slope correction denoted by $\rho$ there. We have
$$
 A-a_0=o(K),\qquad W/b=(1+\eta/3+o(1))\beta,\qquad W/b<0.7 .
$$
Choose $\zeta>0$ small enough that $(1-2\zeta)(1+\eta)>1+\eta/2$ and $\zeta<1/20$. The knots of that schedule satisfy $X_k=(1+O(\sigma L))K_+H_k$ and $Z_k=(1+O(\sigma L))K_+/k$ through $k=b$. Thus $X_{\lfloor b^{1-2\zeta}\rfloor}$ exceeds $W+2b^{1-\zeta}$, using $b^{1-\zeta}=o(\beta b)$. Through all the pieces needed the interpolated time is at least $b^\zeta$, since $b^{2\zeta}/L^3\gg b^\zeta+J$. The integer scheduling inequalities (5)–(6) of that note apply without any change. In particular the number of complete intervals inside a period is at most $1+W/(b^\zeta-1)$ and the residual parameter is in $[0,K_+)$.

For the bottom of the induction put
$$
 n=\lceil(\log L)^3\rceil,\qquad
 l_*=\lceil400+4n+20\log L\rceil,\qquad h_0=l_*+20 .
$$
Use the variable-order calculation of [RelativeFront, Section 1](../rivers/RelativeFront.md) with $\varepsilon=L^{-5}/4$, $\tau=\varepsilon^2$ and $G=b^{-\zeta/2}$ at $l_*$ and $h_0$. The margins there hold:
$$
 h_0^2\tau=o(\varepsilon),\quad 2^{-l_*}=o(\varepsilon),\quad
 (\tau/32)^{h_0+1}=\exp(-O((\log L)^4))\gg G,\quad
                  N_{h_0}=b^{1/4-o(1)} .
$$
The errors $10/N_{j-1}$ and $b^{-1/3}$ are $o(G\varepsilon)$, the ratios of adjacent $N_j$ obey the same bounds as in [ScaleError](ScaleError.md), and the smallest strip width in [ShrinkingMargin](ShrinkingMargin.md) is at least $\varepsilon/(32\cdot2^{h_0})=b^{-o(1)}$. Also $\lceil4/G\rceil<b^\zeta$, $Gb/2>\lceil4/G\rceil$, $(100l_*+5)b<\varepsilon b^{l_*}/128$ and the recovery time $O(\varepsilon^{-1}b^3)$ is below $b^{l_*-1-1/3}$. These are the requirements for the base ascent, the unit-speed lower test and its reverse estimate. Their coefficients have the required positive margin over $-\Lambda$ since they are at least $A$, with the permitted bounded integer costs in the initialization.

For $h>h_0$ the only other change to the induction of HarmonicPassage, Section 2, is the finish when the current parameter is at least $W$. The coefficient after adjusting the starting clock is at least $B-31$, so we may apply (2) of RelativeSpeedB at margin $\eta/10$ for the spatial order $h-1$. The simple target $(b-i)Q$ is reached within $(b-i)R+b^{n+2}$ more clocks. In particular the finish is within three periods, including the restart delay of $R+30$. This is sufficient since $f(W)\ge b^\zeta$. The other waits and the extra spatial completion use coefficients at least $A$ at the unit comparison, and the boost $A'+b-2$ in [Interpolation, Section 4](Interpolation.md) still exceeds $\lceil b/2\rceil+8$. All prefix conditions apply since $W+1+W/(b^\zeta-1)<0.8b$.

This proves (7) of HarmonicPassage with the new parameters, including its signed restarts. For $x\ge1+\epsilon$ remove the spatial prefix $iQ$ with $i=\max(0,\lfloor y(0)/Q\rfloor-1)$ as there. The new schedule starts at $p=a+i-A=Kx+o(K)$ between $K_+$ and $W$ when $\eta$ is sufficiently small. Letting $\eta$ decrease gives (1). On the slow side the signed unit comparison gives the upper bound by $P$ as before. $\square$

## 3. Consequences that only use the passage law

The speed-one criterion in [HarmonicRuns, Section 1](../rivers/HarmonicRuns.md) applies with increments up to $(1-\epsilon)K$. Indeed its unchanged-step exclusion has just been verified, and $K=o(b)$ suffices for the remaining argument. The separate entrance and pre-hold arguments in Section 2 there use $\Delta=o(K)$ and the passage and signed comparisons just proved. The left allowance of RecordRuns is unchanged. Thus the normalized position law and the simultaneous constant $2/3$ hold on every nonzero cycle.

The arguments in [HarmonicHolds](../rivers/HarmonicHolds.md) and [HarmonicSteps](../rivers/HarmonicSteps.md) also use only these inputs, the divergence of $K$ and $K=o(b)$. In particular the one-step discrepancy bounds through a whole stretch of blocks and at the cuts preceding the hold no longer require a moment assumption. The estimates by numbers of distinct outputs need additional checks of the smaller grid. They are treated separately.

The [checks](verify_lag_gain.py) include the changes of scale and the schedule margins. There is no numerical bound here on the first radix for which the conclusions hold.
