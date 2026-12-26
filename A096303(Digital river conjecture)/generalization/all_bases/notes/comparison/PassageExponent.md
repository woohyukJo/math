# A logarithmic law for the time to the next repetition

Take a sequence of bases $b\to\infty$ and nonzero stable cycles modulo $D=b-1$, with uniform measures $\mu_b$ on the representatives divided by $D$. Use the order of doubling, starting at any rotation. Write $\|x\|$ for distance to an integer and assume
$$
              \liminf_b \int\|x\|\,d\mu_b(x)>0 .
$$
Let $\Lambda,\Xi$ be the two thresholds used in [Interpolation](Interpolation.md) and put $\beta=\Xi+\Lambda$. These quantities can vary with $b$. By [FrontCount, Section 1](../rivers/FrontCount.md), $\Xi$ and $\beta$ are bounded below by positive constants. In using that section we use $a_0/b=-\Lambda+o(1)$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md), for the ordered threshold $a_0$ on the cycle.

Write $P=b^h$, $Q=P/b$, $R=Q/b$, $s=s_b$ and $F(x)=x+s(x)$. Consider the ordinary rule $x'=F(x)+a-s(t)$ from $0\le x(0)<P$, with the prescribed normalized phases $x(t)-t+a-1\bmod D$. One can allow the signed continuation below zero in [SignedFront, (2)](SignedFront.md) with $H=Dh$, including the physical choice on negative inputs. Use $|a|\le b$ and set
$$
   \theta=x(0)/P\le1-\rho,\qquad
   z=a/b+\theta+\Lambda,\qquad
   \gamma=\max(0,\min(1,1-z/\beta))                                \tag{1}
$$
with $\rho>0$ fixed. Denote by $T$ the time of first attaining $P$. On the ordinary rule, stop also on a negative output. Use $T=\infty$ if the target is never reached before stopping. On the signed rule the lower chart edge is a stop as well.

**Theorem.** For sufficiently large bases and then sufficiently large heights the following hold with arbitrarily small fixed errors.
$$
 \begin{array}{ll}
      \log_b(T/Q)\ge\gamma-o(1), &\text{throughout the range (1)},\\
      \log_b(T/Q)=\gamma+o(1),   &\text{if }z\ge\rho .
 \end{array}                                                        \tag{2}
$$
For the second line use a signed continuation or require $x(0)\ge3b$ on the ordinary rule. In particular, in the open range $0<z<\beta$, away from the lower endpoint, the exponent is **linear in the starting fraction** at a fixed coefficient. If a hit by $P$ clocks is given, the equality in (2) holds throughout (1) without the restriction $z\ge\rho$.

## 1. Lower bound on time

We strengthen the time exclusion [SpeedEnvelope, (9)](SpeedEnvelope.md) by using a small fixed test distance. Let $\nu>0$ be a sufficiently small fixed number, and set $L=\log b$. As in FrontCount, Section 1, in [SpeedEnvelope, (2)](SpeedEnvelope.md) use
$$
             U'=1-\Xi+\nu,\qquad
             \omega'=\Xi-\nu-a_0/b=\beta-\nu+o(1).
$$
Indeed the initial bound with these parameters follows by compactness from [SpeedFront, (4)](SpeedFront.md). The margins needed for the descent are uniform here. In particular an upper portion from a polynomial entry on $[0,M R]$, $M=\lceil b/\lceil L^{60}\rceil\rceil$, at coefficient $a'$ with $a_0\le a'\le b(1-U')$, has peak divided by $M Q$ at most
$$
             2 (L^{150}/b)^{(\Xi-\nu-a'/b)/\omega'}+o_h(1).          \tag{3}
$$
We use the floor $(h-2)^{12}$ at the exponent $h-2$, or any smaller one. Below $a_0$ the corresponding limsup is zero by the linear upper bound at fixed base.

Fix $0<\delta<1/10$. For $\gamma\ge\delta$ choose $\nu$ sufficiently small depending on $\delta$, the lower bounds on the parameters and $\rho$. Until attaining $(\theta+\nu)P$, split each period of length $Q$ into $\lceil L^{60}\rceil$ groups with clock lengths at most $MR$ and endpoints on the $R$ grid. For each group take the next spatial pivot $pQ$ strictly above the previous maximum including the initial bound. Its height costs at most $Q$ in the increase of the maximum. For any excess use the last nonnegative portion over this pivot. At a fresh crossing its height is $O_b(h)$ by the digit bound. Remove the clock prefix $jR$ of the group start. The remaining clock digits add exactly through the last input because the group lies in a single period, and both relevant prefix digits are below $b$. For the excess, up to a first hit of the test level, the coefficient is
$$
            a'=a+p-s(j),\qquad
                       a'/b\le a/b+\theta+\nu+1/b .
$$
The phase remains on the same ordered cycle. Group endpoints and a crossing at the very last step add at most the single-step error above the pivot. For the signed continuation each new crossing from below is covered by the same estimate, since the pivot is at least $Q$ and a negative input cannot jump to it.

Whenever $a'\ge a_0$, the exponent in (3) is at least $\gamma-\delta/4$, by (1) and the choice of $\nu$. This also ensures the required upper coefficient condition. Thus the total increase divided by $P$ in any one period is at most
$$
                      O(L^{60}/b)+O(b^{-\gamma+\delta/2})+o_h(1).
$$
Here we used $\lceil L^{60}\rceil M/b=1+o(1)$. The first $\lceil b^{\gamma-\delta}\rceil$ periods cannot give total increase $\nu$ for all sufficiently large bases, then heights. The number of periods is below $b$ and hence the clock decomposition was valid.

For all $\gamma$, (7) of [SpeedBCeiling](SpeedBCeiling.md), with the initial allowance extended up to the first hit as in [FrontRows](../rivers/FrontRows.md), gives $T\ge\rho Q/2$ for large enough $b,h$. This suffices when $\gamma$ tends to zero. Together the two bounds give the lower assertion in (2).

## 2. Matching the exponent

Suppose now $z\ge\rho$, allowing any fixed positive lower bound in place of $\rho$. Choose $p=\max(0,\lfloor b\theta\rfloor-1)$. Above the pivot $pQ$ the translated rule has coefficient $a'=a+p$ until attaining $(b-p)Q$. If $p>0$ the initial excess is at least $Q$, and the ordinary lower comparison remains nonnegative to that target by AllDepthThreshold, with fixed positive margin since $a'/b+\Lambda=z+O(1/b)$. If $p=0$ the signed rule can be used directly. The normalized phase is unchanged.

Take the parameters $\epsilon,\eta$ of Interpolation as small fixed constants with $\epsilon<\rho/4$. If $a'\le B$ there, use (3) of that note, extending the translated comparison to target $P$ if necessary. We have $a'\ge A$ and
$$
       \frac{a'-A}{B-A}=\frac{z-\epsilon}{\beta}+O(1/b).
$$
Thus the upper exponent in (2) holds with error $O(\epsilon/\beta+\eta)+o(1)$. If $a'>B$ apply the speed-$b$ lower comparison of Section 2 there. It gives $T\le Q+1$, since $a'\le2b$. The height cutoffs in the two cases are simultaneous. Letting the fixed margins decrease gives (2). Finally on any subsequence with $z\le o(1)$, the lower bound and $T\le P$ already force exponent $1+o(1)$. This proves the final assertion by subsequences. $\square$

## 3. Location forced by an exceptional block

Use the physical label whose **negative** stable lift is the cycle above. Let $C,\Delta,J_*$ be as in [RecordRuns](../rivers/RecordRuns.md) and [ExponentialGrid](../rivers/ExponentialGrid.md). In consecutive exceptional blocks as in RecordRuns give block $j$ coefficient $C+j$. One may also use the reference $A_*$ in place of $C$ of [WitnessTransport](WitnessTransport.md) whenever the same entrance reduction is used. Write $V_r=A_*-c_r$ for the gap, taking $A_*=C$ in the original case. For the orbit $r$ after the single repetition in block $j$, put $q=j+V_r$. Use any $3\le j\le J_*-\Delta-1$. The first hold occurs at an input $i$ with
$$
                 (q-\min(2,V_r))Q<i<qQ ,
$$
by [LowerTerminal, (5)](LowerTerminal.md) and the two-unit reduction. If the initial depth is $w$ then
$$
                        \boxed{\frac wP
                           =\beta(1-\log_b q)+o(1).}                \tag{4}
$$
The estimate is simultaneous over all these indices, without any restriction on $\gcd(b,\ell)$ for the period $\ell$.

Indeed the unaccepted entrance gives $w>0$, $w/P<0.8$ for large bases. Use (2) at $a=A_*+j$ and $T=i+1$ on the signed rule up to the first hold. Here $a/b=-\Lambda+o(1)$ uniformly, and $\log_b(T/Q)=\log_b q+o(1)$ since $q\ge3$. We cannot have $w/P\ge\beta+\delta$ along a subsequence for fixed $\delta>0$. The pivot of Section 2 would then have coefficient above $b(\Xi+\delta/2)$ and would force a hit by $Q+1$, whereas $i>jQ$. This removes the clipping at zero in (1) and proves (4).

The width $o(1)$ of (4) is absolute after normalizing by $P$. It need not be small relative to its center when $\log_b q\to1$. This matters when converting such an estimate into a bound on the number of positions. The [checks](verify_interpolation.py) cover the arithmetic of the lower construction.
