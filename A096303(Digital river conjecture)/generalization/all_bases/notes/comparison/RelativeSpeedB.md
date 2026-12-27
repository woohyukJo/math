# Relative margins at speed $b$ on all nonzero cycles

Use $D=b-1$, $s=s_b$, $L=\log b$, the ordered upper threshold $a_0$ and the probability measure $\mu_b$ of any nonzero stable doubling cycle divided by $D$. Write
$$
       \Xi=\Xi(\mu_b),\qquad \Lambda=\Lambda(\mu_b),\qquad
       \beta=\Xi+\Lambda,\qquad m_b=\lceil L^{60}\rceil,\quad
                         T_b=\lceil b/m_b\rceil .
$$
By [SpeedEnvelope, Section 2](SpeedEnvelope.md), [RotationStep](RotationStep.md) and [FasterMargin](FasterMargin.md),
$$
       \Xi\ge1-U\gg L^{-1},\qquad
       2/3\ge\beta\gg L^{-2},\qquad a_0/b=-\Lambda+o(\beta/L).
$$
Use any initial rotation of the indicated cycle, with comparison phase $x(i)-i+A-1\bmod D$ doubling on each step. The coefficient is denoted by $A$.

**Theorem.** Fix $0<\eta<1/100$. Uniformly over the nonzero cycles, for all sufficiently large $b$ the following estimates hold.

* For the upper comparison in [SpeedFront, (4)](SpeedFront.md), with the present $T_b$ and $|A|\le4b$, its normalized upper growth satisfies
$$
                  g_b(A)\le\exp(A/b-\Xi+2\eta\beta).               \tag{1}
$$
* If $\Xi+2\eta\beta\le A/b\le2$, the signed lower rule from a nonnegative input at clock zero attains any simple target $r b^h$, $1\le r\le b$, by clock $r b^{h-1}+b^{n+2}$, for
$$
                         n=\lceil(\log L)^3\rceil,\qquad h\ge2n+10 .             \tag{2}
$$
  At fixed $b$ and sufficiently large $h$ the extra term can be replaced by one. It does not leave the signed chart through the lower edge. Use the signed convention in [SignedFront](SignedFront.md) of order at least $h$ below zero, ordinary digits on nonnegative inputs, and allow additional nonnegative multiples of $D$ in the updates.

In particular one can use $U'=1-\Xi+2\eta\beta$ in place of $U$ in the upper bound (2) and exclusion (9) of SpeedEnvelope, with
$$
           \omega'=1-U'-a_0/b=(1-2\eta+o(1))\beta .                 \tag{3}
$$
If $U'>1$ it is harmless to decrease it to $1$ using the old estimate with $U\le1$. The version (3) with the displayed $U'$ itself is also valid.

## 1. Reducing to concentration at zero

A sequence contradicting a claimed uniform bound admits a subsequence on which the measures converge weakly. If the limiting moment $\int\|x\|\,d\mu$ is positive, then $\beta$ has a fixed lower bound. The upper result is (4) of SpeedFront at weight one and continuity of $\Xi$. The lower one is the signed use of Sections 1–2 there, as in [Interpolation, Section 2](Interpolation.md). The finite comparison orders are bounded for this margin, and recovery at the last step uses just $h$ sufficiently above the order. This also gives (2) for large bases on this subsequence.

The remaining weak limit is $\delta_0$ on the circle. In what follows use $n=\lceil(\log L)^3\rceil$ and $\gamma=e^{-(\log L)^3}$ from [LagGain](LagGain.md). In [ScaleError](ScaleError.md) keep its original parameters, denoting its largest order by $h_*$, and use only levels $2\le p\le n+2$. Thus
$$
 p=o(h_*),\qquad h_*\asymp\sqrt L,\qquad
 \eta_p=o(\gamma),\qquad N_p=b^{1/4-o(1)} .
$$
All these comparisons keep the actual measure $\mu_b$ and the prescribed integer phase.

## 2. A quantitative lower comparison on one block

Choose $j,w,y$ in (2) of LagGain. Put $p=j+2$, $B=b^p$, $T=B/b$. Use a block with signed digit sum $S_p(x)=s(x\bmod B)+\lfloor x/B\rfloor$ as in SpeedFront, Section 1. Its scaled cost is $(1-A)/b$. From any input at least $-wB$ at clock zero through six, the lower comparison attains $B$ or ends at time $T$ at height at least $(1-w)B$, without a preceding lower exit.

Here are the details of the approximation. Before a hit use the lower envelope from [DigitScales, Section 5](DigitScales.md), minimizing over larger inputs of the prescribed residue below $B$. For the comparison with $y$, start this envelope at the smallest integer with that residue at least $-wB$. Up to a first exit the steps and argument changes are at most $40h_* b$ by the digit bounds in this chart. A nonnegative extra multiple of $D$ in a lower update is harmless. The order on negative inputs may be increased for the same reason. The scaled initial gap in the adverse direction at clock six or earlier is $O(h_*/b)$ since the reference velocity is bounded by the construction in LagGain. The parameter in (2) there exceeds $(1-A)/b$ by at least $\eta\beta/2-1/b$, greater than $\eta_p$.

Apply the excursion argument of ScaleError, Section 4, on this single period or up to a proposed lower exit. It compares the lower discrete path to **any upper differential comparison** at the larger parameter: only the upper inequality for $y$ is used to bound its gain on each retained cell. Its speeds have bounded absolute value by (4) and (5) of LagGain and the affine bounds of GeometricThreshold. The possible omission of the first six inputs is covered by the initial gap and (5) of ScaleError. Thus the scaled path stays above $y-2\tau$, with $\tau$ from ScaleError. This excludes a lower exit and gives the stated endpoint since $2\tau<\gamma$.

Use this finite block successively as in SpeedFront, Section 2. At a positive matched pivot any extra negative-side cost in digit sum is a nonnegative multiple of $D$. The wait there after a hit uses $A\ge\epsilon b$ only to ensure
$$
         -D-A+\lceil b/2\rceil\le-\lceil D/2\rceil-3
$$
and the recovery inequalities with bounded additive terms. They all hold here since $A\gg b/L$. If there is no earlier hit, the final deficit at the clock of a simple target is at most $B$. For $1\le v\le B$,
$$
          s(r b^h-v)-s(r b^{h-1})
                    =Dh-1-s(v-1)+D\mathbf1_{r=b}.
$$
For each further clock delay $0\le i<B$, as long as the deficit $v$ remains positive, subtract at most $s(i)\le Dp$ more from this expression. The gain is at least $D(h-2p)-1\ge1$. Thus the time for the final recovery is at most $B$, and for fixed $b$ it is at most one when $h$ is sufficiently large. This is the finite-mesh estimate used in [Interpolation, Section 2](Interpolation.md).

## 3. Weighted summation with a growing number of digits

For (1) use $p=n+1$, $B=b^p$, $T=B/b$, $M=N_p$, weight $r=e^{-1/b}$ and
$$
                        \mathcal W=\lceil 20M(p+10\log L+10)\rceil .
$$
Here $r$ denotes the weight only in this section. We verify the needed uniformity in Sections 3–5 of SpeedFront. As there, erase the spatial block indices in $[c b^l,c b^l+\mathcal W l)$ with $c,l\ge1$. Use groups of $M$ time blocks within each aligned list of $b$ blocks of size $T$. For a group with a positive change in the weighted spatial primitive, let $q_*$ be the retained index of smallest digit sum between its endpoints, $t_0$ the index of its first clock block, and put
$$
               Z=x/B-q_*,\qquad \zeta=(s(q_*)-s(t_0))/b .
$$
The weight gained is at most $r^{s(q_*)}(Z_{\rm end}-Z_{\rm start})$. The one-step bound and (6) of SpeedFront give
$$
  Z'-Z\le(p+4+\zeta+(\max|Z|+1)/\mathcal W)/T,\qquad
                   \max|Z|\le2M(p+7+\zeta_+) .
$$
They need only $4M\le\mathcal W\le b$. Thus $\zeta<-p-10$ is impossible, and when $\zeta>10\log L$ the weight gained divided by $M r^{s(t_0)}$ is at most
$$
                          4(p+7+\zeta)e^{-\zeta}=o(L^{-3}).
$$

For the rest $\max|Z|+2<\mathcal W$. Using $q_* B$ in position and $t_0T$ in time gives (7) there, the upper signed inequality at level $p$ with coefficient $A+b\zeta$. Indeed an index below $q_*$ within this range can differ only in the units digit, by the erased intervals. The adjusted phase after removing both prefixes is a rotation of the given one. The cost in ScaleError is now $a=(1-A)/b-\zeta$. Its absolute value is $o(h_*)$. To use the upper envelope, truncate at $\pm 50h_*(M+1)B$. The actual group lies within this strip. Over the strip the range of $S_p$ is at most $Dp+100h_*(M+1)+2=o(bh_*)$. The maximizing argument in the same residue at or below the current bound therefore differs from it by $o(bh_*)$. The step of the envelope is $o(bh_*)$ by the digit bounds and $|\zeta|=o(h_*)$. These bounds are uniform while inside. Over $MT$ clocks the possible scaled increase is $o(M h_*)$ and the actual trajectory bounds the envelope from below. This proves the truncation check and verifies (2) of ScaleError, including the case of signed inputs.

For a full group apply (3) there. Put $\lambda_p=\eta_p$ for its error in cost. After division by $M r^{s(t_0)}$ the weight gained is at most
$$
 \begin{aligned}
   e^{-\zeta}\big(f_{n,-}((1-A)/b-\zeta-\lambda_p)+2/M\big)
           &\le e^{(A-1)/b+\lambda_p}K_n^+(1)+2e^{p+10}/M\\
           &\le e^{A/b-\Xi+\eta\beta}+o(L^{-3}).
 \end{aligned}                                                     \tag{4}
$$
Here we used [LagGain, (1)](LagGain.md) and $e^{p+10}=b^{o(1)}$. The time weight in the group divided by $M r^{s(t_0)}$ is $1+O(M/b)$ because only the units digit changes.

For clarity, let $P=b^h$, $k=h+1-p$ and $L_1=\sum_{d=0}^D r^d\asymp b$. A full spatial interval of width $bP$ at index $0\le j\le100T_b$ contributes at least
$$
                 (1-O(T_b/b+\mathcal W/b))L_1^k .
$$
This follows by summing the erased fractions $\mathcal W l/L_1^l$ for $1\le l\le k$ and using $r^j=1-O(T_b/b)$. There is no higher multiple with index this small. Time weight through $T_b P$ is at most $T_b L_1^k$. The end groups, including the possibly incomplete initial and final clock blocks, have total contribution
$$
                  O\big(M b^{o(1)}(T_b L_1^{k-1}+1)\big)
$$
by the same bounds on $Z,\zeta$, with at most a bounded number of ends per aligned list. All these errors divided by the main scale are $o(L^{-3})$ because $M,\mathcal W=b^{1/4+o(1)}$ and $T_b/b=O(L^{-60})$. The initial polynomial floor has negligible normalized weight as $h\to\infty$ at fixed base. An incomplete spatial interval costs at most $1/T_b$ in normalized height. As in SpeedFront one may first stop on reaching $100 T_b bP$, which (4) excludes since $e^{4+\eta\beta}<100$. This proves (1) using $\beta\gg L^{-2}$.

## 4. A new width in the upper estimate

With $U'$ from (3), (1) gives $g_b(A)\le e^{U'+A/b-1}$ at weight one. The proof of SpeedEnvelope, Sections 3–6, uses only this initial bound, zero growth below $a_0$, and
$$
    \xi_0=U'+a_0/b\ge 1/4,\qquad \omega'\gg L^{-2},\qquad
            -b<U' b\le (1+2\eta\beta)b .
$$
In fact $U'\ge1/2$, and the initial bound is below ten for $|A|\le2b$. In its maximization one has $a_0\le A\le b(1-U')\le b/2$, and the adjusted coefficients after removing the two prefixes are still in $[-2b,2b]$. Differences in the parameter $U'+A/b$ are exactly those in $A/b$. Thus no other constant in the argument changes. Equivalently the two upper bounds from the old and new origins are both available, and the new one can be used whenever it improves the old one.

The [checks](verify_lag_gain.py) cover the weighted group estimates and final recovery. The use of the relative margin for passage on the harmonic scale is in [UniformHarmonic](UniformHarmonic.md).
