# A relative error of order $\log b/b$ at speed $b$

Let $s=s_b$, $D=b-1$, $P=b^h$, $Q=P/b$, $L=\log b$. The height tends to infinity first at each sufficiently large base. There is no phase assumption. Write
$$
                S_h(x)=s(x\bmod P)+\lfloor x/P\rfloor .
$$

**Upper estimate.** For fixed $C>0$ and integer $k\ge1$, on any nonnegative portion
$$
                      x(t+1)\le x(t)+s(x(t))+a-s(t),
                   \qquad a\le Cb,\quad 0\le t<Q,
$$
from any $x(t_0)\in[0,P)$ through a clock $t_1\le Q$,
$$
 \boxed{\quad
    x(t_1)-x(t_0)
       \le (1+O_{C,k}(L/b))b(t_1-t_0)+3P/b^k+o_h(P).
 \quad}                                                           \tag{1}
$$
For a whole period the $3P/b^k$ term can be dropped. This sharpens the error in [SpeedBCeiling](SpeedBCeiling.md) and allows time intervals much shorter than $Q$.

**First correction to the passage time.** Take the exact rule, $0\le x(0)/P=\theta\le1-\rho$ for fixed $\rho>0$, and let $T$ be the first clock at height at least $P$. If $a/b\to\infty$ and $\limsup a/b^2<1$, then
$$
 \boxed{\qquad
         \log\frac{(1-\theta)Q}{T}=(1+o(1))\frac{aL}{b^2}.
 \qquad}                                                          \tag{2}
$$
In particular if $a/b\to\infty$ and $aL/b^2\to0$, the fraction of time saved is asymptotic to $aL/b^2$. [HigherSpeed](HigherSpeed.md) treats the cases where this expression stays away from zero.

## 1. Decreasing the additive constant in the upper weight

Fix $0<\epsilon<1/100$, put $A=(1-\epsilon)b^2$, and set
$$
      \psi_+(a)=C_* L/b+(1+5\epsilon)L\,a/b^2
                                      -\epsilon L(a/b^2)^2 .
$$
For a sufficiently large constant $C_*$ we prove the estimate of [UpperBoost](UpperBoost.md) with this function and with a quantified error. For $p=1,2$, $-100b\le a\le A$, over any portion in $[0,P/b^p]$ from $[0,P)$ the increase divided by $P$ is at most
$$
                   b^{1-p}\exp(\psi_+(a)+O(L/b))+o_h(1).           \tag{3}
$$
The estimate holds even with $S_h$ in place of $s$.

Keep the notation and parameters of UpperBoost, replacing only the first additive $\epsilon$ in $H_{p,a}$ by $C_* L/b$ and enlarging the coefficient interval at its lower end. Its (4) and (5) hold unchanged. The minimizers remain interior since the extra term in the derivative from negative $a$ is at most $100b$. In particular $\Psi_1=\psi_+$ and $\Psi_2=\psi_+-L+O(L/b)$, with constants independent of $C_*$. Let $U_p(a)$ be the maximal limiting increase of the weighted primitive there.

The coarse bound $U_p(a)\le b^{2-p}(1-\epsilon+o_b(1))$ in (6) there uses only the upper endpoint of the coefficient range. At $a\le-60b$ there is a stronger estimate $U_p(a)\ll b^{-5}$. Indeed use the first strictly higher multiple of $P/b^5$ as a pivot. Its digit sum is at most $5D+1$. Up to a further gain of $P/b^5$ the digits are ordinary, since the positions are below $2P$. The excess enters with height $O_b(h)$ and its upper coefficient is below $-\lceil D/2\rceil-3$. The invariant ceiling of [SpeedB, Section 1](SpeedB.md) gives peak $O_b(h)$, excluding the further gain. The primitive has density $1+O(L/b)$ there.

Suppose $M=\max_{p,a} U_p(a)\exp(-\Psi_p(a))>1$. A maximizing coefficient lies in $(-60b,A-100b)$ for all large bases. The upper exclusion follows from $\psi_+(a)>(1+\epsilon)L$ there. Thus all changes of at most $30b$ used in UpperBoost are permitted. Write
$$
   G=M e^{\Psi_p(a)},\quad G_1=M e^{\Psi_1(a)},\quad
   p'=\begin{cases}1&G_1\le\sqrt b,\\2&G_1>\sqrt b,\end{cases}
   \qquad R=b^{p-p'},\quad g=RG .
$$
We still have $G_1\le(1-\epsilon/2)b$. In the second case the bounds $1/(2\sqrt b)\le g\le1-\epsilon/3$ are unchanged. In the first we have
$$
                1+C_0 L/b\le g\le 2\sqrt b                         \tag{4}
$$
for any fixed $C_0$ by taking $C_*$ sufficiently large. In fact $g=G_1\exp(O(L/b))$ in that case and $a>-60b$.

## 2. Counting the steps in a small net advance

Use the primary grid $N_0=b^{10}$, running maxima $y_j$ in units of $P$, and
$$
                 Y_j=RN_0 y_j,\qquad
                 z_j=Y_j-j+(p'-p)\nu(\lambda)
$$
of UpperBoost. The local estimate (8) there applies even to a primary cell later subdivided. In particular, uniformly on the maximizing sequence at each fixed base,
$$
 \begin{split}
             Y_{j+1}-Y_j&\le g(1+C_1 L/b)+o_h(1),\\
             Y_{N_0}-Y_0&\ge N_0g(1-C_1 L/b)-o_h(1).               \tag{5}
 \end{split}
$$
Here $C_1$ is independent of $C_0,C_*$. For the first line use the local upper weight with the new coefficient $a+d$, $|d|\le30b$. Its exponential differs from the original one after changing grid ratio by a factor $\exp(O(L/b))$, by (3)–(5) of UpperBoost. The constant in the exponent cancels exactly. The density converting back to height is $1+O(L/b)$ on the required range. For the second line the weighted increase tends to $G$, with the same density estimate by the coarse height bound.

The subdivision and summation in Section 4 of UpperBoost consequently give
$$
                   \sum_{\rm regular}\delta^2/N=o_b(b^2),          \tag{6}
$$
where a regular leaf of grid size $N$ uses $\delta=d+(p'-p)\nu(\lambda)$ as there. Indeed the estimates through (11) there require only $1/(2\sqrt b)\le g\le2\sqrt b$, $\kappa b^2=O(L/b^2)$ and the same weight derivatives. They do not divide by $|g-1|$. In the second case $p'=2$ the last section of that proof gives the contradiction without change.

For (4) take $C_0\ge 10(C_1+1)$. For each sufficiently large base and then height, (5) implies
$$
     z_{N_0}-z_0\ge N_0(g-1)/2,\qquad
               (z_{j+1}-z_j)_+\le 2(g-1).                         \tag{7}
$$
The second estimate is important when $g$ tends to one. The middle thirds of periods of length $D$ inside the net rise have total length $\gg N_0(g-1)$ since $N_0(g-1)\gg D$. Each point of these thirds is covered by a **positive** step, irrespective of repetitions or intervening falls. The $O(1+N_0g/b)$ divided primary cells together cover $o(N_0(g-1))$ of this length by (7). Hence $\gg N_0$ regular primary steps meet a middle third in the positive direction. Each such step begins within $2(g-1)=o(b)$ of that third. The congruence $d\equiv\lfloor Y_j\rfloor-j\bmod D$ gives $|\delta|\ge b/5$, contradicting (6). Thus $M\le1$ and conversion back to height proves (3).

For (1), use (3) with $p=1$, increasing a smaller coefficient to $\lceil Cb\rceil$ if necessary. The entire portion stays below $3P$ for large bases and heights. Divide the full clock period into $b^k$ intervals of length $Q/b^k$. In each visited interval round the input down to a multiple $qP/b^k$. On a nonnegative portion of the excess above this pivot, the coefficient after removing the clock prefix $j$ is at most $a+s(q)-s(j)=O_{C,k}(b)$ for the increased coefficient. Use the last portion if the pivot is lost and regained. Such a new crossing starts at $O_b(h)$, and a terminal position below the pivot needs no upper estimate. By (3) the increase on each interval, even a partial one, is at most $(1+O_{C,k}(L/b))P/b^k+o_h(P)$. This applies to the actual path as an upper inequality even when the coefficient was increased. There are at most two partial intervals, proving (1).

## 3. Lower weight starting at a constant times $b$

Use the lower proof in [HigherSpeed, Section 1](HigherSpeed.md) with its fixed $\epsilon$, final subdivision depth $k_*$, $K=k_*+60$, $B_0=(1+\epsilon)b^2$ and $\tau=(1-5\epsilon)L$. We may replace its $A_0$ by
$$
             A_0=C_2 b+1/2,\qquad C_2=10^4(k_*+100) .
$$
In particular with $z=(a-A_0)/b^2$, $\psi_-(a)=\tau(z+\epsilon z^2)$, $\lambda=\psi_-'(a)$, the weight increase in that note is at least $e^{\psi_-(a)}$ on a full period, for $\lfloor A_0\rfloor\le a\le B_0$ and at every height. We detail the checks at the new lower end, including the auxiliary range down to $A_0-3k_*b$.

* Up to height $500+3k_*$, all gains from nonnegative inputs are at least $a-(500+3k_*)D$. For $a\le b^{2-\epsilon}$ the normalized gain exceeds ten while $e^{\psi_-}=1+o_b(1)$. For larger $a$ the normalized gain is at least $b^{1-\epsilon}/2$ while $e^{\psi_-}\le b^{1-2\epsilon}$. Integrating the density through the required distance suffices in both cases.
* At larger heights the no-return estimate of [WeightedBoost, Section 2](WeightedBoost.md) with pivot depth $k_*+90$ uses reverse coefficient at most $(k_*+89)D+1-a<-\lceil D/2\rceil-3$. The aligned-interval estimate uses coefficient at least $a-(48+k_*)D-1>\lceil b/2\rceil+8$. The same inequalities hold on the auxiliary range. Thus (7) and (8) of that proof apply, with $b^{-k_*-80}$ available in the no-return estimate.
* All parameter changes $|d|\le2k_*b$ still fit. The bounds $1/2<e^{\psi_-}\le b^{1-2\epsilon}$, $\lambda\asymp L/b^2$ and $\kappa b^2\asymp_\epsilon\lambda$ for $\kappa=\psi_-''$ persist. The high endpoint, subdivision, variation and residue estimates of HigherSpeed therefore hold with the same errors. The near-unit argument of WeightedBoost, Sections 6–7, uses the distance of $A_0$ from the integers, which is still $1/2$.

This proves the stated change of lower weight. In particular no lower estimate for a small integer perturbation of the speed-$b$ threshold is used.

## 4. Reading the first correction

For (2) take $\epsilon$ arbitrarily small with $a\le(1-2\epsilon)b^2$ eventually. Use the $Q/b$-clock intervals of HigherSpeed, Section 2, stopping at the first hit. The lower comparison stays nonnegative through that hit by [SpeedB](SpeedB.md). On each completed interval before it, the shifted coefficient differs by at most $2b$ and the shifted position obeys the signed lower rule there. Since $a/b\to\infty$ the coefficient is in the range of Section 3. The change of $\psi_-$ is $O_\epsilon(L/b)$, and the density is $1+O_\epsilon(L/b)$ in the normalized range needed to infer the displacement. For the upper comparison use (3) with $p=2$, including a partial final interval. The number of intervals is at most $2b$ for large bases, by the lower displacement bound. Consequently
$$
 (1-\theta)e^{-\psi_+(a)-O_\epsilon(L/b)}-1/b-o_h(1)
 \le T/Q\le
 (1-\theta)e^{-\psi_-(a)+O_\epsilon(L/b)}+1/b .                      \tag{8}
$$
The upper estimate of the time uses only the lower rule, and conversely. The lower estimate of the time is understood for an actual hit. For the stated range of exact paths, $\theta\le1-\rho$ and $e^{\psi_+}\le b^{1-c}$ for some $c>0$ after decreasing $\epsilon$ relative to $1-\limsup a/b^2$. Thus rounding has vanishing relative cost. When $aL/b^2$ is bounded it costs $O_\rho(1/b)$ in the logarithm, which is $o(aL/b^2)$. The terms $O_\epsilon(L/b)$ have the same small-order property. Both exponents divided by $aL/b^2$ are $1+O(\epsilon)+o(1)$. First take the height sufficiently large at the given base, then let the bases grow and finally let $\epsilon$ decrease. This proves (2). $\square$

The [weight checks](verify_higher_speed.py) test the two grid normalizations. The [small-advance checks](verify_tight_speed.py) test the positive-step count and the digit shifts in (1). They do not give a numerical lower cutoff for the asymptotic statements.
