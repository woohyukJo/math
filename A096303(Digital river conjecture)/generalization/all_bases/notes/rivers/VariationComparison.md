# A single error for a comparison of arbitrary duration

**Status.** Uniform hand proof candidate with arithmetic certificates. The proof uses both the finite digit profile and the limiting rotation operator, on different ranges of periods. It has not been verified in Lean.

**Theorem.** For every integer $b\ge2^{38}$ write $D=b-1=2^\alpha m$ with $m$ odd. For any fixed integer $e\ge0$, use $T_e(x)=x+s_b(x)+e$ on nonnegative integers with $x+e>0$. Then
$$
    \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists l\ge0:\ x+e\equiv 2^l(y+e)\pmod m .
                 \qquad}                                          \tag{1}
$$

For $b\ge2^{42}$ use [TaperedComparison](TaperedComparison.md). Take $2^{38}\le b<2^{42}$ below. Throughout, fix a nonzero label, the stable lift of its negative modulo $D$, and any initial rotation. Let $\ell$ be the period, $P=b/\ell$, and $\lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\}$ for its phase fractions $\alpha_i$. The two new estimates are [SlidingAverage](../comparison/SlidingAverage.md) for $P\ge2048$ and [VariationAverage](../comparison/VariationAverage.md) for $P<2048$. They apply to a whole interval of comparison. In both estimates there is only one charge for the endpoints of the phase sum.

## 1. Mean values and the two margins

Let $f_0,p_j,q_j,d_j,\Lambda$ be the initial velocity, sign endpoints, widths and limiting threshold of [RotationIteration](../comparison/RotationIteration.md). The complete mean estimate of TaperedComparison, (2), gives
$$
 |f_0(z)-(1/2-z)|\le\delta,\qquad
 \begin{array}{c|rrrrrr}
          P\le& 2^{10}&2^{11}&2^{12}&2^{14}&2^{16}&2^{17}\\
       \delta&0.031&0.044&0.062&0.125&0.245&0.341 .
 \end{array}                                                       \tag{2}
$$
Use the smoothing width $\delta$ itself. At $b\ge2^{40}$, $\delta=0.031$ works also for $P\le2^{11}$. The first three columns give $\lambda+q_1-1\ge0.33$ by the integral at $0.08-\delta$ as in Section 1 of that note. Elsewhere use $\lambda+q_1-1\ge0.375-\delta$.

Write $g_*$ for the minimum of the first fast coefficients over the rotation orbits. If $P<2^{11}$ we have
$$
            g_*/b+\Lambda>
          \begin{cases}
              0.419& b<2^{40},\\
              0.44 & b\ge2^{40}.
          \end{cases}                                              \tag{3}
$$
Indeed $f_0$ is between the two translates by $\pm\delta$ of the uniform initial velocity $1/2-z$. The rotation preserves pointwise order by comparing solutions at strictly separated parameters and then taking right limits. It commutes with translation of the argument, so every subsequent pair of sign thresholds differs from its uniform counterpart by at most $\delta$. By [UniformRotation, Section 5](../comparison/UniformRotation.md) this gives $\Lambda>0.0163-\delta$. Also $\lambda\ge1/2-\delta$. For $\delta=0.031$ use (3) of SlidingAverage. In the remaining case $P\ge2^{10}$ use the stronger loss $9/P+1280/b$ of [ShortProfiles, Section 5](ShortProfiles.md), giving $0.5163-2\cdot0.044-9/1024-1280/b>0.419$.

## 2. Short cycles

Suppose $P\ge2^{11}$. Use the construction of [DigitProfile](../comparison/DigitProfile.md) with $B_0=2^{38}$ as its lower base. Set
$$
              r=2^{-p}+0.00001,\qquad \eta=5/P+600/b .
$$
Choose $p$, the last profile index $J$, a lower bound $\omega_0$ on $\lambda+q_1-1$, and the exponent $u$ as follows:
$$
 \begin{array}{l|r|r|c|r}
       &p&J&\omega_0&u\\\hline
 2^{11}\le P<2^{12}&11&6&0.33&80\\
 2^{12}\le P<2^{14}&12&6&0.25&110\\
 2^{14}\le P<2^{16}&14&6&0.13&210\\
 2^{16}\le P<2^{17}&16&6&0.034&725\\
 P\ge2^{17},\ d_1>0.04&17&6&0.04&640\\
 P\ge2^{17},\ d_1\le0.04&17&5&1/84&2000
 \end{array}                                                       \tag{4}
$$
The first four bounds follow from (2). For the last two use the proof of [TransportComparison, (2)](TransportComparison.md), in its form with $q_1-1$ for $\Lambda$, using $\lceil\log_2 D\rceil\le42$.

Use initial width $0.04$ at $J=5$ and $13/72$ at $J=6$. The [checks](verify_variation_comparison.py) give the width $w_J$ by the descent calculation of DigitProfile, and verify the two-hit test at radius $r-2/D$ and the condition $J(r+2621/B_0)<\omega_0$ for constructing the returning profiles. In particular
$$
      \lambda+a_J-w_J\ge\omega_0-(J-1)(r+2621/B_0),\qquad
                  -0.13<a_J-w_J\le a_J\le1/6 .
$$
Use the same costs (4) of ShortProfiles at these parameters. For the integer comparison use (2) of SlidingAverage, with its error $g$ in units $b^2$. We have
$$
            g<0.001,\qquad
                   g<\frac{r-2/D}{2+r-2/D}.
$$
From the end of the first lowest period on, the positive launch $Z$ of DigitProfile has at least this latter height in the lowest units, by the proof of (13) there. The first prefix gives this full gain, every longer prefix gives at least two lower strips, and the endpoint minimum fills the intervening times.

For that first period use the direct comparison in Section 2 of TaperedComparison with one change. Use the level-one positive reference at $p_1-\beta$ with
$$
                 \beta=r+1.2/P .
$$
Indeed $\beta<0.002$ and $\beta\ge2.2/P+0.00001$, so $1/(4P)+200/b<\beta/(4(2+\beta))$. In the lowest units the initial quarter still has exact protection. On the rest, the reference has at least this last gain. The bottom cost at the inputs is at most $p_1-r-\eta$, as there. On the gap from $100/b$ to $100/b+2(1/(4P)+80/b)$ the argument allowance $3/P$ and the extra $\beta-r$ fit in $\eta$. This proves protection through the first period. It holds together with the comparison to the full profile from the original starting clock.

All other uses of the displacement bound in ShortProfiles require only $g<0.001$ and the stated initial allowance, including the initial clock omission. In particular the periodic returns on both sides are valid with (2) of SlidingAverage, since the phase continues across the largest blocks as verified there. The two lower strips gained by the launch pay for the next prefix, including after a signed restart. Thus Sections 2–4 of ShortProfiles give both the linear upper bound and common early exit.

To check the weights of Section 5 there, put $c=\min c_i$ for the exact finite-peak thresholds, $C=1-\delta_-$ for the common early coefficient. For the choices in (4) use
$$
 \begin{split}
 (g_*-c)/b&>\omega_0-(J-1)(r+2621/B_0)-r-\eta-9/P-1298/b,\\
 (C-c+N+2)/b&\le w_J+r+2\eta+(29+3\cdot42^2)/b ,
 \end{split}
$$
using $N\le3\cdot42^2$ of [CircularReturns](CircularReturns.md). The certificate gives $1+2^{42}/u<\exp(u(g_*-c)/b)$ and $u(C-c+N+2)/b<0.475$. The same size bounds on $C,c$ and the fast coefficients as in ShortProfiles hold by the displayed cost estimates and $1/6+\eta+10/b<0.17$. This verifies [WiderGap](WiderGap.md), proving (1) in this case.

## 3. Costs and period comparisons on longer cycles

Suppose $P<2^{11}$. Use Sections 3–5 of TaperedComparison. Choose $k=5$ if $d_4\le0.00025$, $k=6$ otherwise. Take $p=p_{k-1}$, $q=q_{k-1}$, $d=d_{k-1}\le0.00025$, $\tau=0.00035$ and
$$
 \begin{array}{c|ccc}
      &\varepsilon&\eta_2&u\\\hline
    b<2^{40}   &0.00395&0.00290&58\\
    b\ge2^{40} &0.00310&0.00195&64 .
 \end{array}                                                       \tag{5}
$$
The ordinary comparison costs are
$$
        \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\qquad
                   \delta_+=\lceil b(p+\varepsilon)\rceil .
$$
By (2), hypothesis (8) of TaperedAverage holds. The period comparison at order two with shift $\eta_2$ and allowance $1.003$ now follows from Section 5 of [VariationAverage](../comparison/VariationAverage.md). Its unwrapped argument permits the same displacement error over every duration.

At higher orders the drops of (10) of TaperedComparison apply unchanged by (2). The branch on $d_4$ supplies the same ratio of consecutive widths when needed. Keep the costs and domains of Section 5 there with $h=3\theta$ in the period transfer and use the following $\theta$ in millionths:
$$
       \begin{array}{c|rrr}
        &j=3&j=4&j=5\\\hline
        k=5&24&56&\\
        k=6&32&48&32
       \end{array}
$$
For the special lower comparison at $A=-0.55$ in the signed start take $\theta=1/2500$ and $h=0.05$. The tolerance available there is $0.25$, and the global reciprocal drop at most $28000$ still suffices. The [checks](verify_variation_comparison.py) verify the transfer inequalities with $E=(1.006V/h+1000)/b$ both for these choices and at ordinary costs. In particular
$$
        \eta_*-\eta_2<0.000675,\qquad
        \eta_*+\tau<\varepsilon,\qquad
               \eta_*+0.00026+\tau/4<\varepsilon .                 \tag{6}
$$

With $G_j=v_j\tau/32$ use the same reciprocal speed rounding at dyadic radius $2^{-15}\le\tau/8$ and $G=\tau/(32\cdot6200)$. The errors for a single period of Section 4 of TransportComparison, with $1.003$ as in TaperedComparison, satisfy
$$
      E_j<G_j/2,\qquad 150/b<G_j/2,\qquad
      E_j<\tau/512,\qquad G_j\ge G>2/b\qquad (3\le j\le k).          \tag{7}
$$
Here the constant-argument error $150/b$ is allowed to be as large as half a gain. We check its use in the signed comparison below.

## 4. Passage and the last power

At order two use the reference at $p_1-\varepsilon/2$. The allowance is $s=0.001+10/b$ and the error $E_2=210/\sqrt b$ by VariationAverage. On the gap up to $\varepsilon/8$ there is room for this comparison since $\tau/8+\varepsilon/8+s<\varepsilon/2$. The reciprocal-time integral is at least $1+\varepsilon/4$ by the unit shift in $f_0$. Its reference has speed at least $1/48$ in the first quarter by (2), and by concavity its height from there on is at least $\varepsilon/(4+\varepsilon)>2(E_2+70/b)$. The exact count protects the first quarter. This gives net gain at least $\varepsilon/32$ and more than the error for the next period.

Use the widths $\xi_2=5\cdot10^{-6}$ and $\xi_j=(240+4(j-3))10^{-6}$ for $3\le j\le k$. At order two the protective-strip calculation of TaperedComparison still uses the fixed argument $0.2$. Its cost including the edge steps is at most $112/\sqrt b+222/b<0.00023<\xi_3-\xi_2$. At each higher preceding order the loss $322/b$ fits the next difference, and the same positive constant cost is available by (6).

Up to order $k-1$ use the two stages of the ascent of TransportComparison. At each $3\le j<k$ the bound on the number of periods is
$$
       10+0.001/G_j+4000/v_j < b\tau/16 .
$$
The analogous time at order two using $\varepsilon/32$ also fits. Thus the preceding target is available before $\tau/16$ in the next time units. The time prefix adds at most $b\tau/16+1$ to the cost, which leaves the allowance $\tau/8$ of (10) there. The initial omission at orders $j\ge3$ is at most $70/b^2<G/16$. This proves the same induction through the beginning of order $k$.

At order $k$ use only the reference at $p-\tau/4$. For an ordinary start its first period gains at least $G_k$ by (7), since the end gain of the reference exceeds $3G_k$. For a signed start use the same line through $d+\rho$, $\rho=\tau/32$, and then the ordinary positive reference in the remaining time, exactly as in Section 6 of TransportComparison. The adverse error is at most
$$
                2G_k/16+150/b+E_k<2G_k<\tau/64
$$
including the small height adjustment and initial omission. Hence the net gain is at least $(1-d-\rho)3G_k-2G_k/16-150/b-E_k>G_k$.

For clarity, the prefix in the **subsequent** periods at this order need not fit into $b\tau/16$. At the beginning of period $i=1,\ldots,b-1$ the starting scaled height is at least $i/b$. Compare to the same positive reference translated upwards by exactly $i/b$. The argument in TransportCost, (2), contains the negative of this height, while the normalized addition to the effective cost from the prefix is $i/D$. Their difference is at most $1/D$. Equivalently use the normalized cost $\delta_-/b+i/b$ with (1) of that note, whose rounding error is at most $4/D$. Thus the same slack and the same single-period error apply. The height at the end is at least $(i+1)/b$ unless the target is reached. In the last period the reference is already above the target on $[\tau/16,1]$ by at least $2G_k-1/b>E_k$. This proves strict passage before the deadline. It is the two-strip argument of ShortProfiles in the last-order comparison.

The upper and reversed returns of TransportComparison use the same inequalities with (7). For a larger reverse entry, $16\rho^{-1}b^2+1<(G/16)b^{k-1}$ and $(100k+5)b<\rho b^k/4$ by the certificate. These are the remaining requirements for the signed restart after an arbitrary carry. Hence common early exit and the linear upper peak bound follow.

Finally (3) gives the first weight bound with $u$ from (5) by subtracting $d+\varepsilon+2/b$ from the indicated lower bound. In testing $1+b/u$ use $2^{40}$ in the first row and $2^{42}$ in the second. The other weight satisfies
$$
            u(d+2\varepsilon+(3\cdot42^2+2)/b)<0.475.
$$
Here $e^{-58}<0.001$. The elementary size bounds for WiderGap follow from $p\le1/6$, $q\ge7/8$ and $1/6+\varepsilon+10/b<0.171$. Thus that result again proves sufficiency on the label.

Together with [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) this covers every label. Necessity follows by doubling $x+e$ modulo $m$ at each step. This proves (1). $\square$
