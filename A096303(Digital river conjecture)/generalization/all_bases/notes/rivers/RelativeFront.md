# Locating a repetition with relative precision

Use the hypotheses and notation of [PassageExponent](../comparison/PassageExponent.md). In particular $\int\|x\|\,d\mu_b(x)$ is bounded below by a fixed positive number and $\beta=\Xi+\Lambda$ is bounded away from zero. Write $L=\log b$,
$$
              \sigma=(\log L/L)^{1/3},\qquad \epsilon_b=L^{-5/12}.
$$

**Theorem.** In Section 3 of PassageExponent put $q=j+V_r$, $r_b=1-\log_b q$. At all the indicated exceptional blocks,
$$
                 \boxed{\qquad
                    \frac{w}{P}=(\beta+o(1))\,r_b .\qquad}            \tag{1}
$$
Here we require $q\le b^{1-c_*\sigma}$ for some fixed $c_*>0$. The estimate applies, in particular, at each fixed $j\ge3$, uniformly in all the gaps $V_r$. It also applies to $j$ growing within the same bound on $q$. For fixed $j$ this follows from
$$
         V_r\le\Delta\le 2b\exp(-L\sigma/30)+1
$$
of [FasterMargin](../comparison/FasterMargin.md) and [RaisedCoefficient](RaisedCoefficient.md). The upper restriction on $q$ matters here since the simultaneous range $J_*$ in [ExponentialGrid](ExponentialGrid.md) can be larger. As usual take the base large first and the height sufficiently large at this base.

The proof needs accuracy at different scales at the two ends of the interval of coefficients. The normalization at speed $b$ need only be accurate to a small **fixed** margin. At the other end the error must be small compared with $r_b$.

## 1. An asymmetric version of the lower construction

Fix $0<\nu,\eta<1/100$. In [Interpolation](../comparison/Interpolation.md) use
$$
    A=\lceil b(-\Lambda+\epsilon_b)\rceil,\qquad
    B=\lceil b(\Xi+\nu)\rceil,\qquad W=B-A,\qquad
                      \kappa=\epsilon_b/20 .                         \tag{2}
$$
Then (3) of that note holds with its function (1) and a base-dependent starting order. We check uniformity because taking a fixed-margin theorem separately at each $b$ would not imply this.

**Scheduling.** $W/b=\beta+\nu-\epsilon_b+O(1/b)$ stays between a positive constant and $0.7$. In Section 1 of Interpolation we still have $M=\kappa b^{3\eta}$ and $L^2/M=o(1)$. For $q'$ denoting the quantity called $q$ in that section, at $q'<2$ the discarded tail is now $O(q'/(\kappa L))$ since $f(0)=\kappa b$. Thus $\lambda(d-1)\to\infty$ uniformly there. The first interval still saves $c_1(q')^2$ after multiplication by $q'$, and the loss remaining after this saving is at most
$$
                         O(1/(\kappa^2 L^2))=o(1/L).
$$
The gain from the integral over $[1,2]$ in the variable $w$ is still $\gg_\eta1/L$. This proves (5) of Interpolation with (2).

**Orders at the bottom of the induction.** Set
$$
     l_*=\lceil 300+6\log L\rceil,\qquad h_0=l_*+20,\qquad
          \varepsilon=\epsilon_b/4,\qquad G=b^{-\eta}.
$$
Use [ScaleError](../comparison/ScaleError.md) and [ShrinkingMargin](../comparison/ShrinkingMargin.md) at either $l_*$ or $h_0$ with these parameters. We give the details of the change. With $\tau=\varepsilon^2$ the conditions in Section 1 of ScaleError follow from
$$
  h_0^2\tau=o(\varepsilon),\quad 2^{-l_*}=o(\varepsilon),\quad
  (\tau/32)^{h_0+1}=\exp(-O((\log L)^2))\gg G,\quad
  N_{h_0}=b^{1/4-o(1)} .
$$
Here $N_j=\lfloor b^{1/4}\tau^{3(j-2)}\rfloor$. The bounds on the ratio of successive $N_j$ and on the cell sums $E_j$ in (5) there are unchanged. In particular $N_j E_j=o(\tau)$ and $E_j=o(G\varepsilon)$ uniformly. The first-scale discrepancy argument and the sign margins of [RotationMargins](../comparison/RotationMargins.md) therefore apply at the new orders. For the initial ascent the successive strip widths in ShrinkingMargin, Section 2, are at least $\varepsilon/(32\cdot 2^{h_0})=b^{-o(1)}$. The first $\lceil4/G\rceil=o(b\varepsilon)$ periods have the allowed prefix cost, and $G b/2>\lceil4/G\rceil$. Thus a nonnegative count at an allowed starting clock gives attainment of $b^{h_0}$ in at most $\lceil4/G\rceil b^{h_0-1}$ clocks. This fits (3) of Interpolation since $\lceil4/G\rceil<M$. The short initial recovery in Section 2 of Interpolation is unchanged.

For the subsequent use at speed one and for the reverse bound (9) of Interpolation, take order $l_*$ in ShrinkingMargin. The larger-entry proof works since $(100l_*+5)b<\varepsilon b^{l_*}/128$ and $l_*=O(\log L)$. The recovery time $O(\varepsilon^{-1}b^3)$ remains below $b^{l_*-1-1/3}$, and the signed restart uses $O(1/(G\varepsilon))=o(b\varepsilon)$ periods. These are precisely the changes needed for its variable-height conclusions, including (6) of [AllDepthThreshold](../comparison/AllDepthThreshold.md) on the negative cycle. In Interpolation, $h\ge h_0$ leaves room for this choice of $l_*$ in the reverse bound. Also $A-\kappa b-1$ has the required margin since
$$
                (1-(A-\kappa b-1))/b\le\Lambda-\varepsilon .
$$
The constant-order comparison above speed $b$ still has fixed slack $\nu/2$ and is available below $l_*$ for all sufficiently large $b$. The remaining inequalities in Sections 3–5 of Interpolation use only these facts, $\kappa=o(1)$, and $W/b<0.7$. This proves the claimed change of parameters.

## 2. The location estimate

Write $a=A_*+j$ for the block coefficient in PassageExponent, with $A_*=C$ or the indicated lower reference. Put $\theta=w/P$. The conditions on $q$ imply
$$
 r_b\ge c_*\sigma,\qquad a/b=-\Lambda+o(r_b),
                \qquad \epsilon_b=o(r_b).
$$
The hit time $T$ satisfies $(q-2)Q<T\le qQ$ and $T>jQ$, with $j\ge3$. Fix a small constant $\delta>0$. Take $\nu,\eta$ sufficiently small in terms of $\delta$ and the lower bound on $\beta$.

Suppose $\theta\ge(\beta+\delta)r_b$. Remove the spatial pivot $pQ$, $p=\lfloor b\theta\rfloor-1$, as in Section 2 of PassageExponent. The new initial height is at least $Q$ and the coefficient is $a'=a+p$. If $a'\ge B$ we get $T\le Q+1$, a contradiction. Otherwise
$$
   \frac{a'-A}{W}
             \ \ge\ \frac{(\beta+\delta)r_b-o(r_b)}
                            {\beta+\nu-\epsilon_b+O(1/b)}
             \ \ge\ (1+\delta/2)r_b
$$
eventually. The bound of Section 1 gives
$$
                      T/Q\le1+\kappa b^{1-(1+\delta/4)r_b}
                                  =1+o(q)
$$
since $L r_b\to\infty$. For bounded $q$ use $T>jQ$ as well. This proves the upper inequality.

Suppose $\theta\le(\beta-\delta)r_b$. In (3) of PassageExponent keep $U'=1-\Xi+\nu$ and $\omega'=\Xi-\nu-a_0/b$ at a fixed $\nu$. Use test distance $\epsilon_b$ in place of the fixed distance in the proof there. Until $\theta+\epsilon_b$ is attained the effective coefficient at a crossing satisfies
$$
       (a'-a_0)/b\le \theta+o(r_b)
$$
because the upper threshold is within $O(\Delta/b+1/b)=o(r_b)$ of $-\Lambda$ in normalized units. For $a'\ge a_0$, the exponent of the saving in (3) there is
$$
   \frac{\Xi-\nu-a'/b}{\omega'}
          =1-\frac{a'-a_0}{b\omega'}
          \ge 1-(1-\delta/2)r_b .
$$
This bound is positive even for $r_b$ near one. The same proof by shorter clock intervals bounds the total gain, in units of $P$, through the first $q$ periods by
$$
        O\big(L^{150} b^{-\delta r_b/2}+L^{60} b^{-r_b}\big)+o_h(1)
                                    <\epsilon_b .
$$
Here $\delta Lr_b\gg L^{2/3}(\log L)^{1/3}$ and the height cutoff is taken after the base. The test distance is required before a first hit since $\theta<0.8$. This contradiction proves (1). $\square$

The [arithmetic checks](verify_relative_front.py) concern the changes of scales and exponents. The use in the exit count is in [AllRadixCount](AllRadixCount.md).
