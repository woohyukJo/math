# A meeting criterion in every integer base from $2^{23}$

**Status.** Hand proof candidate with finite integer and rational calculations. The new finite part concerns only the range $2^{23}\le b<3\cdot2^{22}$ and uses one set of estimates per radix for all full-denominator labels together. The proof for the unbounded drifts, starting values and iteration counts is mathematical. This extension has not been formalized in Lean.

**Theorem.** Let $b\ge2^{23}=8\,388\,608$ be an integer and write $b-1=2^\alpha m$ with $m$ odd. Denote the sum of the digits of $x$ in base $b$ by $s_b(x)$ and put $T_e(x)=x+s_b(x)+e$ at any fixed integer $e\ge0$. For integers $x,y\ge0$ with $x+e,y+e>0$,
$$
     \boxed{\quad
     T_e^i(x)=T_e^j(y)\text{ for some }i,j\ge0
       \quad\Longleftrightarrow\quad
                 x+e\equiv 2^k(y+e)\pmod m
                         \text{ for some } k\ge0 .\quad}
$$

Reduction modulo $m$ gives necessity since $T_e(x)+e\equiv2(x+e)$ and doubling is invertible. For sufficiency use [ThreeQuarters](ThreeQuarters.md) from $3\cdot2^{22}$. Write $B=2^{23}$ and suppose $B\le b<3B/2$. The reduced denominator of the prescribed cycle is $m_0=m/\gcd(m,x+e)$. Use [ReducedDenominators](ReducedDenominators.md) if $m_0<b-1$, since then $m_0\le(b-1)/2\le b^2/2^{24}$. In particular this covers all odd radices in the interval. For the remaining label $m_0=m=b-1$ and $x+e$ is a unit modulo $m$. Use [OuterPeriods](OuterPeriods.md) if $\ell=\operatorname{ord}_m(2)$ satisfies $\ell\le b/40$ or $\ell\ge b/3$.

It remains to prove sufficiency for even $b$ with
$$
                        3<P=b/\ell<40,\qquad m=b-1 .
$$
The key estimate is (1) of [PhaseEnergy](../comparison/PhaseEnergy.md). At each time frequency the spatial Fourier coefficients share one squared norm over their doubling orbits. This allows all the labels at one radix to be handled together. [PhaseGrid](../comparison/PhaseGrid.md) computes the required upper bounds on 995,957 radices in the interval.

## 1. From the phase mean to the return

Use the negative stable lift and the field $f$ from PhaseEnergy. Write $d,d_s$ for its errors relative to $1/2-z$ and its slope, and $d_0$ for the error of the original field. From the full means alone we have $d<.015$, $d_s<.86$. In particular $f$ satisfies the monotonicity and affine hypotheses of [LayeredProfile, Section 1](../comparison/LayeredProfile.md). Use $p_j,q_j,d_j=1+p_j-q_j$ for its iterated sign data, beginning with $G_1=Rf$.

The comparison with the uniform field gives
$$
   .066<p_1<.097,\qquad
        .111<d_1<.135,\qquad q_1>.92 .
$$
For the width use $u-\log(1+u)$ at $u=.581-2d$ and $.582+2d$. Thus $(.082+d,.92)$ is in the zero interval of $G_1$, as used in PhaseGrid. We also have
$$
         p_2<.047,\qquad q_2-1>.0163-d,\qquad
                     d_2\le d_1(1+2d)/4<.066 .                    \tag{1}
$$

For the drop of $G_1$ take $L=1+(1-2d)/(.582+2d)$. As in [CoupledRange, Section 3.1](CoupledRange.md), at distance $s$ from each respective sign endpoint, the conditions
$$
       (L^j-1)s>1,\qquad L^{j-1}(1.581-2d)s>1+s-d_1
$$
give magnitude at least $1/j$ on the positive and negative sides. Use $(j,s)=(3,.096),(6,.006)$. The two radii sum to less than $d_1$. For opposite weak signs either one large radius is exceeded or both small ones are exceeded. For equal strict signs use $1/2-d>1/3$. Thus
$$
                G_1(z)-G_{1,-}(z+1+\theta)\ge1/3\quad(\theta>0).
$$

Use the [DigitProfile](../comparison/DigitProfile.md) construction with input $G_1$ and three higher fractional parts, $a_1=p_2$, $Q_1=q_2$, $w_1=d_2$. The first positive gain is $\min(z,1/2)/5$ by [SignedEntrance, Section 6](SignedEntrance.md). Use the two-hit tests of OuterPeriods at depth 20 and reduction $r=.000178$ for both returns and the last launch. For the negative motion use the four-cell estimate of CoupledRange, Section 3.2. Its seed $.066$ and velocity intercept $.85$ suffice since $.5+p_2+d<.85$ and $p_2\ge q_2-1$. This gives for some $t\in[0,t_*]$, $t_*=.066\cdot3/55$,
$$
       w_3\le52/B+t,\qquad Q_3\ge q_2-2r-52/B+(52/3)t .             \tag{2}
$$
The construction is valid at each step by $.0163-d>3r+52/B$, which keeps the lower cost positive even at the last launch. At the signed line argument $a_3-r-1$ the velocity is at least one, by $a_3\le p_2<.047$ and the affine bounds.

## 2. Transfer to the integer clock

On each of the rectangles in PhaseGrid use its own charge $C_{\rm sp}$ and the displacement bound of PhaseEnergy, (4). In [ReflectedWindows](../comparison/ReflectedWindows.md) use $h=2.72/\sqrt b$ and speed bound $3.62$ as in OuterPeriods. The arguments of the order-two comparison have magnitude at most $3.07$, using (1), (2) and the lowest clock fraction at a mismatch as in [ThreeDigits, Section 2](ThreeDigits.md). In fact $3.07+.5+d<3.60$, and the factor $b/(b-1)$ fits the stated speed bound. The displacement allowance $1.013$ is covered by the same transfer with rate and shifts
$$
 R_*=(1.014\cdot3.62/(2h)+460)/b,\qquad
              \rho=3R_*,\qquad g_0=R_*+711/b .
$$
Here $bh/3.62>2000$, $\rho<.003$ and $g_0<.001$. Thus use
$$
        \eta=\frac1{240}+\frac{C_{\rm sp}+5.44}{\sqrt b}+
                              \frac{2860}b .                        \tag{3}
$$

For target $b^5$ and clock period $b^4$ take
$$
 d_-=\lfloor b(a_3-w_3-r-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a_3+\eta)+8\rceil,\qquad C=1-d_- .
$$
These are the costs of CoupledRange, (1). The upper periodic return, reversed return and signed launch are those of Section 4 there. The line duration $w_3+20/b$ is below $.01$, leaving the two-hit reserve at the shortened end. The recovery and upper induction inequalities $16b^3+1<20b^3$ and $505b<b^4/4$ hold. Thus the common early exit at $C$ and the bounds $2-d_+\le c_i\le C$ on each finite-peak threshold follow exactly as there.

## 3. The entrance test

Use the notation $c=\min_i c_i$, $g_*=\min_i g_i$ and $U=C-c+N+3$ of [OrbitWeights](OrbitWeights.md), where $N\le1392$ by [CircularReturns](CircularReturns.md). From $d_++10<.18b$ and $g_i\le\lceil b/2\rceil+8$ we obtain the required size bounds, including $g_i-c<.68b$. We have $g_*/b>.5-d_0-\beta$ with $\beta=.0244$ by [JoinedWindows](../comparison/JoinedWindows.md), taking the better full-period estimate of [RewardShift](../comparison/RewardShift.md) from $P=4$ when available.

On each radix interval $[b_-,b_+)$ and period-ratio interval $[P_0,P_1)$ use the bounds of PhaseGrid. Estimate $\eta$ in (3) at $b_-$ using $\lfloor\sqrt{b_-}\rfloor$ in the denominator. Set
$$
       G=.5163-d_0-d-\beta-3r-\eta-120/b_-,\qquad
       W=\max(.029,r+2\eta+1500/b_-).
$$
The losses $52/B$ in (2) may use $52/b_-$, since the height and time roundings in that inequality are at the actual radix. Hence
$$
            (g_*-C)/b\ge G+(52/3)t,\qquad U/b\le W+t .
$$

Apply the variant of OrbitWeights in OuterPeriods, Section 1, at $\sigma=.970$ with $\lambda_0=\sigma/(b(W+t))$. It suffices to check
$$
 \begin{split}
   250000\sigma&\le b_-W,\qquad 20(W+t_*)\le\sigma,\\
     \log(1+b_+W/\sigma)&<\sigma G/W,\qquad
          1+\log(1+b_+(W+t_*)/\sigma)<(52/3)\sigma .
 \end{split}
$$
The last inequality bounds the derivative of $z\log(1+b_+z/\sigma)$ throughout the needed interval. The 78 tests in PhaseGrid pass with the first logarithmic difference above $.0269$. This proves the theorem. $\square$

**Reproduction.** Run [the sign and transfer checks](verify_all_periods_23.py), then the full command in [PhaseGrid](../comparison/PhaseGrid.md). The latter includes the 78 entrance tests. The two outer ranges use the separate checks given in OuterPeriods.
