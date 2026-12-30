# One clock for the intermediate bases

**Status.** Hand proof candidate with [rational endpoint checks](verify_middle_depth.py). For longer periods a [fixed grid](../comparison/LongPeriods.md) and [a restricted scan](../comparison/BandScan.md) complete the part from $2^{22}$. The estimates in this note use neither a list of moduli nor a list of phases.

**Theorem.** Let $2^{21}\le b<2^{27}$. For every fixed integer $e\ge0$ consider $x\mapsto x+s_b(x)+e$ on nonnegative integers with $x+e>0$. Let the shifted residues of two starts be on the same nonzero doubling cycle modulo the odd part of $b-1$, of length $\ell$. The two orbits meet, with unequal iteration counts allowed, if
$$
      \boxed{\quad \ell\le b/48,\qquad
        \text{or}\qquad b\ge2^{22}\ \text{and}\ \ell\le b/40 .\quad}
$$
All these cases use clock length $b^4$ and target height $b^5$. The final speed inequality is tested at **17 endpoints**, in addition to the scalar estimates below.

**Consequence.** From $2^{22}$ onwards the single depth rule
$$
          J=\min\{j\ge4:24\cdot3^{j-4}\ge .75(1+\log_2 b)-3\}
$$
works on every nonzero cycle. Indeed $J=4$ here. For $\ell>b/40$ and $2^{22}\le b<2^{27}$ use [LongPeriods](../comparison/LongPeriods.md) when $bf\ge2^{23}$, where $f=(b-1)/m$ and $m$ is the reduced denominator of the cycle fractions. The remaining cases have $b<2^{23}$ and $m=b-1$. Use [BandScan](../comparison/BandScan.md), including [JointBand](../comparison/JointBand.md), at those full denominators. None of these cases requires an ordered phase list. From $2^{27}$ use [CommonDepth](CommonDepth.md).

For necessity, the zero cycle and the other bases see [AllBases](AllBases.md).

## 1. The mean and the first fast coefficient

Use the negative stable lift modulo $D=b-1$ and write $\alpha_i$ for its fractions divided by $D$. Let $g_*$ be the least first coefficient of speed $b$ among the minimal rotation orbits, $c$ the least finite-peak threshold and $C$ a common early exit coefficient, as in [BandEntrance](BandEntrance.md). Put
$$
 B=2^{21},\quad \beta=\sqrt{b/B},\quad T=B\beta,\qquad
 P=b/\ell,\quad Z=P/\beta,\qquad
 d_b(P)=\tfrac12(P^2/b)^{1/3}=\tfrac12(Z^2/B)^{1/3}.
$$
The point of the second period ratio $Z$ is that both the norm estimate and the final speed comparison can be made at the smallest base, with $Z$ fixed.

With $f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor)$,
$d=\|f_0-(1/2-x)\|_\infty$ and $\lambda=\min_x\operatorname{avg}_i\{x-\alpha_i\}$, [ReflectionEnergy](../comparison/ReflectionEnergy.md) gives
$$
                     \lambda\ge1/2-d,\qquad d\le d_b(P).             \tag{1}
$$
In fact the mean square bound improves by a factor two when the phase set and its reflection are disjoint. When they coincide the squared deviation receives equal contributions from the two signs.

For $P\ge40$ we have $g_*/b>\lambda-.55/P-30/b$ by [RewardShift](../comparison/RewardShift.md) at $X=\ell/4$, with $E\le1/(4P)+(10+\log b)/b$ and jump penalty at most $r^2/(6(1-r))$ for $r=\ell/D$. The trial parameter is positive by the binary bound $\lambda\ge1/27-1/(B-1)$ below. For $b\ge2B$ and $40\le P\le48$ we also have $g_*/b>\lambda-.0102$. Use [PrimitiveReward, (2)](../comparison/PrimitiveReward.md) at $h=1/300$, $u=1/1100$, $t_0=1/4300$. Evaluate the bounds $U,V,V_2$ at $b=2B,P=40$. With $Z'$ denoting its quadratic penalty, put $X_0=2U+Z'/40$, $e_0=X_0+(10+\log(2B))/(2B)$. The check gives $V<1$ and $h+Z'+2BX_0/(2B-1)+e_0/(1-e_0)<.0102$.

### The binary estimate for $Z\ge864$

Let $q_1$ be the right sign endpoint of $Rf_0$. We claim that
$$
             \boxed{\quad g_*/b+q_1-1>.021+56.58/Z-40/b .\quad}     \tag{2}
$$
First bound the integer minimum $m(4/5)$ of [CyclicPrefix](../comparison/CyclicPrefix.md) after subtracting $\delta=1-q_1$. We seek the lower bound $A=.021+59/Z$, which is below $.09$. On $[864,1024]$ use (1) and the tangent $.85\lambda-.005$ to $3\lambda/4+\lambda^2/2$ in (1) of CyclicPrefix. At both ends $\lambda_0=1/2-d_b(P)$ gives $\min(.09,.85\lambda_0-.005)>A$. This suffices by concavity of $\lambda_0$ in $1/Z$. For $Z\ge8800$ use $\lambda\ge1/27-1/(B-1)$ from [BinaryWidth, (2)](../comparison/BinaryWidth.md) with at most 27 bits. Already $3\lambda/4>A$.

For $1024\le Z\le8800$, put $r=\lfloor\log_2 b\rfloor+1$. The first $r$ binary digits of the fractions are distinct since $2^{-r}<1/D$. Write $v_j$ for the frequency of zeros among the last $j$ zeros of each run before a one, and $v_\infty$ for the frequency of zeros. Set
$$
    c_2=2(r+1)+\binom r2,\quad
    c_3=3(r+1)+2\binom r2+\binom r3,\qquad
    L=\left\lfloor\sqrt{B\,2^{r-1}}\right\rfloor .
$$
Counting internal occurrences of $0^h1$, $1\le h\le j$, for $j=2,3$ gives
$$
        v_j\ge V_j=\frac{j-c_jZ/L}{r-1},\qquad
        v_\infty\ge U=\frac{3-(c_2+1)Z/L}{r}.                      \tag{3}
$$
Indeed there are $\binom r{i+1}+\mathbf1_{i=0}$ words with exactly $i<j$ counted occurrences. Select the last one and the zeros before it, since all these zeros are counted, or take the all-zero word. Each cyclic occurrence appears in at most $r-1$ words. For the second estimate count all zero positions using $\binom ri$ and sum the deficits below three. Use $1/\ell=Z/\sqrt{Bb}\le Z/L$.

Here are the only numerical tests on these counts, for $22\le r\le27$:
$$
  V_2>.035,\qquad .75(1/16+V_2)>A,\qquad
  .93\max(V_2,V_3)-.0081>A,\qquad .75U-U^2/7>A .
$$
Test the ends and the intersection $Z=L/(c_3-c_2)$ if interior. On each piece the left sides are affine or concave and the right side is convex.

For clarity, the low and high cases of CyclicPrefix use these tests as follows. For a representative $x<1/2$ put $u=\Pr(x<\alpha_i<1/2)$. In the only case left below $.09$, $x+u<1/8$ and the lower bound there is $.75(x+u)+(.25-2u)x+u^2$. If $x\ge1/16$ use $u\ge v_2$. Otherwise $u\ge\max(v_2,v_3)$, and $.75u+u^2\ge.93u-.0081$ by the tangent at $.09$. For $x>1/2$ put $s=\Pr(1/2<\alpha_i\le x)$. Only $s>2/3$ needs the additional estimate. There $u=1-s\ge U$, and the lower bound on the remaining term is $.75u+u^2-(1-x)\ge .75u-u^2/7$ by (4) of CyclicPrefix.

This proves $m(4/5)-\delta\ge A$. The moving-translate argument of CyclicPrefix costs at most $2.42/P+40/b$. Indeed $\lambda-.03>(1.8\ell+4)/D$. In [LatticeJump](../comparison/LatticeJump.md), $M\le2+.6\ell$, $\ell\le2^{27}/864$ and $2\log(M/6)<20$, hence its length is at most $.6\ell+30$. For $a=.6/P+30/b$ its relative loss satisfies $E/(4/5)\le a+6a/b+6/b^2$ and $E/((4/5)(1-E))<.61/P+32/b$. Since $P\ge Z$, this proves (2).

## 2. The comparison at height $b^5$

Take the unwrapped returns and launch of [DigitProfile](../comparison/DigitProfile.md) with final cost $a$, width $w$, endpoint $Q=1+a-w$, launch reduction $\tau$ and transfer error $\eta$. Use
$$
 d_-=\lfloor b(a-w-\tau-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
We prove the common early exit at $C$, the inequalities $2-d_+\le c\le C$ and for some $0\le t\le t_*$ the bounds
$$
               (C-c+N+3)/b\le W+t,\qquad
               (g_*-C)/b\ge G+\nu t .                              \tag{4}
$$
Here $N$ is a sufficient length of the string of failures to exclude. The gap estimate of [CircularReturns, Section 6](CircularReturns.md) gives $N\le543$ and $N/b\le407/T$ throughout. Indeed $D>60\cdot27^2$ and at every dyadic exponent $21\le h\le26$ the bound at $h+1$ is at most $407\sqrt{2^{h-21}}$.

We use the same scaling for the positive counts. At each level the integral estimate of [ReturnGrowth](../comparison/ReturnGrowth.md) starts the calculation for the field in use. Its formulas (4)–(5) then give the reduction numerators on $2^h\le b<2^{h+1}$ in units of $1/b$. A numerator $a_h$ is covered by $A/T$ if $a_h^2\le A^2\,2^{h-21}$. The [check](verify_middle_depth.py) makes these comparisons at six exponents.

### Matched phases through $P=256$

Use [BandEntrance, Sections 3–4](BandEntrance.md) with the empirical field, $k=4$ and
$$
 \eta_2=.5/P+20/b,\quad C_0=1+1/P+22/b,\qquad
             x=1.21/P+60/b,\quad y=2.80/P+60/b .
$$
The velocity $F$ of [ClockMatching](../comparison/ClockMatching.md) lies between the translates of $Rf_0$ by $x$ through arguments of magnitude $1.18$, and by $y$ globally. Indeed the matched displacement constant is $C_0$ by (3) there. Use speeds $2.88,5$ in the location argument. These exceed $1.18+x+1.5+d$ and $3.18+y+1.5+d$. At speed $H$ the charge $(H+.001)/(2P)+1/(4P)+H/(4P^2)+60/b$ fits $\eta_2+x$ or $\eta_2+y$ respectively.

By [ReturnMoments, Sections 2–4](../comparison/ReturnMoments.md) the drop of $F$ across a distance greater than one is at least $1/4$. The sign data of $RF$ satisfy $\bar p_2<.156$, $\bar q_2-1\ge q_0-x$, $\bar d_2<.066$. Take $g_*/b>1/2-d_b(P)-\epsilon$ using Section 1.

| $P$ | Minimum radix | $q_0$ | $\epsilon$ |
|---|---:|---:|---:|
| $[40,48]$ | $2B$ | $-.007$ | .0102 |
| $[48,56]$ | $B$ | $-.018$ | .012 |
| $[56,256]$ | $B$ | $-1/16$ | .012 |

Keep three fractional parts above $F$. The return reductions and the two-hit launch reduction may be taken as $(r_2,r_3,\tau)=(72,556,980)/T$. Thus $\bar q_2-1-r_2-r_3-\tau-52/b>-.11$. The inverse-time estimate applies since $d+y<.17$ and $.5+.156+.17<.85$.

Use $h_*=3.22/\sqrt b$, $C_0<1.026$ and $D_*\le26$ in (10) of BandEntrance. Its rate is at most
$$
                R_*=\frac{2.01\cdot1.026}{3.22\sqrt b}+\frac{52}b .
$$
The shifts $4R_*$ and $R_*+99/b$ are below $.018$ and $.007$. One can therefore take
$$
                  \eta=.5/P+6.44/\sqrt b+390/b<.018 .
$$
The argument range fits $[-3.18,3.18]$ and the upper cost including this allowance is below $.179-20/b$. The integer comparisons and the continuation at higher orders of BandEntrance apply. Its (11) gives (4) with
$$
 \begin{aligned}
  W&=2\eta+(980+407)/T+100/b,\qquad \nu=52/3,\quad t_*=.0036,\\
  G&=.5+q_0-d_b(P)-\epsilon-x-\eta-(72+556+980)/T-150/b .
 \end{aligned}                                                       \tag{5}
$$

### Direct use of the full period for $P\ge256$

Keep four fractional parts above $f_0$, as in [CommonDepth, Sections 3–4](CommonDepth.md). The unit drop gives the reductions
$$
                   (r_2,r_3,r_4)=(29,235,1357)/T,\qquad \tau=r_4 .
$$
Use factors $3,3,4$ of [InverseSeams](../comparison/InverseSeams.md). With error $28/b$, (9) of CommonDepth gives
$$
       w\le56/b+t,\quad Q\ge q_1-r_2-r_3-r_4-112/b+35t,\qquad
                          0\le t\le.181/36 .
$$
The return and straight upper comparisons hold inductively since $\lambda+q_1-1\ge1/54$ by BinaryWidth and $r_2+r_3+2r_4+112/b<1/54$. All lower costs exceed $-.11$ by $q_1>15/16$.

In [ProfileEntrance](ProfileEntrance.md) take the following transfer allowance and lower bound on $g_*/b+q_1-1$:
$$
 \begin{array}{c|c|c}
       &\eta-81/b&\mathcal L\\\hline
  Z\le864&2.617/P+.000206/\beta&7/16-d_b(P)-.55/P-30/b\\
  Z\ge864&2.865/P&.021+56.58/Z-40/b .
 \end{array}
$$
At speed $H$ use zero rate, $s=(H+.001)/(2P)$ and $U=1/(4P)+H/(4P^2)$. The uniform speed $5.2$ gives the second allowance. For the first, the argument speed in fast units is at most $(4+1/6+1/2+d)b/D<5.03$. The tangent at $Z=256$ gives
$$
                   d\le.1575\left(\frac13+\frac{2Z}{3\cdot256}\right).
$$
Substitution into $s+U$ gives the first allowance. The guards $U+(4\cdot9+1+2\cdot9^2)/b<.05$ and $w+20/b<.01$ hold throughout. The two bounds for $\mathcal L$ follow from (1) and (2) respectively.

The one-hit launch clears $1/b+.05/b^3$ from time $.96$ on by CommonDepth, Section 4. The hit takes less than $.01$ in final units and the frequency of $01$ is at least $1/54$ since each constant run has length at most 26. In the last $.06$ of a return, height at most $.05/b^3$ gives argument above $3/4$. Thus the strictly negative derivative excludes such a height at times at least $27/b^3$ short of the end. The transfer theorem of ProfileEntrance applies. Including the roundings gives (4) with
$$
 \begin{aligned}
    W&=2\eta+(1357+407)/T+100/b,\qquad \nu=35,\quad t_*=.181/36,\\
    G&=\mathcal L-3090/T-\eta-146/b .
 \end{aligned}                                                       \tag{6}
$$
Both constructions give $C\le\lceil b/3\rceil$ and $d_+/b<.179$. Together with $g_i\le\lceil b/2\rceil+8$ from [FastLines](../comparison/FastLines.md) these give the remaining size conditions of BandEntrance.

## 3. Seventeen tests for the final inequality

Use [AutomaticWeight](AutomaticWeight.md) with auxiliary scalar 17, $N_0=543$, $j=\lfloor\sqrt q/2+q/160\rfloor$ and
$$
     (q,\sigma)=(48000,.955),\quad(14000,.939),\quad(4608,.914)
$$
for (5) and the two rows of (6) respectively. In each case the fraction in (3) there is greater than $\sigma$. Set
$$
              n=\max(q,b(W+t)/\sigma).
$$
The size bounds hold since $n/b<.04$ by monotonicity, $\log(1+n)+1+1/17<17$ and $17b/(18n)>\max(13,\log q+4)$. It suffices to prove
$$
                  (n/b)\log(1+n)<G+\nu t .                         \tag{7}
$$
Test only $t=0$. Indeed $\sigma\nu>1+\log(1+.04\cdot2^{27})$ in all cases, so the left side increases more slowly than the right side.

At fixed $b$, multiply (7) by $P$. The term $PU\log(1+bU/\sigma)$ with $U=W+t$ is convex in $P$ since $U$ is affine in $1/P$ on each interval and $x\log(1+bx/\sigma)$ is convex. Equivalently, differentiating $P f(a+c/P)$ twice gives $c^2 f''(a+c/P)/P^3$. The competing term from $q$ is linear. Also $P d_b(P)$ is convex. Thus the two endpoints suffice. In the final range $Z\ge864$ use convexity in $1/Z$ directly, including zero.

At fixed $P$ put $y=\log b$. All subtractions from the constant in $G$ are convex in $y$. For the variable term on the left put
$$
          U=a+c e^{-y/2}+h e^{-y},\qquad \phi(y)=\log(1+e^y U/\sigma)
$$
with $a,c,h\ge0$. Then $\phi$ is convex as the logarithm of a sum of exponentials of affine functions. Also $0\le\phi'\le1$, $\phi>4$ since $bU>600$, and $U''\ge-U'/2$. Consequently $(U\phi)''\ge(-U')(\phi/2-2)\ge0$. The competing term $(q/b)\log(1+q)$ is convex as well.

At fixed $Z$ in the direct test, $W\le W(B)/\beta$ and $G\ge G(B)$, using $P=\beta Z$. This notation evaluates the same formulas at $b=B$. The term $(q/b)\log(1+q)$ decreases with $b$, and
$$
             \frac{W(B)}{\beta\sigma}\log(1+B\beta W(B)/\sigma)
$$
decreases with $\beta$. Thus $b=B$ suffices there. The size test $n/b<.04$ for all $t$ follows at the same endpoints using $t=t_*$.

There are twelve tests for the three matched intervals, taking both $P$ endpoints at both radix endpoints. In the direct comparison use $P=256$ at $B$ and $2^{27}$, then $Z=864$ at $B$ in the first row. The second row uses $Z=864,\infty$ at $B$. At $P=256$ the check enlarges $.000206/\beta$ to $.000206$ throughout. The smallest margins in millionths are greater than $3230,725,383$ respectively. The strict width implication of AutomaticWeight and [EntranceChain, Section 5](EntranceChain.md) now give coalescence. $\square$

**Reproduction.** Run `python -B verify_middle_depth.py` in this directory. This checks the sign endpoints, the integral growth counts, the binary estimates and (7). The combined calculation including longer periods is `python -B ../comparison/verify_interval_band.py --grid --jobs 10`. The scope of the remaining scan is in [BandScan](../comparison/BandScan.md).
