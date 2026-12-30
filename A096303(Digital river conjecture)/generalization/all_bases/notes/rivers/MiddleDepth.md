# One clock for the intermediate bases

**Status.** Hand proof candidate. The period and speed tests below use [rational endpoint bounds](verify_middle_depth.py). For longer periods a [fixed grid](../comparison/LongPeriods.md) and [a restricted scan](../comparison/BandScan.md) complete the argument. No ordered phase list is needed. These estimates have not been formalized in Lean.

**Theorem.** Let $2^{22}\le b<2^{27}$. At every fixed integer drift $e\ge0$ two nonnegative starts with $x+e,y+e>0$ meet under $n\mapsto n+s_b(n)+e$ if and only if their shifted residues lie on the same doubling cycle modulo the odd part of $b-1$. The iteration counts may differ.

Necessity follows by reducing one step modulo the odd part and cancelling a common power of two. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. For a nonzero cycle put $D=b-1$, take its negative stable lift modulo $D$, and denote its period by $\ell$. Write the phase fractions in lowest terms with common denominator $m$ and put
$$
                         b=fm+1,\qquad P=b/\ell .
$$
The clock length is $b^4$ and the target height is $b^5$ throughout. Only the following simultaneous conditions require a comparison indexed by a particular radix.
$$
              \boxed{\quad b<2^{23},\qquad m=b-1,\qquad P<40 .\quad}
$$
In particular the scan is confined to even radices. For those cases use the upper calculation of [BandScan](../comparison/BandScan.md), including [JointBand](../comparison/JointBand.md). For every other $P<40$ use [LongPeriods](../comparison/LongPeriods.md), which needs only the general convexity argument of Section 3 below from this note. The rest of the proof treats $P\ge40$.

**Consequence.** The rule $J=\min\{j\ge4:24\cdot3^{j-4}\ge .75(1+\log_2 b)-3\}$ gives the clock $b^J$ and height $b^{J+1}$ on every nonzero cycle from $2^{22}$ onwards. Indeed $J=4$ here and [CommonDepth](CommonDepth.md) applies from $2^{27}$.

## 1. Inputs for the entrance argument

Put $B=2^{22}$. Write $\alpha_i$ for the phase fractions in doubling order and set
$$
 f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor),
 \quad d=\|f_0-(1/2-x)\|_\infty,\qquad
 \lambda=\min_x\operatorname{avg}_i\{x-\alpha_i\}.
$$
As in [BandEntrance](BandEntrance.md) let $g_*$ be the least first coefficient of speed $b$, $c$ the least threshold for a finite peak, $C$ a common early exit and $N$ a sufficient length of the forbidden string of consecutive failures. The spacing estimate in [CircularReturns, Section 6](CircularReturns.md) gives $N\le543$ since $\lceil\log_2 D\rceil\le27$.

### Two estimates for the deviation

For $40\le P\le1024$ we have
$$
 \begin{aligned}
 d&\le d_b(P)=
 \begin{cases}
 \dfrac{2P}b+\dfrac{P}{\pi\sqrt b}
               \left(\log(\sqrt b/P)+1.82\right)&40\le P\le256,\\[4pt]
 x-.24x^2,\quad x=(P/(2\sqrt b))^{2/3}&256\le P\le1024 ,
 \end{cases}\\
 g_*/b&>\tfrac12-d_b(P)-
 \begin{cases}
 .0102&40\le P\le256,\\
 .55/P+30/b&256\le P\le1024 .
 \end{cases}
 \end{aligned}                                                       \tag{1}
$$
Both pairs work at 256. For $d$ use [CosetEnergy, (3)](../comparison/CosetEnergy.md) at parameter $\sqrt b/P$ in the first interval, and the second moment bound [ReturnMoments, (1)](../comparison/ReturnMoments.md) in the second.

For the first speed loss use [PrimitiveReward, (2)](../comparison/PrimitiveReward.md) with $h=1/300$, $u=1/1100$, $t_0=1/4300$. Evaluate its upper bounds $U,V,V_2$ at $b=B$, $P=40$. With $Z$ as there take $X_0=2U+Z/40$, $e_0=X_0+(10+\log B)/B$. The check gives $V<1$ and $h+Z+BX_0/(B-1)+e_0/(1-e_0)<.0102$. Use $\lambda\ge1/2-d$. For the second loss use [RewardShift](../comparison/RewardShift.md) at $X=\ell/4$, with $E\le1/(4P)+(10+\log b)/b$ and jump penalty at most $r^2/(6(1-r))$ for $r=\ell/D$. These terms fit the stated allowance already at $P\ge40$.

### A single affine bound for $P\ge1024$

Let $q_1$ be the right sign endpoint of $Rf_0$. We claim
$$
 \boxed{\quad \lambda\ge z=\frac1{28}+\frac{76}{P},\qquad
        g_*/b+q_1-1>.02535+\frac{62.18}{P}-\frac{40}b .\quad}       \tag{2}
$$
Put $r=\lfloor\log_2 b\rfloor+1$ and $T=10000\cdot2^{r-23}$. The first $r$ bits of the fractions are distinct since they are separated by at least $1/D>2^{-r}$. Let $v_j$ be the frequency of zeros among the last $j$ zeros before a one, counting a shorter run in full, and $v_\infty$ the frequency of all zeros. Set
$$
         c_2=2(r+1)+\binom r2,\qquad
         c_3=3(r+1)+2\binom r2+\binom r3 .
$$
Counting the internal occurrences of $0^h1$, $1\le h\le j$, for $j=2,3$ gives
$$
       (r-1)v_j\ge j-c_j/\ell,\qquad
                 r v_\infty\ge j+1-(c_j+1)/\ell .                    \tag{3}
$$
Indeed the number of words with exactly $i<j$ internal occurrences is $\binom r{i+1}+\mathbf1_{i=0}$. Choose the last one and the preceding zeros, all of which must be counted, or take the all-zero word. Each cyclic occurrence appears in at most $r-1$ words. Sum the deficits below $j$ to get the first bound. For the second count all zero positions using $\binom ri$ and the deficit below $j+1$.

Since $1/\ell\le P/2^{r-1}$, (3) gives $v_3\ge z$, $v_\infty>.123$ through $P=2048$, and $v_2\ge z$, $v_\infty>.075$ from there through $T$. Only endpoints are required by convexity of $1/P$, for $23\le r\le27$. For $P\ge T$, [BinaryWidth, (2)](../comparison/BinaryWidth.md) gives $\lambda\ge1/r-1/(2^{r-1}-1)>z$.

Take a minimizing representative $x$.

* For $x<1/2$ we have $\lambda=x+\Pr(x<\alpha_i<1/2)$. Through $P=2048$ and $x\le1/16$ this counts at least $v_3$. For $1/16<x\le1/8$ it counts at least $v_2\ge2v_3/3$ in addition to $x$. In the second range of $P$ simply use $v_2$ through $1/8$. For $x>1/8$ the first term suffices.
* For $x>1/2$ write $s=\Pr(1/2<\alpha_i\le x)$ and $u=1-s$. If $s\le2/3$, the six prefix bounds in [CyclicPrefix](../comparison/CyclicPrefix.md) give $\lambda=x-s\ge1/8$. Otherwise $u\ge v_\infty$. With $1/(k+1)\le u<1/k$ we have $\lambda\ge u-1/(2(2^k-1))\ge u-8u^2/7$ by (4) there. Through $P=2048$ use $.123-1/126$ for $u\le1/7$ and evaluate $u-8u^2/7$ at $1/7$ above that cut. In the second range use $.075-1/1022$ through $u=.1$ and the quadratic at $.1$ thereafter. These bounds exceed the respective maxima of $z$.

Use exponent $4/5$ in CyclicPrefix. Its moving-translate argument gives
$$
       g_*/b+q_1-1>\min(.09,.75\lambda+\lambda^2/2)-2.42/P-40/b .
$$
The trial parameter is positive since $\lambda-.03>(1.8\ell+4)/D$. In [LatticeJump](../comparison/LatticeJump.md), $M\le2+.6\ell$, $\ell\le2^{27}/1024$ and $2\log(M/6)<20$, so $A\le .6\ell+30$. With $a=.6/P+30/b$ the potential error satisfies $E/(4/5)\le a+6a/b+6/b^2$ and $E/((4/5)(1-E))<.61/P+32/b$. Thus the same losses suffice. Take the tangent $.85z-.005$ at $.1$ after decreasing $\lambda$ to $z$. This tangent is below $.09$ and yields (2).

## 2. The comparison at height $b^5$

Use an unwrapped return and launch of [DigitProfile](../comparison/DigitProfile.md) with final cost $a$, rounded width $w$, endpoint $Q=1+a-w$, launch reduction $\tau$ and transfer error $\eta$. Set
$$
 d_-=\lfloor b(a-w-\tau-\eta)-32\rfloor,\quad
 d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
We give the estimates proving early exit at $C$, $2-d_+\le c\le C$, and for some $0\le t\le t_*$,
$$
     (C-c+N+3)/b\le W+t,\qquad (g_*-C)/b\ge G+\nu t .              \tag{4}
$$
Both constructions have $C\le\lceil b/3\rceil$ and $d_+/b<.179$. Together with $g_i\le\lceil b/2\rceil+8$ from [FastLines](../comparison/FastLines.md) these give the other size conditions of [BandEntrance, Section 1](BandEntrance.md).

### Match the phases when $40\le P\le256$

Use the empirical velocity comparison of BandEntrance, Sections 3–4, with a single drop of $1/4$. Take
$$
 \eta_2=.5/P+20/b,\quad C_0=1+1/P+22/b,\qquad
                  x=1.21/P+60/b,\quad y=2.80/P+60/b .
$$
The velocity $F$ of [ClockMatching](../comparison/ClockMatching.md) lies between the translates of $Rf_0$ by $x$ for arguments of magnitude at most $1.18$, and by $y$ globally. Indeed the matched displacement constant is $C_0$ by (3) there. In the location argument of BandEntrance use speeds $2.88$ and $5$. These exceed the respective bounds $1.18+x+1.5+d$ and $3.18+y+1.5+d$ with room for limits. At speed $H$ the full-period charge $(H+.001)/(2P)+1/(4P)+H/(4P^2)+60/b$ fits $\eta_2+x$ or $\eta_2+y$, respectively.

By [ReturnMoments, Sections 2–4](../comparison/ReturnMoments.md) the drop of $F$ across any distance greater than one is at least $1/4$. The sign data of $RF$ satisfy
$$
        \bar p_2<.142,\qquad
        \bar q_2-1\ge q_0-x,\qquad \bar d_2<.066 ,
        \qquad q_0=
        \begin{cases}
        -.007&40\le P\le48,\\
        -1/16&48\le P\le256 .
        \end{cases}
$$
The construction is the same in the two intervals. The sharper lower bound near 40 follows by comparing two areas of $Rf_0$.

Keep three fractional parts after taking this velocity. Formula (9) of BandEntrance with $k=4$ gives the simultaneous bounds
$$
                      b(r_2,r_3,\tau)\le(195,1160,2124)
$$
coordinatewise on the five dyadic intervals. Hence $\bar q_2-1-r_2-r_3-\tau-52/b>-.11$ and the two-hit launch is available. The inverse-time estimate applies since $d+y<.17$ and $.5+.142+.17<.85$.

Use $h_*=3.22/\sqrt b$, $C_0<1.026$ and $D_*\le26$ in (10) there. Its rate is at most
$$
 R_*=\frac{2.01\cdot1.026}{3.22\sqrt b}+\frac{52}b .
$$
The shifts $4R_*$ and $R_*+99/b$ are below $.018$ and $.007$. Consequently we can take
$$
                   \eta=.5/P+6.44/\sqrt b+390/b<.016 .
$$
The argument range fits $[-3.18,3.18]$ and the upper cost including this allowance is below $.179-20/b$. The integer comparisons and continuation at higher orders of BandEntrance apply. By (1) above and (11) of BandEntrance, (4) holds with
$$
 \begin{aligned}
       W&=2\eta+(2124+643)/b,\qquad
                    \nu=52/3,\quad t_*=.0036,\\
       G&=.5+q_0-d_b(P)-.0102-x-\eta-(195+1160+2124+150)/b .
 \end{aligned}                                                       \tag{5}
$$

### Use the full period directly when $P\ge256$

Keep four fractional parts above $f_0$ as in [CommonDepth, Sections 3–4](CommonDepth.md). Put
$$
        T=(B b^3)^{1/4},\qquad
       (r_2,r_3,r_4)=(150,600,3072)/T,\qquad \tau=r_4 .
$$
Here is the verification for all $b$ at once. On each dyadic interval $[2^i,2^{i+1}]$, $22\le i\le26$, take the two halves. On a half $[l,h]$ use the one-hit count of DigitProfile, Section 6, in units $1/l$ at depth $i-6$ with 32 subdivisions. The first gain is $s/(2+s)$ through one as in [AlignedEntrance](AlignedEntrance.md). The counts satisfy $(s+n+1)/l+2/(l-1)<r_j(h)$ at each stage, with the tested reduction $s$ in grid units and $n<l/100$. The count at the left end remains sufficient at the right-end reduction and hence throughout. Use the factors $3,3,4$ of [InverseSeams](../comparison/InverseSeams.md). With $\varepsilon=28/b$, (9) of CommonDepth gives
$$
     w\le56/b+t,\quad
     Q\ge q_1-r_2-r_3-r_4-112/b+35t,\qquad
                           0\le t\le .181/36 .
$$
The return and straight upper comparisons hold inductively since $\lambda+q_1-1\ge1/54$ by BinaryWidth and $r_2+r_3+2r_4+112/b<1/54$. All lower costs exceed $-.11$ by $q_1>15/16$.

In [ProfileEntrance](ProfileEntrance.md) we can take the following transfer allowance.
$$
 \eta=81/b+
       \begin{cases}
          2.63/P+1/5120&256\le P\le1024,\\
          2.865/P&P\ge1024 .
       \end{cases}
$$
To see this, at speed $H$ use zero rate, $s=(H+.001)/(2P)$ and $U=1/(4P)+H/(4P^2)$. The uniform speed $5.2$ gives the second allowance. For the first, the speed of the unwrapped argument in fast units is at most $(4+1/6+1/2+d)b/D$ by the affine comparison. In (1), with $y=P/256$ we have $x\le.1575 y^{2/3}$. The tangent at $y=1$ to $.1575 y^{2/3}-.24(.1575 y^{2/3})^2$ gives $d\le.055+.098y$, and also $d<.36$ by evaluation at 1024. Hence we may take
$$
                    H=\min(5.04,4.726+.098y).
$$
This gives $s+U\le2.63/P+1/5120$. The two guards $U+(4\cdot9+1+2\cdot9^2)/b<.05$ and $w+20/b<.01$ hold throughout.

The one-hit launch clears $1/b+.05/b^3$ from time $.96$ on by CommonDepth, Section 4. Here the hit takes less than $.01$ in the final units and the frequency of $01$ is at least $1/54$ since each constant run has length at most 26. In the last $.06$ of a return, height at most $.05/b^3$ gives argument above $3/4$, so the strictly negative derivative excludes such a height at times at least $27/b^3$ short of the end. Thus the transfer theorem of ProfileEntrance applies.

By (1)–(2) and $q_1>15/16$, use the lower bound on $g_*/b+q_1-1$ given by
$$
 \mathcal L=
  \begin{cases}
    7/16-d_b(P)-.55/P-30/b &256\le P\le1024,\\
    .02535+62.18/P-40/b&P\ge1024 .
  \end{cases}
$$
Including both roundings, we obtain (4) with
$$
 \begin{aligned}
       W&=2\eta+3072/T+643/b,\qquad \nu=35,\qquad t_*=.181/36,\\
       G&=\mathcal L-6894/T-\eta-146/b .
 \end{aligned}                                                       \tag{6}
$$

## 3. Why 32 endpoint tests suffice

Use [AutomaticWeight](AutomaticWeight.md) with auxiliary scalar $17$, $N_0=543$, $j=\lfloor\sqrt q/2+q/160\rfloor$, and
$$
 (q,\sigma)=(60000,.958)\quad\text{in (5)},\qquad
 (q,\sigma)=(10240,.934)\quad\text{in (6)} .
$$
In each case (3) there gives a fraction strictly greater than $\sigma$. Set
$$
             U=W+t,\qquad n=\max(q,bU/\sigma).
$$
We have $n/b<.04$ by monotonicity, so $\log(1+n)+1+1/17<17$ and $(17/18)b/n>\max(13,\log q+4)$. It remains to check
$$
                 (n/b)\log(1+n)\le G+\nu t .                       \tag{7}
$$

At fixed $b,P$ the left side is convex in $t$. Next, at fixed $b,t$ multiply (7) by $P$. The term $PU\log(1+bU/\sigma)$ is convex in $P$ since $U$ is affine in $1/P$ and $x\log(1+bx/\sigma)$ is convex. Equivalently, differentiating $P f(a+c/P)$ twice gives $c^2 f''(a+c/P)/P^3$. The competing term from $q$ becomes linear. Both formulas for $P d_b(P)$ are convex where used. For the power bound this follows from $x\le.4$ and $10-28\cdot.24x>0$. Thus only interval endpoints are needed. On $P\ge1024$ use convexity in $1/P$ directly, including zero.

Finally fix $P,t$ and put $y=\log b$. Both bounds $d_b(P)$ are convex in $y$ on their ranges since $\log(\sqrt b/P)+1.82>2$ in the first case and $1-.96x>0$ in the second. The other subtractions in $G$ use nonnegative multiples of $1$, $e^{-y/2}$, $e^{-3y/4}$ or $e^{-y}$. The competing term $(q/b)\log(1+q)$ is convex. To see the same for the variable part let
$$
         U=a+c e^{-y/2}+g e^{-3y/4}+h e^{-y},\qquad
                   \phi(y)=\log(1+e^y U/\sigma)
$$
with $a,c,g,h\ge0$. Then $\phi$ is the logarithm of a sum of exponentials of affine functions, hence convex by Cauchy–Schwarz. We have $0\le\phi'\le1$, $\phi>4$ since $bU\ge600$, and $U''\ge-U'/2$. Consequently
$$
             (U\phi)''\ge(-U')(\phi/2-2)\ge0 .
$$
This proves convexity of the left side of (7) minus the right side in $\log b$.

Use both endpoints of $[B,32B]$, both ends of the $t$ interval and the successive pairs of endpoints $40,48,256,1024,\infty$ in $P$. The [rational computation](verify_middle_depth.py) gives a margin greater than $.000741$ in (7) throughout. The strict width implication of AutomaticWeight and [EntranceChain, Section 5](EntranceChain.md) now give the claimed coalescence. $\square$

**Reproduction.** For (7) alone run `python -B verify_middle_depth.py` in this directory. The script also verifies the return counts, the two weight fractions, the bounds for the binary words and the other scalar estimates above. For the combined calculation including long periods run `python -B ../comparison/verify_interval_band.py --upper --jobs 10`. The scope of the remaining scan is described in [BandScan](../comparison/BandScan.md).
