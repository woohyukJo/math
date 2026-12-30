# One clock for the intermediate bases

**Status.** Hand proof candidate with [rational checks](verify_middle_depth.py) and a [long-period estimate](../comparison/LongPeriods.md). The proof does not enumerate ordered phase lists. Its only scan of reduced denominators in the indicated range is for $bf<6400^2$ and $\ell>b/40$, with $f$ defined below. The comparisons have not been formalized in Lean.

**Theorem.** Let $2^{23}\le b<2^{27}$. At any fixed integer drift $e\ge0$ two nonnegative starts with $x+e,y+e>0$ meet under $n\mapsto n+s_b(n)+e$ if and only if their shifted residues lie on the same doubling cycle modulo the odd part of $b-1$. The iteration counts may differ.

Necessity follows by reducing one step modulo the odd part and cancelling a common power of two. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. For a nonzero cycle let $\ell$ be its period, $m$ its reduced denominator and $b=fm+1$. For $\ell>b/40$ use [LongPeriods](../comparison/LongPeriods.md), which uses only the general width test and the convexity argument of Section 3 below from this note. The remainder of the proof treats $\ell\le b/40$ without enumerating radices, denominators or cycles.

The clock length is $b^4$ and the target height is $b^5$ throughout. The comparison argument has two forms, as in [CommonDepth](CommonDepth.md) at depth four. The only change of estimate within the direct comparison is a lower bound on the first fast coefficient.

**Consequence.** The rule $J=\min\{j\ge4:24\cdot3^{j-4}\ge .75(1+\log_2 b)-3\}$ gives the clock $b^J$ and height $b^{J+1}$ on every nonzero cycle from $2^{23}$ onwards. Indeed $J=4$ here and CommonDepth applies from $2^{27}$. For $b\ge40\,960\,000$ even the longest periods use no denominator scan since $bf\ge6400^2$. Fixed numerical bounds, including the frequency estimates, are still needed.

## 1. Inputs for the entrance argument

Put $B=2^{23}$, $D=b-1$ and $P=b/\ell$. Let $\alpha_i$ be the stable representatives of the negative of the cycle divided by $D$, in doubling order. Write
$$
 f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor),
 \quad d=\|f_0-(1/2-x)\|_\infty,\qquad
 \lambda=\min_x \operatorname{avg}_i\{x-\alpha_i\}.
$$
As in [BandEntrance](BandEntrance.md) let $g_*$ be the least first coefficient of speed $b$, $c$ the least threshold for a finite peak, $C$ a common early exit and $N$ a sufficient length of the forbidden string of consecutive failures. We use $N\le1700$ by [CircularReturns, (2)](CircularReturns.md), with $\lfloor\log_2 b\rfloor+1\le27$.

For $40\le P\le1280$ we have
$$
 \begin{aligned}
 d&\le d_b(P)=\frac{2P}b+\frac{P}{\pi\sqrt b}
               \left(\log(\sqrt b/P)+1.82\right),\\
 g_*/b&>\tfrac12-d_b(P)-.55/P-30/b .                             \tag{1}
 \end{aligned}
$$
Use [CosetEnergy, (3)](../comparison/CosetEnergy.md) at $h=\sqrt b/P$, since $1/(30h^2)<.01$. The speed estimate is [BandEntrance, (5)](BandEntrance.md) before subtracting the first endpoint loss. In [RewardShift](../comparison/RewardShift.md) take $X=\ell/4$, $E\le1/(4P)+(10+\log b)/b$, and bound the jump penalty by $r^2/(6(1-r))$ with $r=\ell/D$. The constants in (1) suffice up to $16B$.

### A single affine bound for all $P\ge1280$

For the original field let $q_1$ be the upper sign endpoint after one rotation. We claim
$$
 \boxed{\quad \lambda\ge\frac1{36}+\frac{84}{P},\qquad
        g_*/b+q_1-1>.020+\frac{66.85}{P}-\frac{40}b .\quad}         \tag{2}
$$
For the first inequality use the first 27 binary digits of each fraction. These words are distinct, since the fractions are separated by at least $1/D>2^{-27}$. Let $v_j$ be the frequency of zeros among the last $j$ zeros before a one, counting a shorter run in full. Write $v_\infty$ for the proportion of all zeros. The argument of [AllPeriods22, Section 4](AllPeriods22.md) gives
$$
    v_3\ge(3-3711/\ell)/26,\qquad v_2\ge(2-407/\ell)/26,\qquad
                  v_\infty\ge(3-408/\ell)/27 .                    \tag{3}
$$
Indeed, the number of words with exactly $i<j$ internal occurrences of $0^h1$, $1\le h\le j$, is $\binom{27}{i+1}+\mathbf1_{i=0}$. Choose the last one and the preceding zeros, since every such zero is counted, or take the all-zero word. Each cyclic occurrence appears in at most 26 words. Sum the deficits below $j$ to obtain the first two bounds. For the last, count all zero positions using $\binom{27}{i}$ and the deficit below three.

Let $z=1/36+84/P$. When $1280\le P\le2048$, (3) gives $v_3\ge z$. When $2048\le P\le10000$ it gives $v_2\ge z$. In each comparison replace $1/\ell$ by $P/B$ and check the endpoints by convexity of $1/P$. Take a minimizing representative $x$ in the definition of $\lambda$.

* For $x<1/2$ we have $\lambda=x+\Pr(x<\alpha_i<1/2)$. For $x\le1/16$ this counts at least $v_3$. For $1/16<x\le1/8$ it counts at least $v_2\ge2v_3/3$ in addition to $x$. In the second range of $P$ simply use $v_2$ through $1/8$. For $x>1/8$ the first term suffices.
* For $x>1/2$ write $s=\Pr(1/2<\alpha_i\le x)$ and $u=1-s$. If $s\le2/3$, the six prefix bounds in [CyclicPrefix](../comparison/CyclicPrefix.md) give $\lambda=x-s\ge1/8$. Otherwise (4) there gives $\lambda\ge u-8u^2/7$, increasing for $u\le1/3$. Use $u\ge v_\infty$ and evaluate the lower bound in (3) at the larger endpoint of each range. The result exceeds $z$ at the smaller endpoint.

Above 10000, [BinaryWidth, (2)](../comparison/BinaryWidth.md) gives $\lambda\ge1/27-1/(2^{23}-1)>z$. This proves the first inequality.

Use exponent $4/5$ in CyclicPrefix. Its moving-translate argument gives
$$
       g_*/b+q_1-1>\min(.09,.75\lambda+\lambda^2/2)-2.42/P-40/b .
$$
Here are the size checks extending that argument to our upper limit. Its parameter $\mu$ is positive by $\lambda-.03>(1.8\ell+4)/D$. In [LatticeJump](../comparison/LatticeJump.md), $M\le2+.6\ell$, $\ell\le16B/1280$ and $2\log(M/6)<20$, so $A\le .6\ell+30$. With $a=.6/P+30/b$ the potential error satisfies $E/(4/5)\le a+6a/b+6/b^2$ and $E/((4/5)(1-E))<.61/P+32/b$. Thus the stated losses suffice. Take the tangent $.825z-.075^2/2$ at $.075$ after decreasing $\lambda$ to $z$. This tangent is below $.09$ and yields (2).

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

Use the empirical velocity comparison of BandEntrance, Sections 3–4, with $k=6$. For clarity we give all changes of bounds. At $d\le d_b(P)<.12$ take
$$
 \eta_2=.5/P+20/b,\quad C_0=1+1/P+22/b,\quad
 x=1.30/P+60/b,\qquad y=2.80/P+60/b .
$$
The velocity $F$ of [ClockMatching](../comparison/ClockMatching.md) is between the translates of $Rf_0$ by $x$ for arguments of modulus at most $1.26$ and by $y$ everywhere. Indeed the matched displacement constant is $C_0$ by (3) there. For the location use the full-period estimate of BandEntrance at speeds 3 and 5. These exceed the respective bounds $1.26+x+1.5+d$ and $3.18+y+1.5+d$. Its charge $(H+.001)/(2P)+1/(4P)+H/(4P^2)+60/b$ fits $\eta_2+x$ and $\eta_2+y$ respectively. There is room to take limits at both cuts.

To verify (8) of BandEntrance set
$$
 u=.581-2d,\quad v=.582+2d,\quad l=1.582/v,\quad A(s)=s-\log(1+s).
$$
Use radii $R_j=\max(1/(l^j-1),1/((1+u)l^{j-1}-1))$, slightly enlarged. The required bounds are
$$
 \begin{aligned}
 R_6&<.1,\quad R_6+R_{12}+2x<A(u),\quad .5-d-2y>1/6,\quad d+y<.17,\\
 \min(.181,A(v))+2x&<.209,\qquad 1+2d+2y<1.262,\qquad
                              .209\cdot1.262/4<.066 .
 \end{aligned}
$$
Use $b=B$ for upper bounds. The functions $d_B(P),x,y$ are convex in $\log P$ on this interval. The radii are increasing convex functions of $d$ since $1/l$ is increasing affine and $1/(1+u)$ is increasing convex. In each radius write the two entries as $s/(1-s)$ at $s=l^{-j},l^{1-j}/(1+u)$ respectively. Use the tangent to $A(u)$ at $.4$ from below. For the upper width use $A(v)$ through 128 and $.181$ thereafter. Thus only endpoints suffice. The expansion through radius $.1$ uses $1/6+.1<.5-d$. By [CoupledRange, Section 3](CoupledRange.md) the drop is at least $1/6$ and the sign data of $RF$ satisfy
$$
   \bar p_2\le .031408+d+x<.157,\quad
   \bar q_2-1\ge .0163-d-x,\qquad \bar d_2<.066 .
$$

Keep three fractional parts after taking this velocity. Formula (9) of BandEntrance with $k=6$ gives the simultaneous bounds
$$
                     b(r_2,r_3,\tau)\le(259,1471,2682)
$$
coordinatewise on the four dyadic intervals. Hence $\bar q_2-1-r_2-r_3-\tau-52/b>-.11$ by the same endpoint check, and the two-hit launch is available. The inverse-time estimate applies since $.5+.157+.17<.85$.

Use $h_*=3.8/\sqrt b$, $C_0<1.026$ and $D_*\le26$ in (10) there. Its rate is at most
$$
 R_*=\frac{2.01\cdot1.026}{3.8\sqrt b}+\frac{52}b .
$$
The shifts $6R_*$ and $R_*+99/b$ are below $.018$ and $.007$. Consequently we can take
$$
                   \eta=.5/P+7.61/\sqrt b+490/b<.016 .
$$
The argument range fits $[-3.18,3.18]$ and the upper cost including this allowance is below $.179-20/b$. The integer comparisons and continuation at higher orders of BandEntrance apply. By (1) above and (11) of BandEntrance, (4) holds with
$$
 \begin{aligned}
       W&=2\eta+(2682+1800)/b,\qquad
                    \nu=52/3,\quad t_*=.0036,\\
       G&=.5163-2d_b(P)-.55/P-x-\eta-(259+1471+2682+150)/b .
 \end{aligned}                                                       \tag{5}
$$

### Use the full period directly when $P\ge256$

Keep four fractional parts above $f_0$ as in [CommonDepth, Sections 3–4](CommonDepth.md). Take
$$
   (r_2,r_3,r_4)=(70,432,2534)/B,\qquad \tau=r_4 .
$$
Use the one-hit counts of DigitProfile, Section 6, in units of $1/B$, at depth 18 with 32 subdivisions. The first gain is $s/(2+s)$ through one as in [AlignedEntrance](AlignedEntrance.md). The three values of $\min(s+n+1)$ in grid units are $67,429,2531$. These counts apply to every $b\ge B$ and leave room for $2/D$. The three width factors are $3,3,4$ by [InverseSeams](../comparison/InverseSeams.md). With $\varepsilon=28/b$, (9) of CommonDepth gives
$$
     w\le56/b+t,\quad
     Q\ge q_1-r_2-r_3-r_4-112/b+35t,\qquad
                           0\le t\le .181/36 .
$$
The return and straight upper comparisons hold inductively since $\lambda+q_1-1\ge1/54$ by BinaryWidth, whereas $r_2+r_3+2r_4+112/b<1/54$. All lower costs exceed $-.11$ by $q_1>15/16$.

For [ProfileEntrance](ProfileEntrance.md) take $H=5.2$, zero rate and
$$
 s=(H+.001)/(2P),\quad U=1/(4P)+H/(4P^2),\qquad
                 \eta=2.865/P+81/b .
$$
Indeed $s+U\le2.865/P$ and $U+(4\cdot9+1+2\cdot9^2)/b<.05$. The one-hit launch clears $1/b+.05/b^3$ from time $.96$ on by the argument in CommonDepth, Section 4. Here the hit takes less than $.01$ in the final units and the frequency of $01$ is at least $1/54$ because each constant run has length at most 26. In the last $.06$ of a return, height at most $.05/b^3$ gives argument above $3/4$, so the same strictly negative derivative excludes such a height at times at least $27/b^3$ short of the end. We also have $w+20/b<.01$. Thus the transfer theorem of ProfileEntrance applies.

By (1)–(2) and $q_1>15/16$, use the lower bound on $g_*/b+q_1-1$ given by
$$
 \mathcal L=
  \begin{cases}
    7/16-d_b(P)-.55/P-30/b & 256\le P\le1280,\\
    .020+66.85/P-40/b & P\ge1280 .
  \end{cases}
$$
Either bound works at the common endpoint. Including both roundings, we obtain (4) with
$$
 \begin{aligned}
       W&=2\eta+2534/B+1800/b,\quad \nu=35,\qquad t_*=.181/36,\\
       G&=\mathcal L-5570/B-\eta-146/b .
 \end{aligned}                                                       \tag{6}
$$

## 3. Why 24 endpoint tests suffice

Use [AutomaticWeight](AutomaticWeight.md) with auxiliary scalar $17$, $N_0=1700$, $j=\lfloor\sqrt q/2+q/160\rfloor$, and
$$
 (q,\sigma)=(163840,.966)\quad\text{in (5)},\qquad
 (q,\sigma)=(16384,.938)\quad\text{in (6)} .
$$
In each case (3) there gives a fraction strictly greater than $\sigma$. Set
$$
             U=W+t,\qquad n=\max(q,bU/\sigma).
$$
We have $n/b<.036$ by monotonicity, so $\log(1+n)+1+1/17<17$ and $(17/18)b/n>\max(13,\log q+4)$. It remains to check
$$
                 (n/b)\log(1+n)\le G+\nu t .                       \tag{7}
$$

At fixed $b,P$ the left side is convex in $t$. Next, at fixed $b,t$ multiply (7) by $P$. The term $PU\log(1+bU/\sigma)$ is convex in $P$ since $U$ is affine in $1/P$ and $x\log(1+bx/\sigma)$ is convex. Equivalently, differentiating $P f(a+c/P)$ twice gives $c^2 f''(a+c/P)/P^3$. The competing term from $q$ becomes linear. Also $P d_b(P)$ is convex by differentiation. Thus the endpoints of each bounded $P$ interval suffice. On $P\ge1280$ use convexity in $1/P$ directly, including zero.

Finally fix $P,t$ and put $y=\log b$. The term $d_b(P)$ is convex in $y$ where used, since $\log(\sqrt b/P)+1.82>2$. All the other subtractions in $G$ are nonnegative multiples of $1$, $e^{-y/2}$ or $e^{-y}$. The competing term $(q/b)\log(1+q)$ is convex. To see the same for the variable part let
$$
         U=a+c e^{-y/2}+h e^{-y},\qquad
                   \phi(y)=\log(1+e^y U/\sigma)
$$
with $a,c,h\ge0$. Then $\phi$ is the logarithm of a sum of exponentials of affine functions, hence convex by Cauchy–Schwarz. We have $0\le\phi'\le1$, $\phi>4$ since $bU\ge2534$, and $U''\ge-U'/2$. Consequently
$$
             (U\phi)''\ge (-U')(\phi/2-2)\ge0 .
$$
This proves convexity of the left side of (7) minus the right side in $\log b$.

Use both endpoints of $[B,16B]$, both ends of the $t$ interval and the successive pairs of endpoints $40,256,1280,\infty$ in $P$. The [rational computation](verify_middle_depth.py) gives a margin greater than $.0003$ in (7) throughout. The strict width implication of AutomaticWeight and [EntranceChain, Section 5](EntranceChain.md) now give the claimed coalescence. $\square$

**Reproduction.** Run `python -B verify_middle_depth.py` in this directory. The 24 tests are for (7). The script also verifies the return counts, the two weight fractions, the bounds for the binary words and the other scalar estimates above. For longer periods also run `python -B ../comparison/verify_long_periods.py --grid --jobs 10`. The projection bound in Section 3 of [LongPeriods](../comparison/LongPeriods.md) is sufficient on its own for the spectral part when $bf\ge6400^2$.
