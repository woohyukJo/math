# One comparison test from $2^{18}$ to $2^{23}$

**Status.** Hand proof candidate with a [finite integer and rational calculation](../comparison/BandScan.md). In the last dyadic interval, [MiddleDepth](MiddleDepth.md) supplies the cases with $P\ge40$ and [LongPeriods](../comparison/LongPeriods.md) the longer periods on every proper divisor. The comparison tests below prove the rest without generating an ordered phase list in that interval.

**Theorem.** For $2^{18}\le b<2^{23}$ let $m_{\rm odd}$ be the odd part of $b-1$. Fix any integer $e\ge0$. Write $T_e(x)=x+s_b(x)+e$. For nonnegative integers $x,y$ with $x+e,y+e>0$,
$$
     (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
     (\exists k\ge0)\ x+e\equiv 2^k(y+e)\pmod {m_{\rm odd}} .
$$

Necessity follows by reducing $T_e(x)+e$ modulo $m_{\rm odd}$ and cancelling powers of two. For the converse use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero cycle. For a nonzero cycle take the negative stable lift as in [AllBases](AllBases.md). Let $m$ be the reduced denominator of its fractions $\alpha_i$, let $\ell$ be its period, and set
$$
    b=fm+1,\quad P=b/\ell,\qquad B=2^h\le b<2B,\quad 18\le h\le22 .
$$
Here $m>1$ is odd and $\ell=\operatorname{ord}_m(2)$. A comparison applying to a given $m$ and all numerators automatically covers every lift of that denominator. Write $f_0(x)=\operatorname{avg}_i(\alpha_i-\lfloor x+\alpha_i\rfloor)$, $f_{\rm u}(x)=1/2-x$ and $d=\|f_0-f_{\rm u}\|_\infty$. We use the first velocity $G_{\rm u}=Rf_{\rm u}$ of [RotationIteration](../comparison/RotationIteration.md).

For $h=22$, use the following tests only at $f=1$ and $P<40$. Sections 1–4 provide the local comparisons used by the other notes independently of this division into intervals.

## 1. What all the tests prove

Use the exact peak and speed thresholds $c_i,g_i$ on the minimal rotation orbits, $c=\min c_i$ and $g_*=\min g_i$. Denote by $N$ the number of consecutive failed tests to exclude in [CircularReturns, (2)](CircularReturns.md). Take
$$
 R=h+1,\quad K=\lfloor R/2\rfloor-1,\qquad
 N=\min\{G,N_0\},\qquad N_0=KR-K(K+1)/2+11R,
$$
where $G$ is the largest divisor of $\ell$ supported on primes dividing $b$. We have $b-1>60(h+1)^2$. The bound uses Section 6 of CircularReturns. It increases with $R$, which can exceed $\lceil\log_2(b-1)\rceil$ by one.

In [DigitProfile](../comparison/DigitProfile.md) normally use three fractional parts. Denote the final return cost, rounded height, launch reduction and total transfer tolerance by $a,w,\tau,\eta$. The three-digit direct test has height $b^4$. Both the four-digit direct test and the test that first takes a velocity have height $b^5$. In every case the clock is one power below the height. Set
$$
 d_-=\lfloor b(a-w-\tau-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .
$$
We will have common early exit at $C$ and $2-d_+\le c_i\le C$. All applications satisfy $C\le\lceil b/3\rceil$ and $d_+/b<.1798$. Thus $g_i\le\lceil b/2\rceil+8$ from [FastLines](../comparison/FastLines.md) gives $c+b-2\ge\lceil b/2\rceil+8$ and $g_i-c<.68b$.

For some $0\le t\le t_*$ the test supplies
$$
      (C-c+N+3)/b\le W+t,\qquad (g_*-C)/b\ge D(t)                    \tag{1}
$$
where $D$ is affine or the maximum of two affine functions. Use [AutomaticWeight](AutomaticWeight.md) with auxiliary scalar 14 and any of the following choices
$$
 \begin{aligned}
      q&=B/64,  &\sigma&=.900+.015(h-18),\\
      q&=B/256, &\sigma&=.810+.030(h-18),\\
      q&=17B/512, &\sigma&=.930,.945,.956,.964,.970
                       \quad\text{in increasing order of }h.
 \end{aligned}                                                       \tag{2}
$$
In each case take $j=\lfloor\sqrt q/2+q/160\rfloor$ and $N_0$ as above. The fraction in (3) of AutomaticWeight exceeds the stated $\sigma$ in all fifteen tests. Put $V(t)=\max(W+t,\sigma q/b)$. Require
$$
    17V(t)\le\sigma,\quad
    \log(1+bV(t)/\sigma)\le12.92,\quad
               V(t)\log(1+bV(t)/\sigma)<\sigma D(t).                \tag{3}
$$
These suffice since $n=bV(t)/\sigma$ satisfies the hypotheses of AutomaticWeight and $(C-c+N+3)/n\le\sigma$. Use the same choice throughout the width interval. It suffices to test its two endpoints and any interior change of slope in $D$. The last left side is convex in $t$. As in [EntranceChain, Section 5](EntranceChain.md), the conclusion is coalescence for all permitted starts and drifts on this label.

## 2. Direct profiles

Use the proofs of [ThreeLevels, Sections 2–4](ThreeLevels.md), with the same reductions $r_2,r_3$ and one further pair of numerators for $h=22$.
$$
 \begin{array}{c|rrrrr}
 h&18&19&20&21&22\\\hline
 B r_2&61&63&64&66&70\\
 B r_3&287&313&340&370&405
 \end{array}
$$
The one-hit tests at depth $h-5$ with 32 subdivisions verify them, including the $2/(b-1)$ reserve. Here $\tau=r_3$. The binary word may now have 23-bit prefixes. The frequency of $01$ is at least $1/46$, so the reserve $.05\cdot46<3$ still works. The inequality $\lambda+q_1-1\ge1/48$ for the empirical field uses [BinaryWidth](../comparison/BinaryWidth.md) with at most 23 bits. The upper and reverse inductions at all orders in Section 4 of ThreeLevels are unchanged.

Let $\omega$ be the path price in [PathBounds](../comparison/PathBounds.md) and take $\eta=\omega+60/b$. Write $L(t)$ for a lower bound on $g_*/b+q_1-1$. With $q_1$ the first upper endpoint, the width and endpoint comparison of ThreeLevels gives
$$
 \begin{aligned}
       W&=r_3+2\eta+(N+100)/b,\\
       D(t)&=L(t)-r_2-2r_3-\eta-100/b+\nu t,\qquad
       t_*=d_*/(\nu+1).                                            \tag{4}
 \end{aligned}
$$

### Moving paths

For the affine field use $\omega\le.0156$, speed $3.60$, $\nu=13,d_*=.124$ and $L(t)=.458-\omega-.0033$. For the empirical field take speed $3.80$ and require
$$
 d\le.10,\qquad \omega+d/30\le.006+.0007\nu,\qquad
 (\nu,d_*)=\begin{cases}(12,.154)&d\le.04,\\(11,.181)&d>.04.\end{cases}
$$
Use $L(t)=7/16-d-\omega-.0033$. In either case the fixed and rate terms are at most $.003$ each. The path estimates are detailed in [BandScan](../comparison/BandScan.md). The proof of PathBounds uses only $b\ge2^{18}$ in the numerical inequalities, so the same estimate for $g_*$ applies. The contraction factors use the velocity cells of ThreeLevels.

The [scalar checker](../comparison/verify_interval_band.py) verifies (3) with the first weight in (2), $N$ replaced by $N_0$ and the extreme prices above. For each field and factor use the endpoints of the discrepancy interval, $1/b$ at $1/(2B)$ and $1/B$, and both ends of $t$. This suffices by joint convexity of $V\log(1+V/(\sigma x))$ in $V,x$, $x=1/b$, as in [RunSpacing](../comparison/RunSpacing.md). The upper bound on the logarithm is equivalent to a linear bound on $V/x$ after clearing the denominator. The smallest verified speed margin after division by $\sigma$ exceeds $.00325$.

### Full periods

If $P\ge1536$, or $b\ge2^{22}$ and $P\ge1500$, apply [RunSpacing](../comparison/RunSpacing.md) directly. Otherwise an empirical full-period test is available at $P\ge192$ with $\omega=2.36/P$. The symmetric-shift proof of PathBounds works here since $2.35+1.05/192<2.36$ and the fixed error is less than $.003$. We can use $(\nu,d_*)=(8,.181)$ and
$$
              L(t)=7/16-d-.55/P-30/b.                              \tag{5}
$$
Indeed $g_*/b>1/2-d-.55/P-30/b$ already for $P\ge16$ by [RewardShift, (2)](../comparison/RewardShift.md) at $X=\ell/4$. Use $E\le1/(4P)+(10+\log b)/b$ and the bound $r^2/(6(1-r))$ at $r=\ell/(b-1)$. If its parameter is nonpositive then $g_*\ge2$ suffices.

If $P\ge448$ we can instead use the following joint test with an unknown first width $d_1$. Test both rows using the supplied value of $d$.
$$
 \begin{array}{c|cc|c}
   &\nu&d_* & L(t)+1.83/P+35/b\\\hline
 d_1\le.14 &11&.14&\max(7/16-d,12t)\\
 d_1>.14 &8&.181&\max(7/16-d,.14,9t)
 \end{array}
$$
Use the exponent-one part of RunSpacing, (2), and its two contraction estimates. That part gives $g_*/b+q_1-1>d_1-1.83/P-35/b$ without a condition on $v_2$. At $P\ge448$ we still have $\ell<18725$, $A\le .31\ell+25$ for the potential in that proof and $E<.001$. Thus the same loss suffices. The other term follows from (5). Each test uses (3). This permits a full-period proof from one discrepancy estimate on the denominator or on a single orbit.

### Keeping four fractional parts

For $b\ge2^{20}$ and $P<56$ let $p_0$ be the price of [OrbitAverages](../comparison/OrbitAverages.md), including the angular and step allowances in the definition of $p_0$ in Section 3 below. Take the same fast loss $\beta$ as in the affine comparison there. If $p_0+380/b\le.020$, [SlowDigits](../comparison/SlowDigits.md) gives (1) with $W$ and $G$ of (2) there, $N_0=N$, $D(t)=G+15t$ and $t_*=.0015$. The four-digit comparison acts on the full integer path. The three slow staircases are averaged in the reference, leaving the unit staircase unchanged. Test (3) at both ends.

## 3. First taking a velocity

The following tests use the common displacement conclusion (4) of [SignedClockShifts](SignedClockShifts.md). Denote the velocity by $F$, the price by $\eta_2$ and the displacement allowance by $C_0$. The starting bounds for the profile are
$$
      a_1=\bar p_2\le p,\qquad Q_1=\bar q_2\ge1+q_0,\qquad
      w_1=\bar d_2<.066,\qquad g_*/b>1/2-\beta,                     \tag{6}
$$
where the bars denote the sign data of $RF$. The test also supplies a drop $F(x)-F_-(x+1+\theta)\ge1/k$ for every $\theta>0$ with $3\le k\le8$.

### A fast estimate for the whole band

In [PrimitiveReward](../comparison/PrimitiveReward.md) use its proof with
$$
    R=\lfloor\sqrt b\rfloor,\qquad K=4\lfloor\sqrt R\rfloor,\quad
    h_*=1/K,\quad u=2/R,\quad t_0=1/(2R).
$$
Here $512\le R\le2896$. The supremum $V$ in (2) there is less than $1/2$ since
$$
 V\le\frac b{b-1}\frac4{\sqrt R}
       \left(\frac13+\frac{1.5+\log(2R/\pi)}\pi\right).
$$
The right side is largest at the lower endpoint. The quadratic norm gains $1/f$ since $m<b/f$, so $Z\le Z_0=1.112/(Rf)$ in the notation of that proof. Put
$$
 \begin{aligned}
   L(x)&=1.5+\max(0,\log(1/(\pi x))),\\
   X_0&=\frac4{3R}+
        \frac{2 L(1/K)L(2P/R)}{\pi^2 R\sqrt f}+Z_0/P,\\
   \beta_0&=1/K+Z_0+2.03 X_0+30/b .
 \end{aligned}                                                       \tag{7}
$$
The program checks $X_0\le.021$. This bounds $X/b$ in the reward proof, and its conversion to the fast coefficient costs at most the stated amount since $E\le X_0+(10+\log b)/b$. Thus $g_*/b>\lambda-\beta_0$ where $\lambda=1-\sup_z(f_0(z)+z)$. For $P\ge16$ decrease $\beta_0$ to the smaller of that value and $.55/P+30/b$ by (5).

### Locating the velocity by the empirical mean

For $25\le P<1536$ take $d\le.115$ rounded up to thousandths. Use [ClockMatching, Section 1](../comparison/ClockMatching.md) at
$$
 \eta_2=.5/P+20/b,\quad C_0=1+1/P+22/b,\quad
                     x=1.30/P+60/b,\qquad y=2.80/P+60/b .
$$
The price and allowance are the ones proved in (3) of that note. The simultaneous velocity can be placed between the two translates of $Rf_0$ by $x$ on $[-1.26,1.26]$ and by $y$ everywhere. Its displacement estimate is used only on $[-3.18,3.18]$.

Indeed the comparison of ClockMatching, Section 2, applies here by the following bounds. At a trial argument $A$ take $H=3$ centrally and $H=5$ elsewhere. These exceed $|A+1/2|+1+d$ even at the displaced costs, with room to take limits. The symmetric full-period shift gives argument allowance $(H+.001)/(2P)$ and charge $U=1/(4P)+H/(4P^2)$. As in [PathBounds, Section 3](../comparison/PathBounds.md) take a clock shift $12/b$ and gap $U+34/b$. The one-fraction version of that comparison needs price
$$
                    (H+.001)/(2P)+U+60/b .
$$
Here the clock and space staircases are the ordinary integer parts. The duty interval of length $12/b$ pays the step loss, and the floor and interpolation allowances are no larger than those in PathBounds. The price is at most $\eta_2+x$ or $\eta_2+y$, and $1+U+34/b\le C_0$ since $P<1536$. The median construction gives the required location.

Use the two-radius argument of [CoupledRange, Section 3](CoupledRange.md). To specify its hypotheses precisely, put
$$
  u=.581-2d,\quad v=.582+2d,\quad
  d_{\min}=u-\log(1+u),\qquad d_{\max}=\min(.181,v-\log(1+v)),
  \qquad l=1+(1-2d)/v .
$$
For $R_j=\max(1/(l^j-1),(1-d_{\min})/((1+u)l^{j-1}-1))$, require
$$
 \begin{gathered}
      R_k<.1,\quad R_k+R_{2k}+2x<d_{\min},\qquad
             .5-d-2y>1/k,\qquad d+y\le.17,\\
                    (d_{\max}+2x)(1+2d+2y)/4<.066 .
 \end{gathered}                                                       \tag{8}
$$
Then the drop and width in (6) follow there. In particular the velocity expansion applies through $.1$ since $p_1\le1/6$ and $q_1\le1+p_1$. Use
$$
       p=.031408+d+x,\quad
       q_0=\max(.0163-d,-1/16)-x,\qquad \beta=d+\beta_0.
$$
The first two bounds follow by translation of the first two affine rotations, and by the lower bound $q_2\ge q_1>15/16$ for the empirical rotations. The comparison integrals are inside the central location interval. Require $p\le.16$, $.5+p+d+y<.85$ and set the argument speed bound $H_*=4$.

### Locating the velocity by the discounted comparison

For $P<56$ use the joint cost $p_0$ of [OrbitAverages](../comparison/OrbitAverages.md). Only its comparison through (4) and its mean bound $M$ in (1) are used. We take $\beta=\beta_0+\min(d,M)$. The same estimates remain valid at $b\ge2^{18}$ with $R\ge512$, $Ph<1/2$, $S\ge 2\sigma N$ in the notation of that note. Its phase bounds use $m<b/f$, with $1\le f<P$.

If $p_0\le.020$ take $F=G_{\rm u}$, $\eta_2=p_0$, $C_0=1.05$, $p=.031408$, $q_0=.0163$, $k=3$. The displacement assertion holds up to $|A|=3.07$. Indeed its correction is at most $.020$ and $2\cdot.020+h/3+5.1h^2+13/b<.05$ with $h=1/(6R)$. Use [FirstDrop](../comparison/FirstDrop.md) for the affine field.

Alternatively when $p_0\le.062$ try the signed shifts of [SignedClockShifts, Sections 1–3](SignedClockShifts.md). Use $\eta_2\le.020$, $e_c=(p_0-\eta_2)_+\le.046$, $e_g=.067$, with $C_0$ of (3) there and $C_0\le34$. Its proof works without change of the formulas since $R\ge512$, giving the end allowance $2(h/3+5.4h^2)+48/b<.008$. The trial costs still have magnitude at most $3.181+.067$. Use the simultaneous $F$ supplied there and
$$
       p=.031408+e_c,\quad q_0=.0163-e_c,\qquad
              k=3\text{ if }e_c\le.018,\quad k=4\text{ otherwise}.
$$
The same two radii as in Section 4 of that note give (6). For both uses of the discounted argument take $H_*=3.72$. The signed shift test uses the domain $|A|\le3.18$.

### Resolving the remaining upper pairs

For the remaining full denominators at $2^{22}\le b<2^{23}$ the [joint spectrum](../comparison/JointBand.md) supplies (6) and (1) for every pair of a radix and a reduced denominator still needing a proof. It uses the same two-hit launch of Section 4 with $k=3$, and tests (3) with the last weight in (2). Thus the following transfer also applies to those pairs.

## 4. Two observations that reduce the transfer error

We finish the test starting from (6). Use the construction of [SignedClockShifts, Section 4](SignedClockShifts.md), now with $3\le k\le8$. The profile has three fractional parts above the first velocity. At its first level a period gains at least $\min(z,1/2)/(k+2)$ unless an integer has been reached, where $z$ is the starting height in the strip plus the cost reduction. This follows from the drop as in [SignedEntrance, Section 6](SignedEntrance.md). The unwrapped straight upper comparison is valid at costs above $-.11$ since $d+y\le.17$ in the empirical location, and the corresponding allowance in the affine location is at most $.067$.

### Count the integer height already earned

Here is a single rule for all the ascent counts. Write $D=k+2$ locally, and $u=32D$. Use (5) of DigitProfile with reduction $(u+3)/b$ to construct the second return. For a parameter reduction $s/b$ from the first return cost, $s$ a positive integer, a first hit from zero needs at most
$$
  T(s,m)=\min\{j\ge0:s(1+1/D)^j\ge B\}
            +D+\min\left(D,\left\lceil\frac{2Ds}{\max(B,m+1)}\right\rceil\right)
                                                                    \tag{9}
$$
periods whenever $b>m$. Indeed the gain multiplies the shifted height by at least $1+1/D$ until it reaches $1/2$. The shifted height $B/b$ would already suffice. At most $\min(1,1/2+s/b)$ height remains, with gain at least $1/(2D)$ thereafter. Use $s=1,m=0$ in the first construction, where $1+T(1,0)<u$.

For a second-level launch at reduction $u/b$, start a lower count $m=0$ in units $1/b$. Increase it by the largest of
$$
        \left\lfloor\frac{\min(u+m-s-1,\ \max(B,m+1)-1)}{T(s,m)}
                                                       \right\rfloor
$$
over powers of two $1\le s\le B$ with $s<u+m$, stopping at $m\ge2B$. Indeed until a hit the true count is at least $m$ and $b\ge\max(B,m+1)$. Thus each positive increment satisfies both strict tests of [DigitProfile, (6)](../comparison/DigitProfile.md). The cap in the numerator grows with the proved height, so the true radix need not be fixed within the interval. Call the resulting number of periods $T_2$. We have $2T_2<b/10$. Use the reductions
$$
     r_2=(u+3)/b,\qquad r_3=(u+T_2+4)/b,\qquad
                          \tau=(u+2T_2+4)/b .
$$
One hit gives the third return, two give the final launch $Z(v)\ge2/b$ on $1/10\le v\le1$.

The inverse-time estimate in [CoupledRange, Section 3.2](CoupledRange.md) applies with the same four cells by (6) and the intercept bound $.5+p+d+y<.85$, using $d=0,y\le.067$ for the affine location. Thus
$$
      w\le 52/b+t,\qquad 1+a-w\ge1+q_0-r_2-r_3-52/b+(52/3)t,
      \qquad 0\le t\le .0036 .
$$
Require $q_0-r_2-r_3-\tau-52/b>-.11$. This supplies all the cost margins cited above, inductively. In the direct affine-velocity case this lower bound is positive since $q_0=.0163$ and the largest loss is below $.007$.

### Subtract the velocities on omitted blocks

Use the continuous comparison in Section 4 of SignedClockShifts in the inner units $b^2$ for time and $b^3$ for height. In particular the input adjustment is at most $9b$, the step size at most $11b$ in integer height. As there, we work on the adverse gap from $20/b$ to $g_0$. The upper and lower arguments in the reference satisfy the geometric bounds with intercepts $.5\pm(d+y)$, hence $|Y'|,|1-Y'|<3.89$ on the empirical location, using the cost range $(-.11,.16]$. On the signed affine location the lower cost exceeds $-.05$ by the counts above and the upper cost is below $.078$, giving the bound $3.65$. Thus the argument speeds are at most $H_*$ including the geometric multiplier.

Take
$$
 \begin{gathered}
    c_*=\begin{cases}1.870&H_*=3.72,\\2.010&H_*=4,\end{cases}
    \qquad D_*=18+7C_0,\qquad b h_*\ge1400,\\
    R_*=(c_*C_0/h_*+2D_*)/b,\qquad
    \rho=kR_*,\qquad g_0=R_*+(3D_*+21)/b,\\
    \eta=\eta_2+h_*+\frac{b}{b-1}(\rho+g_0)+2/b .
 \end{gathered}                                                       \tag{10}
$$
Upward roundings are allowed, with $\rho=kR_*$. Require $\rho\le.018$, $g_0\le.007$, $\eta\le.024$, $p+\eta+20/b<.179$.

Here is the smaller fixed charge $D_*$. On a lower excursion at time $t$, let $z$ denote the reference argument including the shifted clock and its left spatial staircase. Write $I$ for the indicator of a clock mismatch. The exact identity (5) of [ThreeDigits](ThreeDigits.md) gives an order-two cost at most $z-I-1/b-h_*-\eta_2$ at the corresponding input. For this **individual** input take the spatial floor sum at that input. Indeed the gap orders the floors, and within a step the two interpolation allowances are covered by $1/b$. A higher time seam only improves the mismatch. The lowest clock fraction in the reference pays the extra unit on a mismatch. The full argument magnitude used in the velocity estimate is therefore at most $3.16+\rho+3/b<3.18$, with the corresponding smaller bound $3.032+\rho+3/b<3.07$ in the direct affine-velocity case. The signed line is covered as well.

On a step belonging to a partial block, the remaining two fractional parts in the order-two rule differ by less than one. Since $F_i(x)\ge-x$, one has
$$
              X'\ge -z+I-1-8/b,\qquad Y'\le1-z+y .
$$
The second bound follows from $Rf_0(x)\le1-x$ and the translate bound, also for the affine field. The constant $8/b$ covers replacing the step multiplier by one after monotonicity at the displayed upper argument. For the upper comparison use $F_{i,-}(x)\le1-x$ and $Rf_0(x)\ge-x$, obtaining $X'\le2-z-I+8/b$ and $Y'\ge-z-y$. The linear bounds on the rotation are [LayeredProfile, (2)](../comparison/LayeredProfile.md), by integration of a translate of the input over a unit. Thus in either direction the adverse rate even on omitted portions is at most
$$
                              2.25-I/k .
$$
This is a bound on the difference of the two velocities.

Cut at actual and shifted integer times. On each piece the reference has at most two monotone parts, of total variation below $3.89$. An integer spatial level can affect the staircase just once on a monotone part, counting both sides at a turn. There are at most six changes. Omit the two partial ends and **one** block for each change strictly inside a block. A change at a block boundary costs only a cut between runs. A staircase value on an open block remains an admissible floor bound for its first input by the strict gap and passage to the limit from inside. This also covers a contact at one isolated time. There are at most seven remaining runs. The omitted charge is bounded by $8\cdot2.25/b$ per piece, with the mismatch gain retained.

On the remaining runs [ReflectedWindows](../comparison/ReflectedWindows.md) applies as in SignedClockShifts. With $b h_*/H_*\ge350$ the rate is at most $c_* C_0/(b h_*)$. The fixed charges total at most $7C_0/b$. There are at most $2T+3$ pieces in duration $T$. Consequently adverse growth is at most
$$
             R_*T+3D_*/b-(\rho T-\rho)/k < g_0-20/b .
$$
This proves the comparison with (10). On the signed line $F(a-\tau-1)\ge1$ since $p+d+y<.5$. The reverse, ordinary and signed passages of ThreeDigits, Section 3, apply with the larger allowances since $w+20/b<.01$ and $11\rho+g_0<1$. The bounds for arbitrary carries and arbitrary starting floors use the same integer height $b^5$ as there.

We have proved (1) with
$$
   W=\tau+2\eta+(N+100)/b,\qquad
   D(t)=.5-\beta+q_0-r_2-r_3-\tau-\eta-120/b+(52/3)t,
                         \qquad t_*=.0036 .                         \tag{11}
$$
Thus (3) suffices. The [finite calculation](../comparison/BandScan.md) supplies one of the tests for every required cycle. This completes the proof. $\square$
