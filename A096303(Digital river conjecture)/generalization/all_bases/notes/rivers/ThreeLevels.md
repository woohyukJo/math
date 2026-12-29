# Three retained digit levels and the meeting criterion from $2^{18}$

**Status.** Hand proof candidate with finite integer and rational bounds. The new argument treats $2^{18}\le b<2^{22}$. It uses [one moving-argument estimate](../comparison/PathBounds.md) for both the digit comparison and the first fast coefficient. The phase calculation is at the least eligible radix for each reduced denominator. The general proof has not been formalized in Lean.

**Theorem.** Let $b\ge2^{18}=262\,144$ be an integer and write $b-1=2^\alpha m$ with $m$ odd. Put $T_e(x)=x+s_b(x)+e$, where $s_b$ is the digit sum in base $b$ and $e\ge0$ is any fixed integer. For integers $x,y\ge0$ with $x+e,y+e>0$,
$$
       \boxed{\quad
       (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
           \quad\Longleftrightarrow\quad
       (\exists k\ge0)\ x+e\equiv2^k(y+e)\pmod m .
       \quad}
$$

Necessity follows since $T_e(x)+e\equiv2(x+e)\pmod m$ and doubling is invertible. Use [AllPeriods22](AllPeriods22.md) from $2^{22}$ and [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label. On the remaining nonzero label take the negative stable lift, with normalized phases $\alpha_i$, and put
$$
   D=b-1,\quad m_0=m/\gcd(m,x+e),\quad
   \ell=\operatorname{ord}_{m_0}(2),\quad P=b/\ell .
$$
The reduced denominator of this phase list is $m_0$ by [ReducedDenominators](ReducedDenominators.md). It is the modulus of [OrderedGrid](../comparison/OrderedGrid.md), with $b_0=1+m_0\lceil(2^{18}-1)/m_0\rceil$ and $P_0=b_0/\ell\le P$.

## 1. Three kinds of path bounds

Write $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$, $f_{\rm u}(z)=1/2-z$, and $\lambda=\min_y\operatorname{avg}_i\{y-\alpha_i\}$. Use $f$ for the chosen reference field, and $p_1,q_1,d_1=1+p_1-q_1$ for the endpoints and width of $Rf$ in [RotationIteration](../comparison/RotationIteration.md). In [PathBounds](../comparison/PathBounds.md) take $\omega=s+2r+U$, with $r,U\le.003$. We use these three alternatives.

1. **Uniform.** Take $f=f_{\rm u}$ and $H=3.60$. The test (1) of OrderedGrid gives $\omega\le.0152$.
2. **Relative.** Take $f=f_0$ and $H=3.80$. Write $d=\|f_0-f_{\rm u}\|_\infty$. Use an upper bound on $(d,\omega)$ from one row below.
$$
 \begin{array}{c|rrrrr}
 d&.020&.040&.060&.080&.100\\\hline
 \omega&.01350&.01300&.01155&.01100&.01030
 \end{array}
$$
3. **Full period.** For $P_0\ge320$ take $f=f_0$, $H=4.20$, $\omega\le2.36/p$ on a row with lower endpoint $p\le P_0$. Through $P_0<6000$ take $d$ from (3) of OrderedGrid. At $P_0\ge6000$ use $p=6000$.

The first two alternatives together cover $P_0<320$ by OrderedGrid. The third needs only the period estimate in Section 1 of PathBounds for the moving argument.

## 2. Return and launch

Use $2^h=B\le b<2B$ with $18\le h\le21$. In the notation of [DigitProfile](../comparison/DigitProfile.md) retain three fractional parts and start with $a_1=p_1$, $Q_1=q_1$, $w_1=d_1$. The level-$j$ return has cost $a_j$ and width $w_j$, the maximum rounded up to the next multiple of $1/b$ at $j\ge2$. Set $Q_j=1+a_j-w_j$. In (5) there use reductions
$$
 \begin{array}{c|rrrr}
 h&18&19&20&21\\\hline
 B r_2&61&63&64&66\\
 B r_3&287&313&340&370
 \end{array}
$$
and subtract $r_3$ again in the last launch. Both fields have the first positive gain $z/(2+z)$ of [AlignedEntrance, Section 2](AlignedEntrance.md), by the unit translation and nonnegativity below $p_1$. The one-hit tests at depth $h-5$ with 32 subdivisions work at $r_j-2/D$ before time $.01$ in the new units.

The return construction at each stage requires $a_j-w_j-r_{j+1}>-\lambda_f$, with $\lambda_f=\lambda$ or $1/2$ according to $f$. This holds through the last launch. Indeed $\lambda+q_1-1\ge1/48$ for $f_0$ by [BinaryWidth](../comparison/BinaryWidth.md) and [RelativeWidth](../comparison/RelativeWidth.md), using at most 22 bits. For $f_{\rm u}$ one has
$$
 p_1=1/(\exp(1)-1)-1/2,\quad
    d_1=p_1+1/2-\log(1.5+p_1),\quad q_1>.958 .
$$
The individual losses $Q_j-Q_{j+1}$ are at most $r_{j+1}+26/b$ by Section 3 below, and $r_2+2r_3+52/b<1/48$. Also $a_3-w_3-r_3>-.11$ by $q_1>15/16$ from [SignedEntrance, Section 3](SignedEntrance.md).

### Reserve for a shifted start

Write $Y$ for the unwrapped return at level three, $Z$ for its launch at $a_3-r_3$, and $R=b^2$. The proof of [OneCrossing, Section 1](OneCrossing.md) gives
$$
    Y(t)>.05/R\quad(.94\le t\le1-3/R),\qquad
             Z(t)>1/b+.05/R\quad(.96\le t\le1).                    \tag{1}
$$
Indeed $f_{0,-}(z)\le-1/44$ for $z>3/4$ by the frequency of $01$, and the same inequality holds for $f_{\rm u}$. Each constant binary run has length below 22, giving the frequency by pairing adjacent runs. If $0<Y(t)\le.05/R$ the argument is at least $.94-.11-.05b/D>3/4$ on the indicated portion. Thus a small positive height would fall to zero in less than $3/R$ since $.05\cdot44<3$. A zero can no longer be left upwards there and cannot persist on the last open time cell, by the terminal upper velocity at zero. This proves the first inequality. The one-hit comparison in (7) of DigitProfile gives $Z(t)\ge1/b+Y(t-l/b)$ from its hit time $l/b$ onwards, with $1/b\le l/b<.01$. This proves the second inequality.

## 3. Estimating the two descending steps

We need an estimate on the width together with the increase in the endpoint. Define
$$
  \begin{array}{c|rr}
     \text{case}&\nu&D_1\\\hline
     \text{uniform}&13&.124\\
     \text{relative},\ d\le.04&12&.154\\
     \text{other relative}&11&.181\\
     \text{full period}&8&.181
  \end{array}
$$
We claim that for some $0\le t\le d_1/(\nu+1)\le D_1/(\nu+1)$,
$$
     \boxed{\quad
          w_3\le 52/b+t,\qquad
          Q_3\ge q_1-r_2-r_3-52/b+\nu t .
          \quad}                                                     \tag{2}
$$

For the full-period case the first two applications of [InverseSeams, Section 3](../comparison/InverseSeams.md) suffice. In all cases put $y_j=1+a_{j+1}-Q_j$ for $j=1,2$. Then $-r_{j+1}\le y_j\le w_j$. We will use
$$
           w_2\le A(y_1)_++\epsilon,\qquad
           w_3\le C(y_2)_++\epsilon,\qquad
     \epsilon=26/b,\qquad AC=1/(\nu+1).                              \tag{3}
$$
Here $A=C=1/3$ in the full-period case. In all other cases take $C=1/4$. The rounding error is from [RoundedDescent](../comparison/RoundedDescent.md) at speed bound 10 with at most four cells for the width, including the extra $1/b$ for rounding. For the full-period and last relative cases the first bound uses the half-speed estimate through the actual $d_1$ in InverseSeams.

For the remaining estimates let $\delta=0,.04,.10$ bound the discrepancy of the field in the three respective cases. The affine bounds in [LayeredProfile, Section 1](../comparison/LayeredProfile.md) give
$$
 \max(0,.081-\delta)\le p_1\le\min(1/6,.082+\delta),\qquad
 d_1\le x-\log(1+x),\quad x=.5+p_1+\delta .
$$
Use also $d_1\le13/72$ and $p_1\ge2d_1-1/4$ by [EightRotations, Section 1](../comparison/EightRotations.md). These bounds imply $d_1\le D_1$. For the descending speed $M_1$ in DigitProfile use the following cells. All entries are in thousandths. The columns $u,v,w$ are upper radii for the bounds $1/4,1/3,1/2$ respectively.
$$
 \begin{array}{r|rr|rrr}
 \delta&d_{\min}&d_{\max}&u&v&w\\\hline
 0&0&124&20&77&220\\
 40&0&154&15&52&176\\
 100&0&140&7&30&125\\
 100&140&160&8&33&140\\
 100&160&170&10&37&160\\
 100&170&176&10&39&170\\
 100&176&181&11&40&176
 \end{array}
$$
To verify the radii, in the inverse-time proof of InverseSeams take $m=1.5+p_1+\delta$ and $L=m/(.5+p_1-\delta)$. The inverse time $\Psi(z)$ there is at least $\log(1+z/m)$, while the integral from $p_1$ to $p_1+z$ is at most $\log(1+z/(.5+p_1-\delta))$. At distance $s$ the first excess is thus at most $m(e^s-1)$, and the factor for each subsequent excess is at most $L$. Hence
$$
             mL^{j-1}(e^s-1)<1+s-d_1
                       \quad\Longrightarrow\quad M_1(s)\le1/j .
$$
Use the upper bound on $p_1$ for $m$ and the lower bound including $2d_{\min}-1/4$ for $L$. For the last five half-speed radii use InverseSeams directly. Monotonicity fills the intervals. Integrating the three bounds through $D_1$ in the first two rows gives (3) with $A=4/(\nu+1)$, by the first inequality of DigitProfile, (10). In detail the integrated loss $z-G_1(z)$ is convex and vanishes at zero, so its ratio to $z$ is largest at $D_1$.

For the second step extend the cells after $w$ by successive endpoints $i/20>w$ up to one. At each such endpoint $s$ use the smaller of
$$
      .5+\min(1/6,.082+\delta)+\delta-d_{\min}+s,\qquad
                       \begin{cases}1&s\le.55,\\2&s>.55.\end{cases}
$$
These follow from the lower affine bound of [GeometricThreshold](../comparison/GeometricThreshold.md) and InverseSeams. Let $G$ be the integral of $1/(1+M_1)$ with these step bounds. In each row the third iterate from one of $z\mapsto\max(0,G(z)-45/b)$ exceeds $d_{\max}$. This time allowance covers all cells by RoundedDescent. In the proof of DigitProfile, (11), compare at parameter $Q_1+d_1+\varepsilon$ for sufficiently small $\varepsilon>0$. Since
$$
                        Q_2+w_2=1+a_2\le Q_1+d_1 ,
$$
this proves $M_2\le1/3$ **through the entire second width**. It is unnecessary to add that width to $d_1$ in the test.

Finally $Q_{j+1}-Q_j=y_j-w_{j+1}$. In particular each loss is at most $r_{j+1}+\epsilon$ as used in Section 2. Put $t=(w_3-2\epsilon)_+$. For $t>0$, $w_2\ge y_2\ge(t+\epsilon)/C$, $y_1\ge(w_2-\epsilon)/A$ and $y_1\le d_1$. Substitution in the two increments gives a total gain at least $(1/(AC)-1)t=\nu t$ and $t\le ACd_1$. At $t=0$ use the individual losses. This proves (2).

## 4. Passing to the integer comparison

Use time period $M=b^3$ and height target $H_0=b^4$. Take the costs
$$
 \begin{split}
    \eta&=\omega+60/b,\\
    d_-&=\lfloor b(a_3-w_3-r_3-\eta)-32\rfloor,\qquad
    d_+=\lceil b(a_3+\eta)+8\rceil,\qquad C_*=1-d_- .
 \end{split}                                                        \tag{4}
$$
On the full-period rows one may use $\omega=2.36/p$. In this section use top units $M,H_0$. Thus in [PathBounds, Section 3](../comparison/PathBounds.md) multiply time and height by $R=b^2$. The clock shift is $\rho/R$ with $\rho=r+12/b$ and the adverse error is below $g/R$, where $g=U+\rho+22/b$.

**Bounds on the references.** In the basic return and launch, $0\le Y(t),Z(t)\le t$ on the unwrapped strip. For the uniform and relative fields use respectively $\delta=0$ and $\delta\le.10$. The velocity lies in $[.5-a-3-\delta,.5-a+3+\delta]$ at the underlying cost $a=a_3$ or $a_3-r_3$. Since $-.11<a\le p_1$, the unwrapped speed $\gamma|1-Y'|$ with $\gamma=1+1/b+1/b^2$ fits $3.60$ and $3.80$ respectively, and likewise for $Z$. In the full-period case use $-z\le f_0(z)\le1-z$ to get $4.20$. Translations below preserve these speeds, and on the signed line the unwrapped argument is constant. All reference costs have magnitude below $1.2$.

Use the signed rules of [ProfileTransfer, Section 1](../comparison/ProfileTransfer.md) as in [ShortProfiles, Sections 1–2](ShortProfiles.md), with $J=3$. At this order the signed digits of a state between $-H_0$ and $H_0$ cost at most $4D$ in magnitude, the clock digits at most $3D$, and the reduced costs have magnitude below $2b$. This fits the $9b$ adjustment and $11b$ step bounds of the envelope comparison. The moving cost differs from the reduced cost divided by $b$ by at most $4/D$. The phases continue across repeated periods by [SlidingAverage, Section 2](../comparison/SlidingAverage.md), including the complementary clock. These are the algebraic and size hypotheses of PathBounds.

**Upper and reverse portions.** For the upper return after deleting each clock prefix reduce the cost to $[d_+,d_++D)$. Take $Y(t+\rho/R)+1/b$ periodically at cost $a_3+1/b$. For a decreasing clock with coefficient at most $d_-+1$ remove the prefix and increase the coefficient by a multiple of $D$ to $c''\in(d_-+1-D,d_-+1]$. Complement the reverse state $w$ to $H_0-1-w$, with cost $b+c''$. Take $Y(t-\rho/R)+1-w_3-1/b$ periodically at cost $a_3+1-w_3-1/b$. The translations by multiples of $1/b$ preserve the two finer fractional parts. Both cost separations in PathBounds hold by (4). Fresh entries up to $H_0/(4b)$ at any clock are allowed. The upper state stays below $H_0$, and the reverse bound is $w<H_0$ with
$$
                    w+1\le(w_3+1/b+g/R)H_0                         \tag{5}
$$
at aligned ends, including on uninterrupted portions through several periods.

**Signed launch.** Put $K=bw_3+20$. By (2), $K/b<.021$. Use local shifted time $s=t-\rho/R$ and first compare with
$$
    \begin{cases}
       s-K/b & 0\le s\le K/b,\\
       Z(s-K/b)& K/b\le s\le1 ,
    \end{cases}
             \qquad A=a_3-r_3-K/b .
$$
On the negative line the argument is $a_3-r_3-1$, where the field is at least one since $a_3\le p_1$. On the positive part the launch has its own argument. The lower moving-cost bound follows from (4). A small initial deficit from (5) leaves room for the loss $11\rho/R$ before the shifted comparison begins. An entry already nonnegative after omitting at most $K/b$ of the period starts at the later of that time and $\rho/R$, still on the line. This works on the signed chart, which has lower endpoint $-1$. By (1) the first period ends at height at least $1/b+(.05-g)/R$ unless successful earlier.

Use the translates $i/b+Z(s)$ at costs $a_3-r_3+i/b$ in periods $1\le i<b$, each in the unwrapped spatial chart. The input prefix adds $i$ to the cost in integer units. The reserve pays for the missing initial interval since $g+11\rho<.05$. The reference may exceed the target, in which case stop at the actual hit. On the last period the strict excess holds already for $s\ge.96$, giving passage before clock $H_0$. At an ordinary start from clock zero or one a first negative output by $M$ is allowed, exactly as in [SignedEntrance, Section 2](SignedEntrance.md). Otherwise start above the signed line. Larger initial heights at least $H_0$ through clock $M+1$ already have the strict block lead or have reached their target.

**Higher powers.** Use the waiting argument of [EffectiveTail, Section 3](EffectiveTail.md) with the pivot at the entry power itself as in [ShortPeriodBand, Section 5](ShortPeriodBand.md). Only its induction and recovery are used here. We include the size checks because a recovery estimate proportional to $b^3$ would be insufficient at this order.

At reverse coefficient at most $d_--1$, an entry below $b^v$, $v\ge4$, stays below $2b^v$. On the first excess above the pivot $b^v$ its coefficient increases by one, and its fresh height is at most $(v+5)b$. For $v\le400$ this fits $M/4$ and the reverse cap $H_0$ suffices. For $v>400$ take $l=\lfloor v/2\rfloor$ and $v'=\max(4,\lceil\log_b((v+5)b+1)\rceil)$. Then $v'<v$, $l\ge2(v'+2)+6$ and $2b^{v'}+b^l(v+5)b<b^v$, using $\log_{10}(2(v+5))<v/100$. On each descending $b^l$-block with nonzero prefix that prefix pays for the added digit. The induction bound $2b^{v'}$ applies after fresh entries. An inherited excess decreases below $b^{v'}$ or ends during the first $b^{v'+2}$ inputs since the clock digit sum there is at least $D(l-v'-2)$. The displayed size bound covers the last block. This proves the induction by stopping at the first proposed failure.

At a watched carry of order $k\ge4$ the reverse entry is at most $A_0=Dk+d_-$. If $A_0\le M/4$ use (5). Otherwise $k>b^2/5$. Take the first power $b^v>A_0$. For $v\ge4$ the induction gives $w+1\le2b A_0$. For $v=3$ the fresh excess at $M$ is below $8b$ with coefficient at most $d_-$, so $w+1\le M+H_0\le5b A_0$. Both bounds are below $b^k$. At the matched clock, while the deficit $z$ is positive,
$$
                  z'\le z+s_b(z-1)+d_- -Dk+s_b(i)
$$
with new local clock $i$. Until $i=8b$, the digit sums cost at most $D(8+\log_2 k)$. Since $|d_-|<b/3$ and $k>b^2/5$, the decrease is at least $3A_0/4$. Recovery takes at most $8b<KM/b$ steps. As in ShortPeriodBand, the additional digit contribution $D(k-4)$ after a borrow is nonnegative. The signed launch now restores the strict lead in distinct $H_0$-blocks.

The upper induction of EffectiveTail, Section 4, uses the upper cap from fresh entries. In the notation of Section 5 of ShortPeriodBand take $j\ge4$, $v=3j-1$. For $v\le400$ the first crossing cannot occur through $M$ inputs since $b^j+(v+4)b^4<b^v$. The later fresh excess fits $M/4$. For $v>400$ take $m'=\max(4,\lceil\log_b((v+4)b)\rceil)$ and $j'=v-\lceil\log_b(2(v+4)b)\rceil$. Then $m'<j$, $j'\ge6m'+4$ and $b^j+(v+4)b^{j'+1}<b^v$. This gives the same induction, terminal decrease and last pivot for arbitrary floors.

Thus there is common early exit at $C_*$ in the sense of [WeightedBridge](WeightedBridge.md). Each exact finite-peak threshold $c_i$ on the minimal rotation orbits satisfies
$$
                          2-d_+\le c_i\le C_* .                     \tag{6}
$$
The first inequality follows from the upper peak bound at coefficient $1-d_+$, and the second by applying the large-start clause to a fixed sufficiently large height on the required progression and letting the target increase.

## 5. Fast coefficients and the entrance

Write $c=\min c_i$, $g_*=\min g_i$ for the least finite-peak and first speed-$b$ coefficients, and $U_* = C_*-c+N+3$ as in [HarmonicEntrance](HarmonicEntrance.md). By [CircularReturns, (2)](CircularReturns.md),
$$
       N\le\min\{\ell,\, N_h\},\qquad
       N_h=\left\lceil1.5(h+1)^2+22(h+1)\right\rceil .
$$
Indeed $D>60(h+1)^2$. We have $C_*\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $g_i-c<.68 b$ from (4), (6), $d_++10<.18b$ and $g_i\le\lceil b/2\rceil+8$.

Take lower bounds $L(t)$ for $g_*/b+q_1-1$ as follows. In the first two cases use PathBounds, (4), with the ceiling on $\omega$ from Section 1.

* In the uniform case use $L(t)=.5-.0152-.0033-.042$.
* In the relative case use $L(t)=7/16-d-\omega-.0033$, since $\lambda\ge.5-d$.
* For a full period with $P_0<6000$ use $L(t)=7/16-d-.8/p-64/b$ from [CoupledRange, (2)](CoupledRange.md). When $p\ge1200$ take the maximum of this and $9t-2.42/p-40/b$. The latter uses $9t\le d_1$ in [CyclicPrefix, (2)](../comparison/CyclicPrefix.md).
* For a full period with $P_0\ge6000$ use $p=6000$, $v=1/(h+1)$ and $L(t)=\max(3v/4+.9v^2,9t)-2.42/p-40/b$ by the same estimate. Each run in the binary word has length at most $h$. Group a zero run with the following one run. The last two zeros of the first run, or one for a singleton, thus have frequency at least $v$.

For each interval $[b_-,b_+)$ use $b_-$ in lower estimates of $b$, with $p=1$ for the first two cases. Set
$$
 \begin{split}
       G(t)&=L(t)+\nu t-r_2-2r_3-\eta-100/b_-,\\
       W(t)&=t+r_3+2\eta+\min(N_h/b_-,1/p)+100/b_- .
 \end{split}
$$
The rounding in (4) uses at most $34/b$ beyond the losses of (2) in the first bound and $(N+44)/b$ in the second. Hence $(g_*-C_*)/b\ge G(t)$ and $U_*/b\le W(t)$.

The [rational checker](verify_three_levels.py) divides each dyadic range into 16 equal parts. On every affine piece in $0\le t\le D_1/(\nu+1)$ it selects a pair $q,j$ from its list with $\sigma<\sigma(q,j)$ of HarmonicEntrance. Put $V(t)=\max(W(t),q\sigma/b_-)$. It checks
$$
        \frac{\sigma}{V(t)}>\log q+4,\qquad
               \sigma G(t)>V(t)\log(1+b_+V(t)/\sigma) .             \tag{7}
$$
The first test needs only the right endpoint. The right side of the second is convex since $x\log(1+b_+x/\sigma)$ is convex increasing for $x\ge0$. Use both endpoints with the same pair, bisecting if needed. The logarithm arguments may be rounded upwards to integers before the rational series estimate. This covers the entire interval. The smallest tested difference in the second inequality after division by $V(t)$ exceeds $.0087$.

Now $\lambda_0=\sigma/(bV(t))$ satisfies the hypotheses of HarmonicEntrance since the digit mass is at most $1+1/\lambda_0$. This proves sufficiency. $\square$

**Reproduction.** Run [the scalar tests](verify_three_levels.py) and the full command in [OrderedGrid](../comparison/OrderedGrid.md). The first tests all width intervals and the second supplies the phase estimates. The ranges at and above $2^{22}$ have the separate proof cited at the start.
