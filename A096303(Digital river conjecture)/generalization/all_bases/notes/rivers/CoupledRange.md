# Meeting when the period is at most one forty-eighth of the radix, from $2^{23}$

**Status.** Hand proof candidate with [rational checks](verify_coupled_range.py). This handles periods growing linearly with the radix. The separate [result for periods at most ten](ShortPeriodBand.md) starts at $2048$.

**Theorem.** For an integer $b\ge2^{23}$ set $T_e(x)=x+s_b(x)+e$ where $s_b$ is the digit sum and $e\ge0$ a fixed integer. Let $m$ be the odd part of $b-1$. Suppose $x,y\ge0$ are integers with $x+e,y+e>0$, and the doubling cycle of $x+e$ modulo $m$ has length $\ell\le b/48$. Then
$$
 \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
   \quad\Longleftrightarrow\quad
 \exists k\ge0:\ x+e\equiv 2^k(y+e)\pmod m .
$$

Necessity follows by reduction modulo $m$. For the converse use [UniformEntrance](UniformEntrance.md) at $b\ge2^{24}$ and [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label. Take the negative stable lift of the remaining label, with phase fractions $\alpha_i$ and
$$
 B=2^{23}\le b<2B,\quad D=b-1,\quad P=b/\ell\ge48,\quad
 f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor),
 \qquad\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}.
$$
Use $p_i,q_i,d_i$ from [RotationIteration](../comparison/RotationIteration.md) for $f_0$. Write $g_*,c$ for the least first speed-$b$ and finite-peak coefficients on the rotation orbits as in [HarmonicEntrance](HarmonicEntrance.md).

The key to using fewer digits is to bound two quantities together. A wider final return gives a larger lower endpoint of the cost interval. Keeping this increase makes the narrow end the only one that needs a numerical test.

## 1. Common integer and harmonic parameters

In both regimes use order five, height $H_0=b^5$, clock period $M=b^4$, and the following costs for a final return of cost $a$, rounded height $w$, launch reduction $r$ and transfer tolerance $\eta$:
$$
 d_-=\lfloor b(a-w-r-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a+\eta)+8\rceil,\qquad C=1-d_- .                      \tag{1}
$$
Here $d_\pm$ are integer costs, distinct from the rotation widths. We justify the common early exit at $C$ and $c_i\ge2-d_+$ in Section 4. We have $N\le1392$ by [CircularReturns, (2)](CircularReturns.md) with at most 24 bits, since $D>60\cdot24^2$. Set $U=C-c+N+3$.

For $P_0\le P<P_1$ let $\delta$ be the last mean bound of [CosetEnergy, (3)](../comparison/CosetEnergy.md) with
$$
    \delta_0=2P_1/B,\qquad \Gamma_0=(P_1-1)/2896,\qquad
    h=\left\lfloor 2896/(P_1-1)+1/2\right\rfloor .
$$
We use this only through $P_1\le1050$. Thus $\lambda\ge1/2-\delta$. Also
$$
        g_*/b>\lambda-\beta,\qquad
 \beta=
 \begin{cases}
   .6/P_0+64/B&\delta\le.08,\\
   .8/P_0+64/B&\text{otherwise},
 \end{cases}                                                       \tag{2}
$$
allowing the second row whenever the first applies. Use the full-period proof of [DriftPenalty, Section 2](../comparison/DriftPenalty.md). For the first row $\mu=\lambda-.34/P>.40$, and for the other $\mu=\lambda-.54/P>0$ by [BinaryWidth, (2)](../comparison/BinaryWidth.md). In (2) there the coefficient is negative since $t\le.501/P$ and $P\ge48$. The same potential calculation gives $E\le(\ell/4+36)/b$ since $M_{\rm pot}+1<2^{34}$, and $E/(1-E)<.26/P+64/b$.

Each row gives numbers $G,W,\nu,t_*$ such that for some $0\le t\le t_*$,
$$
             (g_*-C)/b\ge G+\nu t,\qquad U/b\le W+t .               \tag{3}
$$
The integer roundings in (1) use at most $34/B$ in the first bound and $(N+44)/B$ in the second, in addition to the profile errors. For a radix interval $[b_-,b_+)$ use harmonic parameters
$$
 \begin{array}{c|rrr}
    &q'&j&\sigma\\\hline
   48\le P<320&100000&833&.919\\
   P\ge320&5000&71&.874
 \end{array}
$$
with $\sigma<\sigma(q',j)$ in HarmonicEntrance. Take $u=\sigma/(W+t)$. It suffices to check
$$
 \begin{split}
 q'\sigma&\le b_- W,\qquad \sigma/(W+t_*)>\log q'+4,\\
 \log(1+b_+ W/\sigma)&<\sigma G/W,\qquad
        1+\log(1+b_+(W+t_*)/\sigma)<\nu\sigma .                    \tag{4}
 \end{split}
$$
Indeed the derivative of $z\log(1+b_+z/\sigma)$ is below $\nu\sigma$ on $[W,W+t_*]$. Thus $\log(1+b_+/u)<u(G+\nu t)$ and $uU/b\le\sigma$. With weight $\exp(-u/b)$ the digit weight sum is bounded by $1+b/u$.

## 2. Four fractional parts at $P\ge320$

Apply [DigitProfile](../comparison/DigitProfile.md) directly to $f_0$, starting with $a_1=p_1,w_1=d_1,Q_1=q_1$. Write $Q_i=a_i+1-w_i$. For the next three returns take
$$
        10^6(r_2,r_3,r_4)=(9,52,303),\qquad r=r_4,\quad S=r_2+r_3+r_4.
$$
Use the first gain $z/(2+z)$ in [AlignedEntrance, Section 2](AlignedEntrance.md). With 32 subdivisions and grid depth 18 the one-hit numerators are $67,429,2531$ in units $1/B$. These suffice at $r_i-2/D$ with times below $.01$ in the next units. The successive losses in $Q_i$ are at most $r_{i+1}+25/B$ by [InverseSeams, Section 3](../comparison/InverseSeams.md), as each return is constructed. The initial margin $\lambda+q_1-1\ge1/48>S+r+75/B$ by BinaryWidth ensures existence and the final launch. Also $a_4-w_4-r>-.11$ by $q_1>15/16$ from [SignedEntrance, Section 3](SignedEntrance.md). By InverseSeams there is $t\in[0,(13/72)/36]$ with
$$
                   w_4\le50/B+t,\qquad Q_4\ge q_1-S-75/B+35t .       \tag{5}
$$
In particular $w_4+20/b<.01$. Use [OneCrossing, Section 1](OneCrossing.md) for the reserve $1/b+.02/b^3$ from time $.98$ on in the launch at $a_4-r$. The frequency of $01$ is at least $1/48$.

Take
$$
            \eta=2.85/P_0+600/B,\qquad
           g_0=1/(4P_0)+3/P_0^2+433/B .
$$
The angular speed before multiplication by $b/D$ is at most $5.17$. Indeed there are four fractional parts in each variable, the cost before level translations lies in $[-.11,1/6]$ and $-z\le f_0(z)\le1-z$. On the signed line the argument is constant. We have $g_0<.001$ and
$$
           5.17b/(2DP_0)+10/b+(b/D)(g_0+108/b)<\eta .
$$
Thus the whole-interval proof of [SlidingAverage, Section 2](../comparison/SlidingAverage.md) gives adverse height below $g_0/b^3$ in the top units. Its count and staircase formulas hold at four parts by [ProfileTransfer](../comparison/ProfileTransfer.md). The phases continue across periods after removing the prefixes, also in the reversed comparison, as in SlidingAverage.

For any lower bound $L$ on $g_*/b+q_1-1$ take in (3)
$$
       G=L-r-S-\eta-120/B,\quad W=r+2\eta+1500/B,\quad
               \nu=35,\quad t_*=(13/72)/36 .                       \tag{6}
$$
Use $[B,2B)$ and the following three groups of rows.

* From $320$ to $1050$ the successive endpoints are $320,340,400,480,640,800,960,1050$. Use $L=7/16-\delta-.8/P_0-64/B$ by (2).
* From $1050$ to $1950$ the endpoints are $1050,1200,1500,1800,1950$. Take $z=(7/33)(1-P_1/2896)$ from the frequency-one bound on $\lambda$ in AlignedEntrance, Section 1. Use $L=\min(.09,.75z+z^2/2)-2.42/P_0-40/B$ by [CyclicPrefix, (2)](../comparison/CyclicPrefix.md).
* From $1950$ use $L=.75v+.9v^2-2.42/P_0-40/B$ by the same theorem. The values for the frequency $v$ of the last two zeros immediately preceding a one are
$$
\begin{array}{rr|rr}
 P_0&P_1&k&v\\\hline
 1950&2100&13&.062\\
 2100&2300&13&.060\\
 2300&2700&14&.058\\
 2700&3500&15&.054\\
 3500&\infty&&1/24
\end{array}
$$
Use the three-state count of [LayeredComparison, Section 2](LayeredComparison.md) for 24-bit words with weight $1/k$ on the first four rows. The cycle gives at least $B/P_1$ distinct words. On the last row group a zero run with the following one run. Each run has length below 24, giving at least one count per 24 positions on average.

## 3. Aligning clocks at $48\le P<320$

Use the following rows, with the last column the denominator of a velocity drop.
$$
\begin{array}{rr|r@{\qquad}rr|r@{\qquad}rr|r}
 P_0&P_1&k&P_0&P_1&k&P_0&P_1&k\\\hline
 48&50&4&64&80&5&128&180&5\\
 50&56&4&80&100&5&180&256&6\\
 56&64&4&100&128&5&256&320&7
\end{array}
$$
Choose a simultaneous velocity $F$ by [ClockMatching](../comparison/ClockMatching.md), with $C_0=1.022$ and
$$
 \eta_2=.5/P_0+20/B,\quad e_c=1.32/P_0+1000/B,\quad
                          e_g=2.82/P_0+1000/B .
$$
Exactly as in [MatchedRange, Section 1](MatchedRange.md), $F$ lies between translates of $Rf_0$ by $e_c$ on $|x|\le1.26$ and by $e_g$ globally. The location estimates with speeds 3 and 6 and $C_0>1+1/P_0+500/B$ are checked on each row.

### 3.1. Gain and return

Write $u=.581-2\delta$, $v=.582+2\delta$, $A(z)=z-\log(1+z)$. Then
$$
        d_{\min}=A(u)\le d_1\le d_{\max}=\min(13/72,A(v)).
$$
As in [ReturnSeparation, Section 1](../comparison/ReturnSeparation.md) take $L_0=1+(1-2\delta)/v$. The expansion argument applies through radius $.1$ since $p_1+.1<.5-\delta$, $q_1+.1<1.5-\delta$. For $j=k,2k$ put
$$
 R_j=\max\left\{\frac1{L_0^j-1},
          \frac{1-d_{\min}}{(1+u)L_0^{j-1}-1}\right\}.
$$
At distances just above $R_j$ on the respective sides of $p_1,q_1$, the magnitudes for $Rf_0$ are at least $1/j$. On the positive side repeat the comparison at integer times after $j$ periods. On the negative side the initial partial period gives excess at least $(1+u)s$ at distance $s$, since $\phi(z)=1/(1-f_0(z))\le1/(1+u)$ for $z\ge1+p_1$. This is the computation in [FirstDrop](../comparison/FirstDrop.md), valid also at jumps by integration above $q_0$ as in RotationIteration. The following $j-1$ periods multiply the excess by at least $L_0$ until a hit, and the target excess is at most $1+s-d_{\min}$.

The checks give $R_k<.1$, $R_k+R_{2k}+2e_c<d_{\min}$ and $.5-\delta-2e_g>1/k$. Thus
$$
                       F(x)-F_-(x+1+\theta)\ge1/k\quad(\theta>0).
$$
For opposite weak signs either one large radius is exceeded or both smaller ones are exceeded after the central shifts. Compare at the specified points and use monotonicity farther out. For equal strict signs use the last inequality and the geometric and linear estimates of ReturnSeparation, Section 3.

Use bars for the sign data of $F,RF$. As in MatchedRange,
$$
 \begin{split}
  \bar p_2&\le\min(1/6,.031408+\delta)+e_c<.172,\\
  \bar q_2-1&\ge\max(-1/16,.0163-\delta)-e_c,\\
  \bar d_2&\le(d_{\max}+2e_c)(1+2\delta+2e_g)/4<.066 .
 \end{split}                                                       \tag{7}
$$
The integrals comparing $\bar p_2,\bar q_2$ fit the central range by $p_2\le1/6$ and $p_2>.0314-\delta$. Apply DigitProfile with input $F$, $a_1=\bar p_2,Q_1=\bar q_2,w_1=\bar d_2$ and two more fractional parts. Take $10^6r=202,228,253,283$ at $k=4,5,6,7$ respectively, both for the two returns and for the final launch. The gain $\min(z,1/2)/(k+2)$ from SignedEntrance, Section 6, gives the two-hit tests at $r-2/D$ using depth 20 and eight subdivisions. Their times are below $1/10$ in the next units. The resulting launch has height at least $2/b$ from time $1/10$ on. The straight upper comparison is valid since $a_3-w_3-r>-.11$ by (7) and the endpoint losses below, and $F(z)\le(.5+\delta+e_g-z)_+$ with $\delta+e_g<.17$.

### 3.2. A second use of inverse time

Let $p=\bar p_2,q=\bar q_2,d=\bar d_2$. The moving-seam argument of InverseSeams, Section 1, works with input $F$. We have $F_-(p)<1$ by the geometric upper bound and $p\ge q-1>-.11$. Thus $\phi=1/(1-F)$ has integral one on $[p,p+1]$ and total positive excess $d$ there. Put $\Psi(z)=\int_{1+p}^{1+p+z}\phi$ for $z\ge0$. At cost $q+s$ the initial inverse time satisfies $\Psi(z_1)\le s$. On subsequent periods the first inequality of (3) there gives
$$
      \Psi(z_{i+1})\le z_i+d,\qquad
          \Psi(z)\ge H(z)=\log(1+z/1.85).
$$
Indeed $F(x)\ge-(x-.5+\delta+e_g)_+$ and $.5+p+\delta+e_g<.85$. A hit requires final excess at least $1-d\ge.934$. Working backwards from $.934$ gives thresholds
$$
         h_1=H(.934),\qquad h_{i+1}=H(h_i-.066)\quad(i=1,2).
$$
They exceed $.40,.16,.05$ respectively. Hence the negative speed of $RF$ at $q+s$ is bounded by $1/3,1/2,1,2$ on the successive intervals ending at $.05,.16,.40,1$, using the geometric estimate for the last.

In RoundedDescent use four cells with time error $25/B$ and $\epsilon=26/B$ including rounding. Put $y_i=1+a_{i+1}-Q_i$. From the first two cells up to $.066$ we obtain
$$
 w_2\le(3/11)(y_1)_++\epsilon<.019 .
$$
Indeed the height gain in the bound has slope $1/4$ through $.05$ and $1/3$ thereafter. With the four indicated cells the fourth iterate from one of the lower time map, after subtracting $25/B$ at each step, exceeds $.066+.019$. Thus DigitProfile, (11), gives $w_3\le(y_2)_+/5+\epsilon$.
Consequently, for some $0\le t\le .066\cdot3/55$,
$$
            w_3\le 2\epsilon+t,\qquad
                  Q_3\ge\bar q_2-2r-2\epsilon+(52/3)t .             \tag{8}
$$
Take $t=(w_3-2\epsilon)_+$. For positive $t$ we have $w_2\ge y_2\ge5t+5\epsilon$, then $y_1\ge(11/3)(w_2-\epsilon)$. The two increments $y_i-w_{i+1}$ give at least $40t/3$ and $4t$. For zero $t$ the two endpoint losses are at most $r+\epsilon$ each.

### 3.3. Integer transfer

Use Sections 2–3 of [ThreeDigits](ThreeDigits.md), with $C_0$ as above. For $P_0\le50$ split the radix at $5B/4,6B/4$ with successive group tolerances $10^6h=1570,1400,1280$. Otherwise use the whole range with $10^6h=1700$. Take
$$
 R_*=(1.023\cdot4/h+520)/b_-,\quad \rho=kR_*,\quad
 g_0=R_*+801/b_-,\qquad
                 \eta=\eta_2+h+(B/D_B)(\rho+g_0)+2/b_- ,
$$
where $D_B=B-1$. The checks give $\rho<.003,g_0<.001$. The pre-adjustment arguments have magnitude at most $3.18$ by (7) and the lower cost bound. The lowest clock fraction on a mismatch absorbs the additional unit as in ThreeDigits. The geometric bounds give $|Y'|,|1-Y'|<3.89$, so the continuous argument speed fits 4 including the factor $b/D$. On the signed line the argument is $a_3-r-1$ with $F$ at least one by the global location, since $\bar p_2+\delta+e_g<.5$.

Use at most $\lfloor bh/4\rfloor$ blocks per group with $bh>10000$. Within a piece of duration at most one the height has at most two monotone parts and variation below $3.89$, hence at most six staircase changes. At most 14 omitted blocks cost $16/b$ each by $11+3.89+1/4<16$, and at most 15 further groups cost $C_0/b$ each. This fits $260/b$. The $2T+3$ pieces in duration $T$ therefore give adverse growth at most
$$
                   R_*T+780/b-(\rho T-\rho)/k<g_0-20/b
$$
by the drop above. The adverse error in the top units is below $g_0/b^2$.

In (3) use
$$
 \begin{split}
 G&=\max(.5163-2\delta,.4375-\delta)-e_c-\beta-\eta-3r-120/B,\\
 W&=r+2\eta+1500/B,\qquad \nu=52/3,\quad t_*=.066\cdot3/55 .
 \end{split}
$$
These follow from (2), (7) and (8).

## 4. Passage and conclusion

Use the upper return translated by $1/b$ and the complemented reverse return translated by $1-w-1/b$, at costs shifted by the same amounts. Formula (1) leaves the required separation even after the $4/D$ moving-cost error. The estimates of [ShortProfiles, Section 2](ShortProfiles.md) in the direct case and ThreeDigits, Section 3, with the displaced clock in the matched case give, for fresh entries through $H_0/(4b)$, a uniform upper cap below $H_0$ and reverse deficit plus one at most $(w+1/b+g_0/R)H_0$ at aligned ends. Here $R=b^3$ in Section 2 and $b^2$ in Section 3.

Both cases permit the signed line of length $w+20/b<.01$ followed by the shortened launch. On the direct line $f_0(a-r-1)\ge1$ since $a\le p_1$. The direct reserve after the first period exceeds $1/b$ after the adverse error. The matched reserve is at least $2/b-g_0/R$, covering the omission at each restart from the clock shift. On subsequent periods translate the height and cost by $i/b$, $1\le i<b$, as in ThreeDigits. The final launch attains the target strictly before the deadline. The ordinary start allows a first negative output through clock $M$ by SignedEntrance, Section 2. The carry recovery and upper-floor inductions of ThreeDigits, Section 3, apply with $505b<H_0/(4b)$ and $16b^3+1<20M/b$. This gives the common exit and the bounds $2-d_+\le c_i\le C$ used in Section 1.

In particular $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$, $\max_i(g_i-c)<.68b$ since $d_++10<.18b$ and $g_i\le\lceil b/2\rceil+8$. The 16 direct tests and 13 matched tests pass (4). The smallest margin in the first logarithm test exceeds $.255$. HarmonicEntrance proves the theorem. $\square$
