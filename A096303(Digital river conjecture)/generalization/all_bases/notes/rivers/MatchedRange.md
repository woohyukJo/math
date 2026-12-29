# Meeting for periods at most $b/48$ from base $2^{24}$

**Status.** Hand proof candidate with [rational checks](verify_matched_range.py). We use two exponents in the fast comparison to cover the short periods without a list of exceptional cycles.

**Theorem.** Let $b\ge2^{24}$ be an integer, $s_b$ the digit sum and $T_e(x)=x+s_b(x)+e$ with $e\ge0$ an integer. Take $x,y\ge0$ with $x+e,y+e>0$. If $x+e,y+e$ belong to the same nonzero cycle of doubling modulo the odd part of $b-1$, of length $\ell\le b/48$, then $T_e^i(x)=T_e^j(y)$ for some $i,j\ge0$.

Apply [AlignedEntrance](AlignedEntrance.md) at $b\ge2^{25}$. Set
$$
       B=2^{24}\le b<2B,\qquad P=b/\ell\ge48,\qquad D=b-1.
$$
Use the negative stable lift and write $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$ for its fractions. The labels at the different starting rotations have the same full mean. For the original field $f_0$ use the endpoints $p_1,q_1$ and $d_1=1+p_1-q_1$ of [RotationIteration](../comparison/RotationIteration.md).

Both constructions below use order six with target $b^6$, period $b^5$, the costs $d_\pm$ of [SignedEntrance, (2)](SignedEntrance.md), and upper coefficient $C=1-d_-$. They give the common early exit at $C$ and the lower bound $c_i\ge2-d_+$ on every minimal orbit's exact finite-peak threshold. The first signed start, ordinary entry and unbounded-order inductions are exactly Sections 2 and 8 there. The size tests are $605b<b^5/4$ and $16b^3+1<4b^4$. We give the estimates needed in the profile construction and the bounds $G_*,W_*$ on $(g_*-C)/b$ from below and $(C-c+N+3)/b$ from above. Here $c=\min c_i$, $g_*$ is the least first speed-$b$ coefficient, and [CircularReturns](CircularReturns.md) gives $N\le3\cdot25^2$.

## 1. Clock matching for $48\le P<512$

On a row beginning at $P_0$, use the original mean error $d$ from [CosetEnergy, (3)](../comparison/CosetEnergy.md) at the upper endpoint $P_1$ with $h_0=\lfloor4096/(P_1-1)\rfloor$, rounded up to millionths. Take
$$
 \eta_2=.5/P_0+20/B,\qquad x=1.32/P_0+1000/B,\qquad y=2.82/P_0+1000/B .
$$
Use [ClockMatching](../comparison/ClockMatching.md) with $C_0=1.022$ and select the velocity between translates of $G=Rf_0$ by $x$ for arguments of magnitude at most $1.26$ and by $y$ globally. The two comparison speeds for its location are 3 and 6. Indeed we have $C_0>1+1/P_0+500/B$, and
$$
    H/(2P_0)+1/(4P_0)+3/P_0^2+600/B<\eta_2+z
$$
at $(H,z)=(3,x),(6,y)$. The bounds on $H$ at magnitudes through $1.27+x$ and $4.26+y$ are checked as in AlignedEntrance, Section 3.

Here are the drop denominator $k$, the seed $s$ for the profile, the initial descending slope intercept $m_0$ and the radius $r$ for each row. The intervals include the lower endpoint only.
$$
 \begin{array}{rr|rrrr}
 P_0&P_1&k&10^3s&10^3m_0&10^6r\\\hline
 48&50&5&59&670&695\\
 50&56&5&59&675&695\\
 56&80&5&59&680&695\\
 80&128&5&59&690&695\\
 128&256&6&63&750&765\\
 256&384&7&62&800&845\\
 384&512&9&64&840&980
 \end{array}
$$
To spell out the numerical hypotheses for the sign proof in AlignedEntrance, set $L=1+(1-2d)/(.582+2d)$ and $F(t)=t-\log(1+t)$. We have
$$
 \begin{split}
    (L^k-1)^{-1}+(L^{k-1}-1)^{-1}+2x
          &<F(.581-2d)\le d_1,\\
    d_1&\le d_{\max}=\min(13/72,F(.582+2d)),\\
       (d_{\max}+2x)(1+2d+2y)/4 &<s .
 \end{split}
$$
Both radii are below $.1$, $1/2-d-2y>1/k$, and $m_0>1/2+\min(1/6,.031408+d)+x+d+y$. Thus the argument there gives the drop $1/k$ and all initial width and velocity estimates for the four remaining fractional parts.

Use depth 21 with eight subdivisions for the first gains $\min(u,1/2)/(k+2)$, and two hits at cost reduction $r-2/D$ before $1/10$. With the error $150/B$ from [RoundedDescent](../comparison/RoundedDescent.md), the final width is below $.001$ on each row. The four costs stay above $-.11$ after the width and radius deductions by $q_1>15/16$ and the central location bound. The upper cost is below $.172$. These permit the same four-digit transfer with speed $5.2$ and arguments of magnitude at most $4.25$.

Split the first two rows at $\lfloor4B/3\rfloor$. Write $b_-$ for the lower radix endpoint, $h=.0014$ on intervals starting at $B$ and $h=.0012$ otherwise. Take
$$
  R_*=(1.023\cdot5.2/h+800)/b_-,\qquad
     \rho=kR_*,\quad w_*=R_*+1221/b_-,
 \qquad \eta=\eta_2+h+B(\rho+w_*)/(B-1)+2/b_- .
$$
The checks give $\rho<.003$, $w_*<.001$ and the required strict separation. Apply Sections 6–8 of SignedEntrance with the listed parameters. We have $g_*/b>\lambda-.0032$ by [RewardShift, Section 4](../comparison/RewardShift.md). Thus take
$$
   G_*=\max(.5163-2d,.4375-d)-x-.0032-\eta-4r-700/B,
       \qquad W_*=.001+r+2\eta+1950/B .
$$
These are (4) of AlignedEntrance with the present word length and fast estimate.

## 2. Five fractional parts for all $P\ge512$

Use $f_0$ itself with [DigitProfile](../comparison/DigitProfile.md). For transitions to levels two through five and the last launch use
$$
   10^6(r_2,r_3,r_4,r_5)=(5,28,171,782),\qquad r=r_5 .
$$
For a starting height plus cost reduction $u$ the first gain is $u/(2+u)$ unless the next integer is hit, as proved in Section 2 of AlignedEntrance. At depth 19 with 32 subdivisions the four one-hit activation numerators in units $1/B$ are $68,463,2851,13114$. These suffice at $r_j-2/D$ and hit before $1/100$ in the next time units. We use the actual $r_j$ only at transition $j$ and $r_5$ again for the final launch. We have
$$
           \lambda+q_1-1\ge1/50>
                  r+\sum_{i=2}^5 r_i+5\cdot151/B
$$
by [BinaryWidth](../comparison/BinaryWidth.md). Thus the profile exists, with $a_5-w_5>-.11$, and $w_5+4/b<.01$ by the width calculation below. The last part of the profile uses [OneCrossing, Section 1](OneCrossing.md), with the frequency of $01$ at least $1/50$. Its reserve $.02$ in the bottom units is available also on the shortened period.

At a lower period ratio $P_0$ take
$$
          \eta=3.35/P_0+600/B,\qquad
          w_*=1/(4P_0)+3/P_0^2+433/B .
$$
In the transfer of SignedEntrance, Section 4 the argument speed before multiplication by $b/D$ is at most $6.17$: the sum of five fractional parts lies between zero and five, the cost is in $[-.11,1/6]$ before translations and $-z\le f_0(z)\le1-z$. The signed line has speed one and a constant argument. Hence
$$
     6.17b/(2DP_0)+10/b+(b/D)(w_*+108/b)<\eta,\qquad w_*<.001 .
$$
This gives both returns and the signed passage.

Let $L$ be a lower bound on $g_*/b+q_1-1$. If $d_1\le s$, use the corresponding last width $w_5(s)$ given by the 129 cells of DigitProfile with error $150/B$. Take
$$
 G_*=L-r-\sum_{i=2}^5r_i-\eta-(5\cdot151+128)/B,\qquad
 W_*=w_5(s)+r+2\eta+(30+3\cdot25^2)/B .                            \tag{3}
$$
The lower bound uses (10) of DigitProfile at each transition. We have already included the fast charge in $L$.

### Full-mean bound

For $P_0\le P<P_1$ and an integer $h$ let $d$ be the last bound in (3) of CosetEnergy with $\delta_0=2P_1/B$, $\Gamma_0=(P_1-1)/4096$. Then
$$
                 L=7/16-d-.8/P_0-64/B                              \tag{4}
$$
is available by $\lambda\ge1/2-d$, $1-q_1<1/16$ and [DriftPenalty, Section 2](../comparison/DriftPenalty.md). Its full-period calculation at $\mu=\lambda-.54/P$ applies since $\lambda>.039$, $P\ge512$ and the potential is bounded by $M+1<2^{34}$. For the following rows use $s=.181>13/72$.
$$
 \begin{array}{c|rrrrrrrrr}
  P_0&512&600&750&940&1100&1200&1250&1275&1290\\
  P_1&600&750&940&1100&1200&1250&1275&1290&1300\\
    h&7&6&4&4&3&3&3&3&3
 \end{array}
$$
The listed $h$ at each endpoint is the one used by the checks.

### Larger widths

For $P\ge1300$ we use [TwoExponents, (1)](../comparison/TwoExponents.md). In each column of the two groups below $P\ge P_0$ and $l<10^3d_1\le u$ suffice for $s=u/1000$ and
$$
                     L=l/1000-4.62/P_0-40/B .
$$
The lower endpoint $l$ never exceeds $140$.
$$
 \begin{array}{c|rrrrrrrr}
 P_0&1300&1300&1340&1430&1560&1740&1950&2160\\
 l&140&115&100&90&82&75&68&62\\
 u&181&140&115&100&90&82&75&68\\\hline
 P_0&2500&2800&3200&3800&4400&5400&6000\\
 l&55&50&45&40&36&32&30\\
 u&62&55&50&45&40&36&32
 \end{array}
$$

### Small remaining widths

Use each row for $P_0\le P<P_1$ with $d_1\le s$. The checks confirm that at $P_0$ the available larger-width intervals extend the range $[0,s]$ all the way through $.181$. They remain available throughout that row.

$$
\begin{array}{rr|r|l}
 P_0&P_1&10^3s&\text{bound}\\\hline
 1300&1440&115&(4),\ h=3\\
 1440&1560&90&(4),\ h=3\\
 1560&1680&82&(4),\ h=3\\
 1680&2060&82&\text{cosine}\\
 2060&2320&68&\text{cosine}\\
 2320&2500&62&\text{cosine}\\
 2500&2640&55&\text{cosine}\\
 2640&2750&55&\text{cosine}\\
 2750&2910&55&13,\ 637\\
 2910&3250&50&13,\ 620\\
 3250&3800&45&14,\ 596\\
 3800&5000&40&14,\ 554\\
 5000&6100&36&15,\ 525\\
 6100&\infty&30&1/25
\end{array}
$$

On the cosine rows use $L=\min(.0775,(7/44)(1-P_1/4096))-4.62/P_0-40/B$. This is the frequency-one estimate for $\lambda$ in AlignedEntrance, Section 1, multiplied by $3/4$ as in TwoExponents.

On each row marked with two integers $j,n$, the three-state count of [LayeredComparison, Section 2](LayeredComparison.md) gives the lower frequency $v=n/10000$ for the last two zeros before a one. Use all 25-bit words with weight $1/j$. The cycle contains at least $B/P_1$ distinct such words. The last row uses $v=1/25$ with no count. For all six rows take
$$
                  L=.75v+.9v^2-4.62/P_0-40/B .
$$

## 3. The final inequality

In both regimes $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$, and $\max_i(g_i-c)<.68b$ by $g_i\le\lceil b/2\rceil+8$ and $d_++10<.18b$. In [HarmonicEntrance](HarmonicEntrance.md) take the weight $\exp(-u/b)$, choosing $u$ in hundredths with
$$
    \log(1+b_+/u)<uG_*,\qquad qu\le b_-,\qquad
                 u\ge\log q+4,\qquad uW_*<\sigma(q,j)
$$
on each radix interval $[b_-,b_+)$. Use the first pair satisfying the second inequality among
$$
      (500000,3392),\quad(100000,833),\quad(30000,301),\quad(10000,123).
$$
The nine matched tests and the 38 direct tests pass. Their smallest respective margins in the last inequality exceed $.010949$ and $.001324$. This proves the theorem. $\square$
