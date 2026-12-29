# The meeting criterion from base $2^{25}$

**Status.** Hand proof candidate with rational inequalities and a finite grid of frequency estimates. The grid covers intervals of parameters, independently of the radices, phase words and starting heights in the theorem. This proof has not been formalized in Lean.

**Theorem.** Let $b\ge2^{25}$ be an integer, $D=b-1=2^\alpha m$ with $m$ odd, and $s_b$ the digit sum in base $b$. Fix any integer $e\ge0$ and put $T_e(x)=x+s_b(x)+e$. For integers $x,y\ge0$ with $x+e,y+e>0$,
$$
 \boxed{\quad\exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
          x+e\equiv2^l(y+e)\pmod m\ \text{for some }l\ge0 .\quad}    \tag{1}
$$

Necessity follows from $T_e(x)+e\equiv2(x+e)\pmod m$. The zero label is covered in every base by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Use [SignedEntrance](SignedEntrance.md) for $b\ge2^{26}$. For a nonzero label of length $\ell$ put $P=b/\ell$. [BlockEntrance](BlockEntrance.md) gives sufficiency for $P\le3.01$ and [AlignedEntrance](AlignedEntrance.md) gives it for $P\ge48$. We prove the remaining assertion, with a slight overlap:
$$
             B=2^{25}\le b<2B,\qquad 3\le P<48 .
$$

We use the negative stable lift of the label. Its cycle of fractions $\alpha_i$ has the same period $\ell$. Three changes are important. The order-two comparison charges actual jumps of the argument slope. A bound for the time lost at the first downward crossing gives a smaller second rotation width. This leaves only three further fractional parts to retain, reducing the range of slopes in the first comparison.

## 1. Three remaining digits

Use the continuous centered field $f$ of [JumpSpectrum](../comparison/JumpSpectrum.md), $G=Rf$ and the row parameters $d,C_{\rm sp},\eta_2$ of (1)–(2) there, writing $C_{\rm sp}$ for its spectral charge bound. The full means satisfy $|f_0(z)-(1/2-z)|,|f(z)-(1/2-z)|\le d\le.035$. By [RotationAreas](../comparison/RotationAreas.md) and [LayeredProfile, (1)](../comparison/LayeredProfile.md),
$$
 \begin{gathered}
 .077<p_1<.087,\quad .118<d_1<.128,\quad
 p_2<.031408+d,\quad q_2-1>.0018,\quad d_2<.0225,\\
                 G(x)-G_-(x+1+\theta)\ge1/4\qquad(\theta>0).
 \end{gathered}                                                     \tag{2}
$$

In [DigitProfile](../comparison/DigitProfile.md) use the input $G$, with $J=3$ and initial data $a_1=p_2$, $Q_1=q_2$, $w_1=d_2$. The straight-line bound, protection of integers and preservation of the geometric speed bounds are as in Section 2 of LayeredProfile. We take
$$
             r=.000061,\qquad E=150/B,\qquad
                       \eta=\eta_2+.00165 .
$$
By (2) and [SignedEntrance, Section 6](SignedEntrance.md) the first positive gain is at least $\min(u,1/2)/6$. The two-hit counts of DigitProfile with depth 22 and eight subdivisions require numerators at most 221 and 2019 in units $1/B$, each below $B(r-2/D)$. Both two-hit times in the next time units are below $1/10$. These give the tests for constructing returns and for starting the final unwrapped launch $Z_3$ at $a_3-r$.

Here are details of the descent calculation. As long as $u\ge0$, the magnitude of negative speed of $G$ at $q_1+u$ is bounded by $.54+u$, since $q_1=1+p_1-d_1<.969$ and the lower affine constant for the geometric estimate is $.5-d$. Apply the argument of (11) of DigitProfile to the ordinary rotation $RG$. The function in that test can be taken to be $x\mapsto\log(1+x/1.54)$ with no rounding error. Indeed within an open strip the variable $z$ of (9) there satisfies $z'\le1.54+z$ at $z\ge0$ and $z'\le1$ below zero. The third iterate from one is greater than $.128+.0225$. With $q_2\le q_1+d_1$ this proves $M_1(u)\le1/3$ through $u=.0225$, in the notation of DigitProfile.

For the next application take [RoundedDescent](../comparison/RoundedDescent.md) with 129 equal cells on $[0,1]$ and $V=10$. The elementary speed estimate in its last paragraph applies since $Q_j\le1+p_2$ and $j\le3$. Throughout, a geometric bound for $M_j(u)$ is $1+p_2-(.5-d)+u$. Even with $1/129$ added for the right-hand end of the cell the intercept is below $.62$. Thus we may iterate $x\mapsto\max(0,\log(1+x/1.62)-E)$ in (11) of DigitProfile. Applying (10) there first with the constant bound $1/3$ on $[0,.0225]$ gives
$$
           w_2\le s=.0225/4+151/B .
$$
The sixth iterate from one exceeds $.0225+s$. Thus $M_2(u)\le1/6$ through $u=s$. The width estimates themselves need only the constant bounds up to the indicated endpoint, so can use a single cell there. We obtain
$$
 \begin{split}
 w_3&\le s/7+151/B<.00081,\\
 a_3-w_3-r&\ge q_2-1-3r-302/B>0,\qquad a_3\le p_2<.066408,\\
 Z_3(u)&\ge2/b\qquad(1/10\le u\le1).
 \end{split}                                                       \tag{3}
$$
The second line uses the two losses in $Q_{j+1}\ge Q_j-r-151/B$. It also keeps all preceding costs positive inductively, justifying the straight-line comparison at each construction.

## 2. Transfer to the integer clock

Use target $H_0=b^5$, period $M=b^4$, $R=b^2$, and integer costs
$$
 d_-=\lfloor b(a_3-w_3-r-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a_3+\eta)+8\rceil,\qquad C=1-d_- .                   \tag{4}
$$
The constant 32 allows a longer signed line at this smaller order. We use the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md), with $k=5$ and signed lower inputs on $[-H_0,H_0)$. As in [ShortProfiles, Section 1](ShortProfiles.md) the optimizing argument $w_i$ is within $9b$ of the input and the increments are at most $11b$ in absolute value for reduced costs of magnitude at most $2b$.

Here are the precise changes to [LayeredProfile, Section 3](../comparison/LayeredProfile.md). Use units $b^2$ for time and $b^3$ for height, $t=i/b^2$, $X=x_i/b^3$. Let
$$
       \gamma=1+b^{-1}+b^{-2},\quad
        N(t)=\sum_{l=0}^2\lfloor t/b^l\rfloor,\quad
        H=\frac{\delta+(t-X)/R}{D}
$$
for the reduced cost $\delta$. In particular $|H-\delta/b|\le4/D$. The exact identity on whole blocks of $b$ steps starting at $i=Qb$ has order-two integer cost and moving cost
$$
 \delta'=\delta+Q+D(m'-N(t)),\qquad
       H'=H+\gamma(t-X)-N(t)+m' .                                  \tag{5}
$$
Here $m'$ bounds $\sum_{l=3}^5\lfloor w_i/b^l\rfloor$ from above for the lower comparison or from below for the upper. This follows by expanding the signed digit sums and using $b/D=\gamma+1/(RD)$. In the unwrapped lower comparison the omitted highest floor is nonpositive until stopping. The phase is unchanged because $Qb\equiv Q\bmod D$.

Take
$$
 \begin{gathered}
 C_0=1.012,\qquad V=3.65,\qquad h=.00074,\qquad
 R_*=(1.013V/h+800)/b,\\
       \rho=4R_*,\qquad g_0=R_*+1221/b .
 \end{gathered}
$$
Shift the reference clock to $t-\rho$ on the lower side and $t+\rho$ on the upper. We have $\rho<.003$, $g_0<.001$ and
$$
                h+b(\rho+g_0)/D+1/b<\eta-\eta_2 .
$$
Before the shift corrections the arguments consist of the cost and a difference of two sums of three fractional parts. The translations in Section 3 below cancel the extra cost in the intended strip. Thus the absolute arguments are at most $3+.066408$ except on the signed line, where the argument is $a_3-r-1$. At a mismatched clock the lowest fraction is at least $1-\rho$ on the lower side or at most $\rho$ on the upper, so the additional unit and $1/b$ adjustment in (8) and the subsequent proof of LayeredProfile still give arguments within $[-3.08,3.08]$. The geometric bounds with intercepts $.5\pm d$, together with $-x\le G(x)\le G_-(x)\le1-x$, give $|Y'|,|1-Y'|<3.64$ on the references. The bound $V$ therefore suffices including the factor $\gamma$.

On an excursion from $20/b$ towards $g_0$ of the adverse gap, cut at actual and shifted clock integers. The number of pieces is at most $2T+3$ in duration $T$. Within each piece group at most $\lfloor bh/V\rfloor$ complete blocks while the spatial staircase is fixed. By (5) the lower rule compares to the infimum of the reference argument minus the mismatch indicator and $1/b$, and the upper to the supremum plus the indicator and $1/b$, with tolerance $\eta_2$. Thus JumpSpectrum applies with displacement charge $C_0/b$ per group. Each mismatch has gain at least $1/4$ per time by (2).

There are at most seven changes of the height staircase per piece, by two monotone portions and variation below $3.64$. Counting both sides of a contact, at most 18 omitted blocks of cost $18/b$ and 19 extra groups suffice. The line joins are at shifted integer times. Since $bh>10000$ and $C_0\cdot1250/1249<1.013$, the fixed cost is below $400/b$ per piece. Thus the adverse increase is at most
$$
         R_* T+1200/b-(\rho T-\rho)/4=R_*+1200/b<g_0-20/b .
$$
This gives the required bound through any number of consecutive periods of the upper and reversed returns, and on each lower passage.

## 3. Entry, reversal and arbitrary orders

Use units $M,H_0$ for time and height in this section. The gap allowance is now $g_0/R$. We record how the argument of [LayeredComparison, Section 5](LayeredComparison.md) and [SignedEntrance, Section 2](SignedEntrance.md) applies at order five.

For the upper return reduce each cost after removing the clock prefix to $[d_+,d_++D)$. Take the periodic reference $1/b+Y_3(u+\rho/R)$ at cost $a_3+1/b$. For the decreasing clock with coefficient at most $d_-+1$, remove the prefix and increase the coefficient by a multiple of $D$ into $(d_-+1-D,d_-+1]$. Write $c''$ for the result. Complement the reverse height $w$ to $H_0-1-w$, giving the lower comparison at $b+c''$. Use $1-w_3-1/b+Y_3(u-\rho/R)$ at cost $a_3+1-w_3-1/b$. In both cases (4) leaves the required moving-cost separation $\eta$, including the loss $4/D$. Fresh entries at most $H_0/(4b)$ are allowed at every time. The upper comparison stays below $H_0$, and the reverse one has $w<H_0$ with
$$
                     w+1\le(w_3+1/b+g_0/R)H_0
$$
at each aligned end.

Take $K_*=bw_3+20$, an integer. Use the following signed reference at $s=u-\rho/R$ in the first period:
$$
 Y(s)=
 \begin{cases}
     s-K_*/b&0\le s\le K_*/b,\\
     Z_3(s-K_*/b)&K_*/b\le s\le1,
 \end{cases}
 \qquad A=a_3-r-K_*/b .
$$
Both finer fractions cancel on the line. Its argument is $a_3-r-1$ where $G\ge1$ since $f>1$ there, by comparison with the line of slope one. The following launch has exactly its own argument. The lower moving cost is at most $A-\eta$ by (4). The signed start may have the preceding small deficit at clock zero, or may start nonnegative after omitting at most $K_*/b$ of the period. In the former case the extra reserve exceeds $2/b$, covering the loss $11\rho/R$ before the reference starts. In the latter case start the comparison at the later of the entry and $\rho/R$. This is still on the negative line. We stay within the signed chart and finish at height at least $2/b-g_0/R$ unless successful already, by (3) and $K_*/b<.01$.

For the next periods $i=1,\ldots,b-1$ use $i/b+Z_3(u-\rho/R)$ in the unwrapped chart at cost $a_3-r+i/b$, absorbing the prefix $i$. The excess $1/b-g_0/R$ at the start pays for the omitted short interval. The height remains positive and ends at least at $(i+2)/b-g_0/R$ unless it reaches one earlier. In the last period the passage is strictly before clock $H_0$ by (3).

At a higher carry of order $v\ge5$ with possible reverse entry $L=Dv+d_-$ above $H_0/(4b)$, use [TransportComparison, Section 6](TransportComparison.md) at fresh fraction $1/b$. Its reverse induction applies since $505b<H_0/(4b)$. With $l=\max(5,\lceil\log_b L\rceil)$ it gives $w+1\le2b^{l+1}\le8b^3 L$. In this branch $v>b^3/5$, enough for the digit estimates there. Indeed $8b^3 L<b^7v<b^v$ and during recovery $D(8+\log_2 v)+5D+2|d_-|< L/2$ bounds the terms opposing the decrease in the deficit rule. The deficit therefore decreases by at least $L/2$ per input. The recovery time is at most
$$
                 16b^3+1<20 M/b\le K_*M/b .
$$
This is the reason for the extra time in the signed line. At smaller entries use the reversed bound directly. Thus the continuation at intervening carries is exactly the signed induction of [ShortProfiles, Section 4](ShortProfiles.md).

For an ordinary start at clock zero or one take $I=M+1$ in [WeightedBridge, Section 1](WeightedBridge.md). A first negative output by $M$ is allowed. Otherwise the signed comparison through $M$ supplies the same reserve for later periods. A start at height at least $H_0$ through clock $I<H_0$ already has the required strict lead. This gives both common exit clauses at $C$ for all sufficiently high targets. The upper amplification to arbitrary floors uses [EffectiveTail, Section 4](EffectiveTail.md), with $h=5$ and the continuous upper comparison over successive blocks as in ShortProfiles. For its large pivot branch the inequality $\log_{10}(2(v+5))\le v/100$ holds already at $v\ge500$. Hence all exact finite-peak thresholds satisfy $2-d_+\le c_i\le C$. For the upper inequality one may use the second common exit clause at fixed height large enough in each prescribed progression and let the target tend to infinity.

## 4. The entrance test

Use $c=\min c_i$, $g_*=\min g_i$ and $N\le3\cdot26^2$ as in [HarmonicEntrance](HarmonicEntrance.md) and [CircularReturns](CircularReturns.md). We have $C\le\lceil b/3\rceil$ and $d_+/b<.082$ by (3)–(4) and $\eta<.015$. Since $g_i\le\lceil b/2\rceil+8$, the size conditions $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i(g_i-c)<.68b$ follow.

Put $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}\ge.5-d$. By [RewardShift, Section 4](../comparison/RewardShift.md) and the intermediate rows of its [checks](../comparison/verify_reward_shift.py) we have $g_*/b>\lambda-\gamma_*$ with the following values, in order of the eleven intervals of JumpSpectrum:
$$
       10^4\gamma_*=(195,163,88,61,49,42,35,35,28,26,26).
$$
Use
$$
 \begin{split}
 G_*&=.5018-d-\gamma_*-\eta-3r-500/B,\\
 W_*&=.00081+r+2\eta+2100/B .
 \end{split}
$$
Then $(g_*-C)/b\ge G_*$ by (3), and $(C-c+N+3)/b\le W_*$ by (4) and $3\cdot26^2+45<2100$.

Split the radix range at $(33/32)B,(36/32)B,(48/32)B$. For each of the 44 rectangles the [checks](verify_three_digits.py) use the lower endpoint for the tolerance $\eta$ and upper endpoint $b_+$ in the logarithm. They choose $u$ in tenths from 26 upwards, and $(q,j)=(10^6,6275)$ if $10^6u\le B$, otherwise $(500000,3392)$. They verify
$$
    \log(1+b_+/u)<uG_*,\quad qu\le B,\quad
               u\ge\log q+4,\quad uW_*<\sigma(q,j)
$$
with $\sigma$ from HarmonicEntrance. The largest charge $uW_*$ is below $.932539$ and every charge is below its own bound by at least $.004846$. Taking weight $\exp(-u/b)$ proves (1). $\square$

For reproduction use `python -B verify_three_digits.py` here, and `python -B verify_jump_spectrum.py --grid --jobs 14` from the comparison directory. The latter includes all divisor bounds. The area and entrance script uses exact rational inequalities and the one-sided approximations of the linked checks.
