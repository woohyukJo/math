# Meeting in all bases from $2^{30}$ using a common phase field

**Status.** Hand proof candidate with finite interval and rational certificates. This proof has not been formalized in Lean. It treats the whole range of nonzero labels without listing individual cycles.

**Theorem.** Let $b\ge2^{30}$ be an integer. Write $D=b-1=2^\alpha m$ with $m$ odd, fix an integer $e\ge0$, and take $T_e(x)=x+s_b(x)+e$ on nonnegative integers with $x+e>0$. For any two allowed starts,
$$
       \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
          \quad\Longleftrightarrow\quad
       \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
       \qquad}                                                     \tag{1}
$$

Use [LogarithmicDepth](LogarithmicDepth.md) at $b\ge2^{32}$. The argument here works for $2^{30}\le b<2^{34}$ and is needed only up to $2^{32}$. The argument below averages the first digit on a moving reference. On long cycles it then feeds the velocity of one rotation into a profile of four further digits. This avoids propagating independent errors through each of those digits. On shorter cycles a weighted count of binary words supplies one of the necessary margins.

## 1. Reduction at a fixed label

Fix the stable lift of the negative of a nonzero label, its period $\ell$, $P=b/\ell$, phase fractions $\alpha_i$ and original field $f_0(z)=\operatorname{avg}_i(\alpha_i-\lfloor z+\alpha_i\rfloor)$. Use
$$
                  \lambda=1-\sup_z\operatorname{avg}_i\{z+\alpha_i\}.
$$
On the rotation orbits of [OrbitWidth](OrbitWidth.md), write $c=\min_i c_i$ for the least finite-peak threshold and $g_*=\min_i g_i$ for the least first fast coefficient. We give two integer costs $d_-,d_+$ for the ordinary comparison
$$
       x_{i+1}=x_i+s_b(x_i)+1-d-s_b(i),\qquad
                           x_i-i-d\equiv D\alpha_i\pmod D .
$$
They give common early exit at $C=1-d_-$ and the linear peak bound at $1-d_+$. Thus $2-d_+\le c_i\le C$ for every orbit. Put $\Delta=C-c$.

In every row below $C\le\lceil b/3\rceil$ and $d_+/b<0.174$. Hence $c+D-1\ge\lceil b/2\rceil+8$ and $\max g_i-c<0.68b$ using [FastLines](../comparison/FastLines.md). Write $t$ for an integer with $b<2^t$ as specified below. In [CircularReturns, (2)](CircularReturns.md) use $N\le3t^2$. For $u\ge40$ we check
$$
       1+2^t/u<\exp(u(g_*-C)/b),\qquad
       u(\Delta+N+3)/b<0.69,\qquad (\Delta+N+3)/b<0.02 .             \tag{2}
$$
These suffice at weight $\exp(-u/b)$ by OrbitWidth, since $L_{\exp(-u/b)}\le1+b/u$ and $\exp(0.69)+0.001<2$. The [certificate](verify_layered_comparison.py) uses a lower rational approximation to the exponential and upper bounds on both widths.

When $P\ge256$ use $g_*/b>\lambda-9/P-1280/b$ by [ShortProfiles, Section 5](ShortProfiles.md) on complete periods. For $P<1200$ the full mean differs from the uniform field by at most $\delta\le0.09$ by [CenteredAverage](../comparison/CenteredAverage.md). Here a second bound is $g_*/b>\lambda-0.042$. In [SlidingAverage, Section 3](../comparison/SlidingAverage.md) take $L_0=\lfloor b/260\rfloor$ and trial coefficient $\lambda-0.0405>0$. The smoothing, phase and motion charges are bounded by
$$
                  0.001+2.5\cdot261/\sqrt b+5b/(260D)<0.0405 .
$$
The spatial charge divided by $b$ is at most $1/780+50/b<0.0015$. This gives the second bound.

## 2. A length condition from binary words

Here $p_1,q_1,d_1=1+p_1-q_1$ refer to the first rotation of the **original** field. For $P\le32768$ we claim
$$
                           \lambda+q_1-1>0.03 .                     \tag{3}
$$
Let $n=\lceil\log_2 D\rceil\in[30,34]$. The length-$n$ binary words of the phase fractions are distinct, since the fractions are spaced at least $1/D$ apart and none is dyadic. Moreover $\ell>2^{n-16}$. In the periodic binary expansion count a zero if it is one of the last two zeros before a one. Write $p$ for the fraction counted. For a finite word count only occurrences of $01$ and $001$ wholly inside it, giving weight exponent $W$. Its average over the cycle is at most $np$.

Take $s=1/15$. The sum of $s^W$ over all length-$n$ words is $Z_n=x_n+y_n+z_n$, with
$$
    (x_0,y_0,z_0)=(1,0,0),\qquad
    (x_{j+1},y_{j+1},z_{j+1})=(x_j+s y_j+s^2 z_j,x_j,y_j+z_j).
$$
The three states count zero, one or at least two trailing zeros. The arithmetic and geometric mean inequality gives $\ell s^{np}\le Z_n$. Similarly $\ell s^{np_0}\le(1+s)^n$ for the proportion $p_0$ of all zeros. The certificate checks
$$
          Z_n<2^{n-16}s^{0.059 n},\qquad
                (1+s)^n<2^{n-16}s^{0.09 n}.
$$
Thus $p>0.059$ and $p_0>0.09$.

Use the minimizer $z$ of $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$ and $H=\frac12\operatorname{avg}_i\|\alpha_i\|$. We have $1-q_1\le H/(1+2H)$ as in [RelativeWidth, Section 1](../comparison/RelativeWidth.md), since $p_1\ge0$. If $z\le1/2$ then $\lambda=z+\Pr(z<\alpha_i<1/2)$. For $z\le1/8$ the probability counts at least the zeros above. For $z>1/8$ use $z$ alone. Hence $\lambda>0.059$. Also $\lambda\ge\min(2H,1/4)$ by RelativeWidth. At $\lambda<1/4$ use $\lambda-H/(1+2H)\ge\lambda-\lambda/(2+2\lambda)>0.03$, and otherwise $H/(1+2H)\le1/8$ suffices.

For $z>1/2$ put $\epsilon=1-z$ and $k=\lceil\log_2(1+1/\epsilon)\rceil$. At $k\le8$ use the lower bound $1/24$ on $\lambda-H/(1+2H)$ in [BinaryWidth, Section 2](../comparison/BinaryWidth.md). Otherwise $\epsilon<1/255$ and $v=\lambda+\epsilon\ge\operatorname{avg}(1-\alpha_i)=p_0$, so $v\ge2H$ too. Thus $\lambda-H/(1+2H)\ge v/2-\epsilon>0.03$. This proves (3).

## 3. Direct profiles for $P\ge1200$

Use Section 2 of [OrbitComparison](OrbitComparison.md) with $B_0=2^{30}$, $t=34$ and the following lower bounds $\omega_0$ on $\lambda+q_1-1$. For a row beginning at $P_0$ take
$$
        r=\max(0.9/P_0+0.00002,r_J),\quad r_5=0.00006,\quad
             r_6=0.00024,\qquad \eta=4.06/P+600/b .
$$
The rows with no first-width restriction start at $d_1\le13/72$ as usual.
$$
\begin{array}{l|rrr}
 P\ \text{and condition}&J&\omega_0&u\\\hline
 [1200,1500)&6&0.272&78\\
 [1500,2000)&6&0.252&84\\
 [2000,3000)&6&0.217&96\\
 [3000,5000)&6&0.160&130\\
 [5000,8000)&6&0.091&215\\
 [8000,10000)&6&0.053&365\\
 [10000,32768),\ d_1\le0.04&5&0.030&620\\
 [32768,\infty),\ d_1\le0.04&5&1/68&1200\\
 [10000,\infty),\ d_1>0.04&6&0.040&480
\end{array}                                                        \tag{4}
$$
The first six use $0.375-\delta$ by $q_1\ge7/8$ and CenteredAverage, (4). The last three use (3) here, BinaryWidth and [TransportComparison, Section 1](TransportComparison.md), respectively.

Take the costs of ShortProfiles, (4), using $r,\eta$ above. To specify all changes with the smaller radix, the [checks](verify_layered_comparison.py) give the two-hit tests at $r-2/D$ in [DigitProfile](../comparison/DigitProfile.md), $J(r+2621/B_0)<\omega_0$ and $(J-1)(r+2621/B_0)<0.005$. The full-profile error $g=1/(4P)+3/P^2+433/b$ fits $g<(r-2/D)/(2+r-2/D)$. The argument fits $\eta$ using $7.2\gamma/(2P)+10/b+\gamma(g+108/b)$ as in OrbitComparison. For the first lowest period take $\beta=r+1.3/P$ again. We have $\beta<0.003$, $1/(4P)+200/b<\beta/(4(2+\beta))$ and $\beta-r+2.17/P+2(1/(4P)+200/b)+100/b<\eta$. Thus the direct first-period comparison and the subsequent minimum principle apply.

The two higher-order bounds needed in ShortProfiles are $(100(J+1)+5)b<b^J/4$ and $16b^3+1<4b^{J-1}$. These hold from $J=5$ on. This gives both integer conclusions of Section 1. Use in (2)
$$
 \begin{split}
     (g_*-C)/b&>\omega_0-J(r+2621/B_0)-\eta-9/P-1300/b,\\
     (\Delta+N+3)/b&\le w_J+r+2\eta+(30+3t^2)/b ,
 \end{split}                                                       \tag{5}
$$
where $w_J$ is the actual rounded width bounded by the indicated profile calculation. This finishes these rows.

## 4. Longer cycles and the order-two estimate

For $P<1200$ use [LayeredProfile](../comparison/LayeredProfile.md). At $P<576$ the field $f$ is the centered average, with the two kernels of [FrequencyGrid](../comparison/FrequencyGrid.md). Otherwise use $f_0$ itself. Both comparisons start with the displacement estimate at order two for $Rf$. The table gives $\eta_2$ in millionths and the weight exponent $u$ for the two radix intervals, using $t=31,34$ respectively.
$$
\begin{array}{r|r|rr|rr}
    & &\multicolumn{2}{c|}{2^{30}\le b<2^{31}}&
           \multicolumn{2}{c}{2^{31}\le b<2^{34}}\\
 P&10^3\delta&10^6\eta_2&u&10^6\eta_2&u\\\hline
 [1,128)&22&6300&43&5000&47\\
 [128,256)&34&5910&45&5000&50\\
 [256,576)&57&5720&50&5000&55\\
 [576,640)&61&5520&48&5520&53\\
 [640,768)&68&4970&50&4970&55\\
 [768,1200)&90&4150&56&4150&62
\end{array}                                                        \tag{6}
$$
The first three entries cover (1) of CenteredAverage. For the remainder use SlidingAverage, (1), with $H\le4.25+1.5+\delta\le5.84$ on the unwrapped argument. Over an entire excursion of duration $T$ this costs $5.84/(2P)+10/b$ in argument and $(12/b)T+1/(4P)+3/P^2+100/b$ in displacement. By [ShiftedSeams, Section 2](../comparison/ShiftedSeams.md) the tolerance $5.84/(2P)+1/(4P)+3/P^2+600/b$ suffices. The error in the period displacement is at most $1.01$ in both cases. Each inequality holds on any starting rotation.

Take $R=b^3$, $B=b^6$, $M=b^5$ and $r=0.00056$. Use the return cost $A_0$, width $w_4$, return $Y_4$, positive launch $Z_4$ and allowances $\eta,\rho,g$ of LayeredProfile, (5) and (7). Set
$$
        d_-=\lfloor b(A_0-w_4-r-\eta)-16\rfloor,\qquad
        d_+=\lceil b(A_0+\eta)+8\rceil .
$$
Use exactly the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md) on $[-B,B)$ for the signed lower rule and $[0,B)$ for the upper. At a local cost of absolute value below $2b$ the input adjustment is at most $6D+1<9b$ by comparing to the input itself. The resulting increments have magnitude at most $11b$ by the same comparison and the digit sum bounds. These envelopes preserve the phase and give the inequalities in LayeredProfile.

## 5. Entering and leaving the top period

In this section write time in units $M$ and height in units $B$. Thus the displacement in time in LayeredProfile is now $\rho/R$ and the adverse error in height is $g/R$. As there the actual moving cost differs from the reduced integer cost divided by $b$ by at most $4/D$ at each input.

**Upper bound.** As in ShortProfiles remove the clock prefix in each aligned block and reduce the cost by a multiple of $D$ into $[d_+,d_++D)$. Use the upper periodic reference
$$
                  1/b+Y_4(u+\rho/R),\qquad A=A_0+1/b
$$
with $Y_4$ extended periodically. The moving cost is at least $A+\eta$. Any fresh entry of height at most $1/(4b)$ at any time is below this reference. The cumulative comparison in LayeredProfile keeps the height below $1/b+w_4+g/R<1$ through all subsequent periods while present.

**Reversal.** For the decreasing clock with coefficient at most $d_-+1$ use [PeriodicBarrier, Section 4](PeriodicBarrier.md). Remove the prefix, increase the coefficient by a multiple of $D$ into $(d_-+1-D,d_-+1]$ and denote the result by $c''$. Complement a reverse height $w$ at $B$ itself, giving $B-1-w$ with cost $b+c''$ and the prescribed phase. Use the periodic lower reference
$$
           1-w_4-1/b+Y_4(u-\rho/R),\qquad A=A_0+1-w_4-1/b .
$$
The moving cost is at most $A-\eta$. A fresh reverse entry of size at most $B/(4b)$ begins with complement above this reference. It follows that $w<B$ and
$$
                      w+1\le(w_4+1/b+g/R)B .                       \tag{7}
$$
No restart at a period end is used in either comparison.

**Ordinary and signed passage.** On an ordinary first period at $d_-$ from a nonnegative count through clock $I=\lceil\log_2(2b)\rceil+4\le40$, Section 4 of LayeredProfile gives positivity after its initial protection and end height at least $2/b-g/R$ unless the target intervenes. More generally we have to allow a signed start after a higher carry. Take $K_*=bw_4+4$, an integer with $K_*/b<0.01$. The two initial alternatives are height at least $-w_4-1/b-g/R$ at zero, or a nonnegative height after omission of at most $K_*/b$ of the period.

Use the periodic spatial sum for this signed period and the reference at time $s=u-\rho/R$ given by
$$
 Y(s)=
 \begin{cases}
       s-K_*/b&0\le s\le K_*/b,\\
       Z_4(s-K_*/b)&K_*/b\le s\le1 ,
 \end{cases}
               \qquad A=A_0-r-K_*/b .
$$
On the line the argument is $A_0-r-1$ by exact cancellation of the three finer digits. Its allowed upper velocity is at least one by (2) of LayeredProfile and the line comparison there. On the second part the clock translation is by a multiple of $1/b$, so the argument is exactly the one of the launch. At zero the one-sided upper value permits the same comparison. The moving cost is at most $A-\eta$.

Start at the later of the allowed entry and $u=\rho/R$. In the first alternative the initial reserve exceeds $2/b$, enough for displacement $11\rho/R$ on the short omission. In the other alternative an entry after $\rho/R$ is above the negative line, and an earlier entry can lose at most $11\rho/R$ before that line starts. Thus the signed chart stays valid, and the endpoint again has height at least $2/b-g/R$ by (5) of LayeredProfile.

For the following periods of indices $i=1,\ldots,b-1$ use the unwrapped reference $i/b+Z_4(u-\rho/R)$ in local time from $\rho/R$. Cost $A_0-r+i/b$ absorbs exactly the clock prefix $i$ in the integer cost. At the start of each such period the height is at least $(i+1)/b-g/R$ by induction, enough for the omitted time. Each period ends at least at $(i+2)/b-g/R$ or reaches the target. On the last one it reaches the target strictly before the end by the two-hit bound from local reference time $1/10$. This gives the required strict passage through $B$.

**All higher orders.** Apply the two inductions of ShortProfiles, Section 4, with $k=6$ and fresh entry bound $B/(4b)$. For clarity, the reverse induction of [TransportComparison, Section 6](TransportComparison.md) gives $w<2b^{v+1}$ from floor $b^v$, $v\ge k$, by applying the small-entry ceiling to an excess above that pivot. When the reverse floor at a carry of order $l\ge k$ is $H_0=Dl+d_-\le B/(4b)$ use (7). Otherwise $l>b^{k-2}/5$ and the larger bound with $v=\max(k,\lceil\log_b H_0\rceil)$ gives $w+1\le8b^3H_0$. In particular $w+1<b^7 l<b^l$. As there the deficit decreases by at least $H_0/2$ on each recovery step, by the digit bounds $D(8+\log_2 l)$ and $5D$ through $16b^3+1$ steps. Since $16b^3+1<4M/b$, this gives the second alternative for the signed passage. The extra digit term $D(l-k)$ at a borrow is nonnegative. The signed envelope can omit it. Thus the strict lead in blocks of size $B$ is restored at every order. At a negative count at clock zero or one use the same one-digit alternative through $I-1$ as in [SingleCost, Section 3](SingleCost.md). This proves common early exit.

For the linear peak bound use EffectiveTail, Section 4. In the small-order branch every fresh excess has entry at most $(100k+5)b<B/(4b)$. It is bounded by $B$ throughout the uninterrupted portion, since the remaining clock prefixes are nonzero and the periodic comparison is cumulative. The larger-order branch uses only the induction on smaller floors and the terminal decrease, with the elementary logarithmic bounds there valid from $v=600$ onwards. This proves the second required integer assertion.

## 6. The final inequalities

For (6) use (5) of LayeredProfile and $\lambda\ge1/2-\delta$. With $B_0=2^{30}$, $P_0$ the lower endpoint of the row and $w=0.00040$ through $\delta=0.061$, $w=0.00060$ otherwise, take
$$
 \begin{split}
 (g_*-C)/b&>0.5163-2\delta-\min(0.042,9/P_0+1280/B_0)
                 -\eta-4r-(4\cdot2621+30)/B_0,\\
 (\Delta+N+3)/b&\le w+r+2\eta+(30+3t^2)/B_0 .
 \end{split}
$$
These and (5) verify (2) on all rows. The largest upper bound on $u(\Delta+N+3)/b$ rounded up to a millionth is $0.684933$. Thus OrbitWidth gives meeting on every nonzero label at every drift. The zero label follows from [AlignedZero](../../../zero_cycle/notes/AlignedZero.md), and (1) is necessary since $T_e(x)+e\equiv2(x+e)\bmod m$ with two invertible modulo $m$. $\square$
