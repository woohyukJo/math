# Meeting on all short cycles from base $2^{28}$

**Status.** Uniform hand proof candidate with scalar certificates, without a list of labels. The hypothesis on period in this result is essential to the estimates given here. The unrestricted large-base result is [TransportComparison](TransportComparison.md). Neither proof is formalized in Lean.

**Theorem.** Let $b\ge2^{28}$ be an integer, $D=b-1=2^\alpha m$ with $m$ odd, and $T_e(x)=x+s_b(x)+e$ for any fixed integer $e\ge0$ and $x\ge0$ with $x+e>0$. Suppose the residues of $x+e,y+e$ modulo $m$ are in the same doubling cycle, of period $\ell$. Then
$$
           \boxed{\quad \ell\le b/2^{20}\quad\Longrightarrow\quad
                T_e^i(x)=T_e^j(y)\ \text{for some }i,j\ge0 .\quad} \tag{1}
$$
The converse condition of equal labels is always necessary. In particular the full criterion follows at every $b\ge2^{28}$ for which the multiplicative order of two modulo $m$ is at most $b/2^{20}$ when $m>1$. The zero label is covered at every base by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md).

We keep the higher digits of the comparison clock in one continuous profile. Translating a path in time by a whole lower period and in space by a whole lower strip preserves all but one fractional part. This is used to retain a gain through the remainder of a period. The integer comparison pays only for averaging the lowest digit.

## 1. Parameters and the two comparisons

It suffices to take $2^{28}\le b<2^{48}$ and a nonzero label. Take the stable lift of its negative modulo $D$ and use the phase distribution on its fractions. Let $\lambda,p_1,q_1,d_1$ be as in [DigitProfile](../comparison/DigitProfile.md). Write $P=b/\ell\ge2^{20}$. We use its unwrapped cost $a_J$, returning path $Y_J$, upward rounded maximum $w_J$ and positive launch $Z$ at $a_J-r$. The table lists the two ranges $2^l\le b<2^t$.
$$
 \begin{array}{cc|c|c|r|r|r}
 l&t&\text{first width}&J&10^6 r&10^6 w_J\text{ at most}&u\\\hline
 28&30&d_1\le0.04&5&170&38&1000\\
 28&30&d_1>0.04 &6&700&318&425\\
 30&48&d_1\le0.04&5&90&31&2700\\
 30&48&d_1>0.04 &6&260&310&725
 \end{array}                                                       \tag{2}
$$
Use $B_0=2^l$ for the scalar estimates of DigitProfile. At order six use the universal seed $d_1\le13/72$. We justify all conditions for the profiles here. In the proof of (2) of TransportComparison the lower bounds $\min(d_1,1/24)$ and $1/(2t)$ hold already for $\lambda+q_1-1$. In fact that proof uses only $\Lambda\ge q_1-1$ and estimates $\lambda-(1-q_1)$ directly. Take $\omega_0=1/(2t)$ at $J=5$, and $\omega_0=0.04$ at $J=6$. From (10) of DigitProfile we have, with $E=2620/B_0$,
$$
   \lambda+a_J-w_J\ge
         \omega_0-(J-1)(r+E+1/B_0),\qquad
              -0.13<a_J-w_J\le a_J\le1/6.                          \tag{3}
$$
Indeed $Q_1=q_1\ge7/8$ and $J(r+E+1/B_0)<\omega_0$ in every row. This also justifies the construction inductively. The two-hit tests in (6) of DigitProfile with radius $r-2/D$ suffice at all preceding steps. The [checks](verify_short_profiles.py) verify (2)–(3) and these tests. In particular $Z(t)\le t$ and its gains satisfy (13) of that note.

Write
$$
  \begin{gathered}
        k=J+1,\quad B=b^k,\quad M=B/b,\qquad
        \eta=19/P+3200/b,\qquad \rho=1/b,\\
   \delta_-=\lfloor b(a_J-w_J-r-\eta)-16\rfloor,\qquad
   \delta_+=\lceil b(a_J+\eta)+8\rceil,\qquad C=1-\delta_- .
  \end{gathered}                                                    \tag{4}
$$
The two desired assertions for $x'=x+s_b(x)+1-\delta-s_b(i)$, with $x-i-\delta$ in the prescribed phase rotation, are the common early exit of [WeightedBridge](WeightedBridge.md) at coefficient $C$, and the linear peak bound at coefficient $1-\delta_+$.

Throughout use the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md), truncated at $B$ on the lower side. For $-B\le x<B$ the signed digit sum lies in $[-1,kD]$, so the optimized argument differs from the input by at most $kD+1$. All costs on a period of $M$ inputs have magnitude below $2b$, and the local clock has at most $J$ digits. The optimized displacement therefore has magnitude at most $11b$, since choosing the current input itself bounds the optimized value relative to the input also on the other side. The envelopes preserve the phase and order on progressions in the direction required.

## 2. Comparing a whole profile

Use [ProfileTransfer](../comparison/ProfileTransfer.md). For this proof write all trajectories in **units $M$ of time and $B$ of height**. Thus to apply that note multiply both coordinates by $R=b^{J-1}$. Write $X$ for the actual scaled height and $H$ for the cost of that note. On each aligned local period
$$
                        |H-\delta/b|\le4/D .                        \tag{5}
$$
Here $\delta$ includes any changes from the higher digits or a reduction by a multiple of $D$. By (3)–(4) of ProfileTransfer, whenever the cost is separated in the indicated direction by at least $\eta$, the adverse error in these units stays below $g/R$, where
$$
           E_0=1/(4P)+80/b,\quad
        g=26.01 E_0+20/b<r/10 .
$$
Initial adverse error at most $(9E_0+20/b)/R$ is allowed. For a periodic return reference the bound includes arbitrarily many successive periods, even if the reduced costs and the initial phases of their blocks differ. On ordinary positive launches we use the unwrapped spatial sum for the reference and the lower envelope. All references below have $|A|\le1.2$, $|Y'|,|1-Y'|\le9$ by $J\le6$ and the elementary bounds on $f$ in DigitProfile. Translation adds no velocity. In particular the unwrapped reference may continue just beyond one in testing the last step.

**Upper return.** For cost at least $\delta_+$ remove the time prefix on each aligned block and decrease the new cost by a multiple of $D$ into $[\delta_+,\delta_++D)$. Use the periodic upper reference $Y_J+1/b$, at cost $a_J+1/b$. It satisfies the equation by spatial translation and $H\ge a_J+1/b+\eta$. Any fresh entry of height at most $\rho B/4$ at any time is below this reference. The bound holds until stopping and keeps the state below $B$, since the reference has maximum at most $w_J+1/b$. This remains true across every subsequent time boundary on the uninterrupted portion. We use this uniform assertion also on excesses in the larger-floor argument.

**Reversed return.** Use the decreasing clock of [PeriodicBarrier, Section 4](PeriodicBarrier.md) at coefficient at most $\delta_-+1$. After removing its prefix and increasing the coefficient by a multiple of $D$ obtain $c''\in(\delta_-+1-D,\delta_-+1]$. Complement at $B$ itself as there, with $x=B-1-w$ for reverse height $w$. The resulting lower rule has cost $b+c''$ and the prescribed phase. Take
$$
           Y_J+1-w_J-1/b,\qquad A=a_J+1-w_J-1/b .
$$
The translation is a multiple of $1/b$ and the maximum is at most $1-1/b$. Now $H\le A-\eta$. On every nonnegative reverse portion entering at most at $\rho B/4$, the complementary height starts above this reference. It stays positive, and at every aligned end
$$
                       w+1\le(w_J+1/b+g/R) B .                     \tag{6}
$$
This comparison uses the cumulative bound of ProfileTransfer. It does not start anew with zero error at these endpoints.

## 3. Launch through $B$

At $\delta_-$ use first the ordinary reference $Z$ on $[0,1]$. We start with any nonnegative input below $B$ at a clock through $I=\lceil\log_2(2b)\rceil+4$ of nonnegative count. The omitted initial scaled time is at most $I/M$ and $Z(t)\le t$, so the initial error is within the allowance of Section 2. The first $b/4$ clocks are protected by the exact calculation of [EffectiveTail, Section 2](EffectiveTail.md). Indeed below $b^2$ and away from the upper boundary of those two digits the map $x+s_b(x)$ is nondecreasing on a progression of step $D$. If a negative output is possible the input is $O(b)$, and the following count protection is sufficient. In the first quarter $i+\delta_-<b/2$. Up to a first input at least $b^2/2$, the count in $x_i=i+\delta_-+d_i+D n_i$ cannot decrease when nonnegative, by the formula there. If $i+\delta_-<0$, an input with $n_i=0$ yields nonnegative output directly since $d_i\ge-i-\delta_-$. Once $b^2/2$ is attained, a negative output in this first quarter is impossible by the one-step lower bound $1-\delta_- -i\ge-b/2$ for nonnegative inputs. This bound also applies to the envelope.

From local time $1/(4R)$ onward, (13) of DigitProfile gives $Z(t)\ge r/(10R)>g/R$, excluding all later negative outputs in the first period. For a possible step across the time $1/(4R)$ the count argument applies at the input and the comparison also holds at the output. By time one the height is at least $2/b-g/R>1/b$ unless the target has already been reached.

For a signed start after a carry set $K=bw_J+4$, an integer with $K/b<0.01$. The allowed start is at least $-K/b$ or is nonnegative after omitting at most $K/b$ of the first time period. Use the single reference
$$
    Y(t)=\begin{cases}
        t-K/b&0\le t\le K/b,\\
        Z(t-K/b)&K/b\le t\le1,
          \end{cases}\qquad A=a_J-r-K/b .                          \tag{7}
$$
Use the periodic spatial sum in this signed period. On the negative part all the finer fractional parts cancel and $S_J(t)-S_J(Y(t))=K/b-1$. Hence the argument is $a_J-r-1$ and the upper velocity bound for the reference is at least one, since $a_J\le p_1\le p_0$. On its positive part the argument is exactly the one for $Z$ in its own time. At a zero height the left spatial limit permits at least the same upper velocity. Thus the lower comparison applies over the entire period with $H\le A-\eta$ by (4)–(5). Its signed chart remains valid and it gives endpoint at least $2/b-g/R>1/b$ by (13) of DigitProfile.

From either start, on the successive periods of indices $i=1,\ldots,b-1$ take $i/b+Z(t)$ with local time $t$. The prefix adds exactly $i$ to $\delta_-$, and the spatial translation adds $i/b$ to the reference cost, so the same slack applies. Each period entered at least at $i/b$ ends at least at $(i+1)/b$ or reaches the top. In fact on the last period the reference exceeds one by at least $1/b$ already at all times from $1/10$ onwards. Thus passage is strictly before $B$ clocks. This use of two lower strips of progress avoids a long sequence of small constant gains.

## 4. Unbounded orders

The reverse induction of [TransportComparison, Section 6](TransportComparison.md) applies with $k=J+1$ and $\rho=1/b$. Indeed $(100k+5)b<\rho B/4$ and the uniform reverse bound $w<B$ holds as long as the portion is present. At a higher carry of order $v\ge k$, if the fresh reverse entry bound $Dv+\delta_-$ fits $\rho B/4$, (6) gives the signed entry of (7). Otherwise the induction there gives recovery to nonnegative height within
$$
                   16\rho^{-1}b^2+1=16b^3+1<(K/b)M
$$
steps, also allowed in (7). The signed comparison after a borrow retains the nonnegative extra term $D(v-k)$. The launch just proved restores the strict lead in the blocks of size $B$, and repetition gives passage of every sufficiently high power by its clock. At clock zero or one the remaining negative-count alternative is the same one-digit test through $I-1$ as in [SingleCost, Section 3](SingleCost.md). This proves the common early exit.

For the upper side use the induction on larger floors and the last pivot of Section 4 of EffectiveTail. In its small-order branch, apply the upper return of Section 2 to the entire uninterrupted excess above the pivot, beginning at any fresh crossing. All later blocks there have a nonzero time prefix, so removing the prefix still permits the reduced upper rule. The bound on every such excess is $B$ without requiring any restart at a period end. The large-order branch uses only the inductive peak bound and the terminal decrease from the last clock digits, exactly as in EffectiveTail. This proves the linear upper estimate.

## 5. Meeting

Let $g_i$ be the first fast coefficients and $c_i$ the first exact finite-peak thresholds on the rotation orbits, $g_*=\min_i g_i$, $c=\min_i c_i$. The full-period graph argument of [SlopeAverage, Section 3](../comparison/SlopeAverage.md) yields
$$
                 g_*/b>\lambda-9/P-1280/b .
$$
For clarity the argument here only uses full periods. If $\ell\ge80$ take length $T=\ell$, and otherwise the least multiple of $\ell$ at least 80. Then $80\le T\le\max(\ell,160)$, $(5T+4)/D<6T/b$ and the spatial loss costs less than $2T/b$. The trial parameter $\lambda-6T/b$ is positive by [BinaryWidth](../comparison/BinaryWidth.md). These estimates hold at the present lower base without the spectral part of SlopeAverage.

By (4) and the two conclusions proved above,
$$
 \begin{split}
 2-\delta_+\le c_i\le C,\qquad
   (C-c)/b &\le w_J+r+2\eta+25/b ,\\
          (g_*-c)/b &>\lambda+a_J-w_J-r-\eta-9/P-1298/b .
 \end{split}
$$
Take the number $N$ of [CircularReturns](CircularReturns.md), using $N\le G\le\ell$, where $G$ is the number of rotation orbits. At $z=\exp(-u/b)$ with $u$ from (2), the rational certificate verifies
$$
  1+b/u<z^{-(g_*-c)},\qquad
        u(w_J+r+2\eta+29/b+1/P)<0.475 .
$$
For the first inequality use $2^t$ in place of $b$ on the left. Thus the geometric weight sum is at most $z^{-(g_*-c)}$ and the second weight condition follows as in [TransportComparison, (5)](TransportComparison.md). Also $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i g_i-c<0.68b$ by (3)–(4) and the usual fast upper bound. The two integer widths $C-c+N+1$ and $C-c+2$ sum to less than $b-2$. All the hypotheses of [WiderGap](WiderGap.md) hold. This proves (1). $\square$
