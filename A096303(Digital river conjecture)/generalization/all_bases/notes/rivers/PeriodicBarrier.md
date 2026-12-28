# The meeting criterion using a periodic barrier

**Status.** Hand proof candidate with finite checks on the common scalar inequalities. The proof extends [SevenOrEight](SevenOrEight.md) by one range of integer bases. The argument below replaces the final long-time velocity estimate by a periodic comparison at the preceding scale. It has not been verified in Lean.

**Theorem.** For every integer $b\ge2^{80}$ put $D=b-1=2^\alpha m$, with $m$ odd, and $T_e(x)=x+s_b(x)+e$ for fixed $e\ge0$ on the nonnegative integers satisfying $x+e>0$. Then
$$
          \boxed{\qquad
       \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
            \quad\Longleftrightarrow\quad
       \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
              \qquad}                                             \tag{1}
$$
For $b\ge2^{96}$ use SevenOrEight. We work with $2^{80}\le b<2^{96}$ below. Fix any nonzero label and use its negative stable lift. No list of phase cycles will be needed.

## 1. Cost choices

Write $R=\lceil\log_2 D\rceil$ and $\ell$ for the period of the lift. Let $\mu$ be the measure of the phase fractions if $\ell\le b/2^{17}$ and uniform measure on the circle otherwise. Use the functions $f_i$, thresholds $p_i,q_i$, limiting cost $\Lambda$ and widths $d_i=1+p_i-q_i$ of [RotationIteration](../comparison/RotationIteration.md) at this $\mu$. The quantity $\lambda=1-\sup_z\operatorname{avg}\{z+x_i\}$ always uses the **actual** phase fractions $x_i$. Set $\omega=\lambda+\Lambda$.

Use the parameters in the following table. The index $k$ is the last digit scale, with time and space units $b^{k-1}$ and $b^k$.
$$
 \begin{array}{c|ccc}
       &k&\varepsilon&\tau\\\hline
     \ell\le b/2^{23},\quad d_1\le1/16&6&2^{-16}&2^{-22}\\
     \ell\le b/2^{23},\quad d_1>1/16 &7&2^{-14}&2^{-20}\\
     \ell>b/2^{23}&7&2^{-10}&2^{-20}
 \end{array}                                                       \tag{2}
$$
Put $p=p_{k-1}$, $q=q_{k-1}$, $d=1+p-q$. The chosen integer costs and coefficient are
$$
   \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\qquad
   \delta_+=\lceil b(p+\varepsilon)\rceil,\qquad C=1-\delta_- .
$$
For $s=s_b$, $F(x)=x+s(x)$ consider the ordinary comparison at cost $\delta$,
$$
          x_{i+1}=F(x_i)+1-\delta-s(i),\qquad
                   x_i-i-\delta\bmod D\text{ on the lift}.
$$
We will prove a common early exit at $C$ in the sense of [WeightedBridge, Section 1](WeightedBridge.md) and a linear peak bound at $1-\delta_+$, using the actual phase condition even in the case where $\mu$ is uniform.

These two conclusions suffice. Indeed for the exact finite-peak thresholds $c_i$, fast coefficients $g_i$, $c=\min c_i$ and $g_*=\min g_i$, they give
$$
  2-\delta_+\le c_i\le C,\quad
  C-c\le b(d+2\varepsilon)+1,\qquad
  g_*-c>b(\omega-\eta-d-\varepsilon)-2 .                            \tag{3}
$$
Here $\eta=2^{-19}$ on the first two rows of (2) and $0.002$ on the last, by [TriangularClock, Section 3](../comparison/TriangularClock.md). The ordinary upper bound $g_i\le\lceil b/2\rceil+8$ gives $\max g_i-c<0.68b$ since $d\le 2^{-13}$ below and $\Lambda\le1/6$. As in EightScales, $C\le\lceil b/3\rceil$ and $c+D-1\ge\lceil b/2\rceil+8$.

For clarity, these are the width estimates used in (3):
$$
 \begin{array}{c|cc}
 \text{condition} &\omega\text{ at least}&d\text{ at most}\\\hline
 \ell\le b/2^{23},\ d_1\le1/32&1/192&\omega/900\\
 \ell\le b/2^{23},\ 1/32<d_1\le1/16&1/96&\omega/320\\
 \ell\le b/2^{23},\ 1/16<d_1\le1/8&1/48&\omega/1800\\
 \ell\le b/2^{23},\ 1/8<d_1&1/24&3\omega/2048\\
 \ell>b/2^{23}&0.365&2^{-13}
 \end{array}                                                       \tag{4}
$$
For the first four rows use $\omega\ge\max(1/(2R),d_1/3)$ from [RelativeWidth, Section 1](../comparison/RelativeWidth.md) and its proportional width argument. Starting [EightRotations](../comparison/EightRotations.md) at $1/32,1/16,1/8$ gives ratios of final width to initial width at most $1/2700,1/960,1/5400$, at steps five, five and six respectively. For the fourth row use the ratio at the original width. In the last row use $\lambda>0.49$ and $\Lambda\ge-1/8$. The absolute sixth width bound applies to both possible measures. In the first two rows the resulting absolute fifth widths are also less than $2^{-13}$.

Use $r=b^{-1/(g_*-c)}$, $U=C-c+N+1$, $W=C-c+2$ with $N\le3\cdot96^2$ as in [WiderGap](WiderGap.md). By (3)–(4) and $\log b<67$, the [rational checks](verify_periodic_barrier.py) give
$$
                  U\log(1/r)<0.47 .
$$
Since $W\le U$, $\exp(0.47)+0.001<1+\exp(-0.47)$ suffices for the weight inequality. The other conditions $U+W+2\le b$ and $L_r r^{g_*-c}<1$ follow immediately. This proves the required implication.

## 2. Finite comparisons through scale $k$

Use the signed rules and domain (5) of [EightScales](EightScales.md) with the following parameters. Put
$$
         G=2^{-35},\qquad v_*=32G/\varepsilon,\qquad
            N_2=N_3=N_4=2^{51},\qquad N_{k-1}=N_k=2^{37}.
$$
If $k=7$ put $N_5=2^{55}$. By [PeriodBarrier, Section 1](../comparison/PeriodBarrier.md) and [VelocityBounds](../comparison/VelocityBounds.md), for $1\le j\le k-2$ the magnitudes at $p_j-\varepsilon/8$ and $q_j+\varepsilon/8$ are at least $v_*$. In the first row this uses the fourth rate at $2^{-19}$, in the second and third the fifth rate at $2^{-17}$ or a larger radius. These bounds also hold at $\Lambda-\varepsilon/8$ and $\Lambda+1+\varepsilon/8$.

The period assertion, for reference, at level $j<k$ and integer $1\le n\le N_j$ is
$$
          X(n)-X(0)\ge n f_{j-1}(a+\eta_j)-1-\varepsilon/4
$$
on the lower rule, and at most $n f_{j-1,-}(a-\eta_j)+1+\varepsilon/4$ on the upper rule. Here $X$ is scaled height, $a$ normalized cost. In applying this assertion at smaller scales we keep the initial rotation of the actual comparison arbitrary.

**First scale.** Use (3) of [TriangularClock](../comparison/TriangularClock.md). Its hypotheses hold in all three rows of (2), including $b/2^{23}<\ell\le b/2^{17}$ with $\varepsilon=2^{-10}$. Thus on every subinterval the single-strip integral comparison has error $E_2=\varepsilon/128$ and argument allowance $e_2=\varepsilon/8$ for the actual cycle or $\varepsilon/4$ for uniform measure. The same estimate with the integer parts retained gives the period assertion with $\eta_2=e_2+\varepsilon/16$.

**Scales three through five.** Set $e_j=\eta_{j-1}+\tau/2$, $\eta_j=e_j+7\tau/2$ for $3\le j\le5$. Apply the shortened cell calculation of [SevenOrEight, Section 4](SevenOrEight.md). In (5) of EightScales the normalized cost changes by less than two, the increments by zero and the new scaled height starts in $[0,1)$. For the rounding bound in the translated cost one can use
$$
        \frac{1+|m-\lfloor t\rfloor|}{b}
                          \le\frac{14N_j}{b}<\tau/2                \tag{5}
$$
at the cell starting time $t$, since $|X|\le12(N_j+1)$ and $m$ is an extremum of the integer parts from this cell. In the case $N_5=2^{55}$ the last estimate uses $\tau=2^{-20}$. The error in (5) is between the translated cost and the initial value of $\{t\}+a-X(t)$ plus the chosen integer. Taking the relevant supremum or infimum over the cell only helps. The cell oscillations of $\{t\}+a-X(t)$ and the reference height are at most $12N_{j-1}/b$ and $20N_{j-1}/b$ respectively, with $N_{j-1}/b\le\tau/128$. Thus the floor comparisons and the remaining gap of $\tau$ in the argument apply unchanged on vertical gaps from $\tau$ to $2\tau$.

On any subinterval of one period the group errors and the omitted end pieces cost at most
$$
       (1+\varepsilon/4)(1/N_{j-1}+1/b)+100/b
                         < E_j=\frac{11}{10 N_{j-1}} .              \tag{6}
$$
This includes the sizes $N_5,N_6$ used below. At $j\le5$ the drop at radius $\tau/2$ for input function $f_{j-2}$ is at least $2^{-18}$ by VelocityBounds. In [FourPeriods, (3)](../comparison/FourPeriods.md) take $c=2\cdot2^{-18}/\tau$ and $V=20$. Thus $4E_j<2^{-18}\tau/(8V)$ and $5E_j<\tau$. The reference estimate holds throughout, proving the period assertion since $2\tau<\varepsilon/4$.

**One more comparison if $k=7$.** Take $e_6=\eta_5+\tau$, $\eta_6=e_6+8\tau$. The rounding error (5) and the local bound (6) hold. The cell length is now at most $\tau/32$. On a gap from $\tau$ to $7\tau$ the floor ordering alone is sufficient: $20\tau/32+9/b<\tau$ keeps all input integer parts on the favorable side of the reference. The remaining allowance $8\tau-7\tau$ exceeds the oscillation $12\tau/32$ of the real argument. The integral can only improve the comparison. The total error $N_6 E_6<6\tau$ precludes crossing this strip. This proves the period assertion with $7\tau<\varepsilon/4$.

**Last scale.** At $j=k$ only the local inequalities are needed. Take $e_k=\eta_{k-1}+\tau$. The cost error and cell size satisfy (5)–(6), using $N_{k-1}=2^{37}$. We obtain $E_k\le G/2$ and $e_k+\tau\le9\varepsilon/16$, since in the second row of (2) the latter is $3\varepsilon/16+23\tau$. On each subinterval use the single-strip integral form (3) of [EffectiveTail](EffectiveTail.md), with error $E_j$ and argument allowance $e_j+\tau$ at $3\le j\le k$. All these allowances are at most $9\varepsilon/16$. At scale $k$ on signed inputs the same lower estimate holds until the top with the nonpositive integer part dropped. On an interval with $X\le-12b/b^k$ all chosen arguments are negative, so the lower estimate holds there with an additional $-1$ in its velocity argument. The subintervals can be selected separately, since the shortened cell proof is valid on every such interval. This proves exactly the integral estimates needed for PeriodBarrier.


## 3. The initial climb

Put $B=b^k$, $M=B/b$, $\rho=\varepsilon/32$, $I=\lceil\log_2(2b)\rceil+4$. At $\delta_-$ we start at any clock through $I$ with nonnegative count as in [EffectiveTail, Section 2](EffectiveTail.md). We verify passage of $B$ before clock $B$ by its ordered lower envelope. Use intermediate targets $(1-\xi_j)b^j$ with $\xi_2=\varepsilon/64$, $\xi_j=\varepsilon(1/16+(j-3)/128)$ for $3\le j\le k$. The last target is $B$ itself. The first $4/G$ periods at each scale have normalized cost at most $q-1-7\varepsilon/8$, since $4/G<b\varepsilon/32$.

At $3\le j\le k$ use the positive inverse-time reference of [LinearMargins](../comparison/LinearMargins.md) at $\Lambda-\varepsilon/4$ with input $f_{j-2}$. Its derivative is at least $v_*$ through local time $\varepsilon/16$. Its final height is at least $v_*\varepsilon/16=2G$ by integrating over distances from $\Lambda$ between $\varepsilon/8$ and $\varepsilon/4$, as in PeriodBarrier. Thus the reference height is at least $2G$ from $\varepsilon/16$ on by concavity. The actual lower integral with allowance $9\varepsilon/16$ dominates this trajectory translated up by the starting height until the first gap of $\varepsilon/64$, by the strict argument comparison in (4) of EffectiveTail. Such a gap cannot occur since the error and initial omission are at most $G/2+b^{-1/2}<G$.

At scale two use its exact initial quarter count, then the estimate $Y(t)\ge\varepsilon t/16$ for the reference in [ThirdMargin, Section 4](../comparison/ThirdMargin.md). The allowance $e_2\le\varepsilon/4$ and error $\varepsilon/128$ are sufficient since the reference at one has height at least $\varepsilon/16$. Thus there is no negative output from the first quarter on. At each higher step the preceding target is attained before $\varepsilon b^{j-1}/16$. In a potential early fall across the preceding protective strip the normalized argument is at most
$$
          \Lambda-\varepsilon+\varepsilon/16+\xi_j+
                              9\varepsilon/16+1/b<\Lambda-\varepsilon/8 .
$$
A complete period gains positively, using $v_*$ above level two and $\varepsilon/16$ at two. The two partial end errors and the two edge steps cost at most $2E_{j-1}+22/b<\xi_j-\xi_{j-1}$. This proves the initial protection at every scale. The allowable height adjustment $9/b$ fits at the intermediate targets. Each completed period gains at least $G$ unless the target has already been reached. Thus $4/G$ periods suffice.

## 4. How the last period replaces a larger scale

Apply [PeriodBarrier](../comparison/PeriodBarrier.md) at the scale $k$ with $v=v_*$ and the constants above. The strict initial inequality $f_-(p)<1$ follows from $1-U+\Lambda>0$ for the chosen measure. Here $U$ refers to that measure, so for uniform measure $U=1/2$. For the other choice use (2) of SevenOrEight or BinaryWidth. Write $Y(t)$ for the periodic reference of that note with endpoints zero and maximum $d$.

At cost $\delta_+$ an upper comparison in an aligned period of $M$ clocks has normalized cost at least $p+\varepsilon$ after the usual reduction by multiples of $D$. The upper barrier $\rho+Y(t)$ gives a peak below $B$ from a floor $\rho B$ at period starts, with return to that floor at the end. Fresh inputs up to $\rho B/4$ at any clock are allowed. The proof uses the upper envelope on the nonnegative strip, stopping at a putative exit. These are all the small-entry hypotheses of the larger-floor induction in EffectiveTail, Section 4.

On the reverse side, for $w'\le F(w)+c'-s(u)$ on a decreasing clock, use $c'\le\delta_-+1$ with the reverse phase of EffectiveTail. In each aligned block of $M$ clocks subtract the prefix cost and increase the resulting coefficient by a multiple of $D$ to $c''\in(\delta_-+1-D,\delta_-+1]$. Complement at **$B$ itself**. With $j=M-1-(u\bmod M)$ and $Z=B-1-w$ we have
$$
               Z'\ge F(Z)+1-(b+c'')-s(j).
$$
Indeed the two complements have digit totals $Dk$ and $D(k-1)$, differing by $D=b-1$. The normalized cost is at most $q-7\varepsilon/8$, and the phase is preserved by the two complements. The lower barrier $1-d-\rho+Y(t)$ now keeps $w<B$ from any fresh height at most $\rho B/4$. At the end of **every** block
$$
                            w+1\le(d+\rho)B .                       \tag{8}
$$
This is also the permissible input bound at the next block start. Such an endpoint can be larger than the small entry bound. We only require the ceiling $B$ during the reverse trajectory.

Use the higher-carry argument of EffectiveTail, Section 3, with these bounds. For ordinary powers of order $l\ge k$, a new deficit of size at most $H=Dl+\delta_-$ is covered when $H\le\rho B/4$. In the larger case, the same induction at powers $b^v$, $v\ge k$, uses the ceiling $B$ on every small excess. It gives $w<b^{v+2}$ from floor $b^v$ at coefficient at most $\delta_-$. Indeed $(100k+5)b<\rho B/4$ and the two elementary growth inequalities there hold from $v=600$ onwards. In particular $\log_{10}(2(v+5))\le v/100$ on this range. When $H>\rho B/4$ we still have $l>b^{k-2}$ and recovery to a nonnegative excess within $8\rho^{-1}b^3+1<(G/16)M$ clocks.

At a watched multiple of $b^l$, take the local height in units of $B$. In the small case (8) gives starting height at least $-d-\rho$ at the matched clock. This is the endpoint after the decreasing clock has used its last input zero. In the large case use the nonnegative height after the stated short recovery. The signed digit after a borrow has the same additional $D(l-k)\ge0$ as in EffectiveTail. Section 3 of PeriodBarrier applies with $\zeta=12b/B<G/16$ by Section 2 here. It gives a first period gain to height above $G$ and passage through height one within $4/G$ periods. All the local costs stay at most $q-1-7\varepsilon/8$. This restores the strict lead in blocks of size $B$ and proves passage of every sufficiently large power by its clock. At negative initial count the one-digit alternative applies at clock zero or one as before.

Finally use the upper-floor induction and the last pivot of EffectiveTail, Section 4, with the period-start floor $\rho B$ just proved, the same fresh allowance and ceiling $B$. Its elementary inequalities are valid with $k\ge6$ in place of eight. This proves the linear peak bound. Thus both conditions in Section 1 hold. Apply WiderGap for the nonzero label, [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for zero, and reduction modulo $m$ for necessity. This proves (1). $\square$

The [checks](verify_periodic_barrier.py) include the common weight inequalities, endpoint rates, allocations, two complement orders and signs at the signed start. The numerical bound in the theorem is sufficient and does not indicate a least possible radix.
