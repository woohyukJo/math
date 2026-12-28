# A smaller power inside a row at a subcritical coefficient

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. Fix a nonzero doubling label $\mathcal R$ modulo $m$. Use its negative stable lift $\mathcal P$ and one rotation orbit $\mathcal P_0$ as in [AdvancingWraps](AdvancingWraps.md). Let $a_0$ be the ordered upper threshold on $\mathcal P$ in [GrowthEquivalence](../comparison/GrowthEquivalence.md).

For **any fixed integer $A<a_0$**, put
$$
             P=b^r,\qquad d=P-Dr-A.
$$
Here the large drift is used without a change of external prefix. Fix $0<\eta<1$. There exist constants $\delta>0$ and $C_0>0$ at these fixed data. Put $E(r)=\sqrt{r\log\log(10+r)}$.

**Theorem (hand proof candidate).** Take a sufficiently large regular height $h$ of AdvancingWraps for $\mathcal P_0$. At **every** exponent
$$
              r=\frac{b^h-1}{D}+h+l,\qquad
                       0\le l\le\lfloor h/10\rfloor                \tag{1}
$$
there is an integer $N=P-O_b(r)<P$ with the following property. Use all starts $x$ with an assigned row $i$ satisfying
$$
 \begin{gathered}
       0\le i\le(1-\eta)P,\qquad x\ge0,\\
               -P b^{-C_0 E(r)}\le x-iP\le\delta P .              \tag{2}
 \end{gathered}
$$
Require the stable lift of $-2^{-i}(x+d)\bmod m$ to belong to $\mathcal P_0$. The inverse powers use the odd modulus. Then
$$
 \boxed{\quad
 T_d^{N-i}(x)=T_d^{N-i'}(x')
   \quad\Longleftrightarrow\quad
                   2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .
 \quad}                                                            \tag{3}
$$
All meetings are strictly below $P^2$. Constants in big-O expressions may depend on $A$ and $\eta$ as well as the fixed base. One can take the same $N$ over all rotation orbits regular at $h$ for this label. In particular this gives whole-label row experiments of [SharedColors](SharedColors.md) on the ranges where the union bound in AdvancingWraps is small.

At a fixed sufficiently large base, the heights $h$ for the individual orbit have positive lower density. The **outer** exponents $r$ in (1) are sparse. The construction is complementary to [LinearRows](LinearRows.md), where the coefficient in $P-Dr-A$ is large enough to force a fast forward passage. Here the negative displacements from the row center have a subcritical comparison. The positive displacements are at most logarithmic after an initial return. They contain a second comparison at a smaller power.

## 1. Staying near a row

Write $M=b^h$, $H=Dh$, so that
$$
                            Dr=M-1+H+Dl.                            \tag{4}
$$
At row index $j$ write the position $jP+y$. Increase $j$ by one on every iteration. Up to a first failure of $-P\le y<P$ use
$$
   \begin{array}{ll}
       y'=F(y)+s(j)-Dr-A, &y\ge0,\\
       z'=F(z)+A-s(j-1),\qquad z=-1-y,\quad z'=-1-y', &y<0 .
   \end{array}                                                     \tag{5}
$$
A negative input requires $j>0$. Both sign changes have size $O_b(r)$ for $j<P$. On the positive side the clock is reversible by $s(j)=Dr-s(P-1-j)$. On the negative side the phase $z-(j-1)+A-1$ is precisely the negative of the shifted physical phase. Thus the negative comparison has peak $O_b(U+1)$ from any entry of size at most $U$ by subcriticality. A nonstable initial phase is harmless: the first at most $\alpha$ steps before stabilization change the depth by $O_b(r)$, or give a sign change. We use the subcritical bound with this enlargement if needed.

In particular after a first switch the positive side is $O_b(r)$ by [AnyStride, (2)](../comparison/AnyStride.md) and the negative side is $O_b(r)$ by the preceding bound. All these estimates are uniform in the initial row and require no upper bound on the number of sign changes.

Choose a fixed $k_0$ with $b^{-k_0}<\eta/16$ and put $J_*=P-b^{r-k_0}$. We claim that for $\delta$ sufficiently small and $C_0$ sufficiently large, all paths in (2) have switched by row $J_*+2$. This leaves a fixed positive fraction of the rows before $P$.

On an initial positive run use the reverse estimate from floor $\lceil\delta P\rceil$. Until a switch it stays below $2\delta P$ for large $r$. Choose a fixed $p_0$ so large that for $U=b^{r-p_0}$,
$$
             2U<\eta P/8,\qquad Dp_0+A-s(J_1)\ge A_0(b,1)
$$
at a row $J_1$ between $(1-3\eta/4)P$ and $(1-\eta/2)P$ having a bounded digit sum. Such a row is obtained from a fixed terminating fraction in the interval, and $A_0(b,1)$ is the lower recovery constant in AnyStride. Take $\delta<b^{-p_0}/4$. Starting at $J_1$ the complement $v=U-1-y$ has
$$
                         v'\ge F(v)+Dp_0+A-s(J_1)-s(t)
$$
at clock $t=j-J_1$. By AnyStride, Section 2, it stays nonnegative and reaches $U$ within $2U$ clocks. This forces the switch.

For an initial negative run, (5) bounds its depth by $O_b(P b^{-C_0 E(r)}+r)$ including the possible first few steps, which is below $P$ and is less than $b^p$ at
$$
                   p=\lfloor r-C_0 E(r)/2\rfloor .
$$
On the clocks $j-1$ in the last $b^{r-k_0}$ arguments before $J_*$, the high prefix is constant with bounded digit sum. Use the no-restart return of [AdaptivePrefixes, Section 4](../comparison/AdaptivePrefixes.md) from ceiling $b^p$, at the adjusted fixed coefficient. It precludes survival on an aligned suffix of length $b^{p+O_b(E(p))}$ when $C_0$ is sufficiently large. This suffix fits after the initial row by the choice of $k_0$. The shift of one in the argument means the last input row can be $J_*$. This proves the stated cutoff and verifies the signed charts by first crossing.

## 2. The smaller blocks

Let $C,j_*$ have their meanings in AdvancingWraps. Choose a fixed nonnegative $v_*$ with
$$
                     s(v_*)=C+j_*-A,\qquad v_*\bmod b=j_* .
$$
Indeed $C-A\ge1$, and these extra digit units can be placed above the units digit. Set
$$
       V=b^{r-h}-1-v_*,\qquad I=VM,\qquad N=(V+j_*)M.
$$
Thus $I=P-(1+v_*)M$ and $N=P-(1+v_*-j_*)M<P$. We have $I>J_*+2$ for large $h$. The successive prefixes $V,\ldots,V+j_*-1$ have nonzero final digits and no carry. At prefix $U=V+j_*-j$,
$$
                 Dr+A-s(U)-H=C+j=:A_j .
$$
This follows from $s(V)=D(r-h)-s(v_*)$.

At row $I$ we need the sharper bounds
$$
                            -O_b(1)\le y\le M+5H/4 .               \tag{6}
$$
For the upper bound use any positive portion with $y\ge M$ **after the initial switch**. A switch from the negative side has $y'\le Dr+O_b(1)$ by (5). A crossing from a positive $y<M$ has excess over $M$ at most $H+O_b(1)$. On the excess itself the decreasing-clock upper coefficient is $1-A$ by subadditivity. Thus AnyStride from floor $H+Dl+O_b(1)$ gives the upper bound by (4), since $Dl\le H/10$.

For the other bound take the last $r$ rows before $I$. Both $s(j)$ and $s(j-1)$ there are $Dr-O_b(\log r)$, by complementation below $P$ and $P-I=O_b(r)$. A negative run of depth $O_b(r)$ therefore ends in a bounded number of steps. Any fresh negative entry in the final fixed number of steps is bounded in depth, since $s(I-t)=s(V)-1+H-s(t-1)$ for fixed $t\ge1$. Applying the same estimate on, for instance, the last $\lfloor\sqrt r\rfloor$ rows first gives a switch or a nonnegative input well before the end, and any subsequent negative run there lasts at most one input. This proves (6).

## 3. Exact change of coordinates

At row $UM+t$, $0\le t<M$, set $w=M-1-y$. For $0\le w<M$, complementation gives $w'=F(w)+A_j-s(t)$. For $w<0$ use $s(y)=1+s(-1-w)$, giving the signed negative line of (1) of AdvancingWraps. For $w\ge M$ the negative displacement in (5) has $z=w-M$. Therefore
$$
 \begin{split}
             w' &= M+F(w-M)+A-s(UM+t-1)\\
                &= \begin{cases}
              F(w-M)+A_j+1-Dl-s(t-1),& t>0,\\
              F(w-M)+A_j+2-Dl-H,& t=0 .
                 \end{cases}
 \end{split}                                                       \tag{7}
$$
The second line at zero uses $b\nmid U$. The extra $1$ in the other line uses the $-1$ in (4). A wrap consumes exactly one input. All the digit identities in this interval fit by (6) and the signed bounds of AdvancingWraps, or by stopping at the first possible violation.

At this inner clock the phase of $w$ modulo $D$ is
$$
         w-t+A_j-1\equiv-( (UM+t)P+y+d )\pmod D .
$$
The right side is stable by the time the first such block begins. At that origin it is the lift of $-2^{I-i}(x+d)$ modulo $m$, belonging to $\mathcal P_0$ since $g\mid I$ for large $h$. Consequently (6) supplies the required entrance and regularity gives the listed visit in the final block. Two paths of equal corrected phase have the same tag, hence the same time and position at that visit. Their physical lengths to row $N$ are $N-i$ and $N-i'$. This proves the forward construction in (3). Conversely equality implies equality of shifted phases, and doubling is invertible modulo $m$. The physical position at row $N$ is strictly below $P^2$ since $N\le P-M$ and the signed displacement is $O_b(r)$. $\square$

The [checks](verify_inner_rows.py) compare ordinary river steps with all four inner coordinate rules, including the first clock of each block. They do not verify the asymptotic estimates by finite enumeration. These special exponents permit a full interval on the positive side with any fixed subcritical coefficient. The result still requires the indicated row entrances and corrected phases.
