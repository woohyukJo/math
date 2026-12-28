# Whole intervals of exponents and exact signed endpoints

Fix a sufficiently large base $b$ and a nonzero label. Use $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$, $s=s_b$ and the notation of [InnerRows](InnerRows.md) on the negative stable cycle. In particular $a_0$ is the ordered upper threshold on that cycle, and $\mathcal P_0$ is one orbit under $\sigma^g$, where $\sigma$ is doubling and $g$ is the factor of the period supported on primes of $b$.

Let $h$ be any sufficiently large regular height of [WideWraps](WideWraps.md) on this orbit. Use the same constant $\delta_b>0$ there, decreasing it if necessary. Put
$$
 M=b^h,\qquad H=Dh,\qquad
        r=(M-1)/D+h+l,\quad 0\le l\le\delta_b M,\qquad P=b^r .        \tag{1}
$$
All the displayed indices are integers. The interval in $r$ has length proportional to its starting point at the fixed base. Since the individual regular heights have positive lower density, the union of the intervals in (1) has positive **lower logarithmic density** in the exponents:
$$
      \liminf_{X\to\infty}\frac1{\log X}
            \sum_{\substack{1\le r\le X\\ r\ {\rm in}\ (1)}}\frac1r>0 .
$$
Indeed take $\delta_b<1/(4D)$. The intervals are disjoint eventually and each contributes a sum bounded below by a fixed positive constant. All sufficiently large eligible $h\le\lfloor\log_b X\rfloor-1$ give complete intervals inside the sum. No assertion of positive lower natural density in $r$ is needed.

## 1. Ordinary positions

**Theorem (hand proof candidate).** At every $r$ in (1), both [InnerRows, (3)](InnerRows.md) and [LongPowerRows, (1)](LongPowerRows.md) hold with their respective hypotheses and conclusions. In particular take any fixed $A<a_0$ and use the ordinary drift $P-Dr-A$. At $1-\eta$ of the available rows in the longer test one gets a right window of length $\gg_b P$ and a left window of length
$$
                       \gg_b P b^{-\log_b^*r/D}.
$$
The row-corrected negative phase must lift into $\mathcal P_0$ as before. We use the fixed-data convention on constants, including $A$ and $\eta$.

## 2. Signed comparison

For any fixed $a<a_0$ consider the signed rule
$$
 \begin{split}
             x'&=x+\sigma_r(x)+a-s(t),\qquad 0\le t<P,\\
   \sigma_r(x)&=\begin{cases}
                  s(x),&0\le x<P,\\
                  Dr-1-s(-1-x),&-P\le x<0.
                \end{cases}
 \end{split}                                                       \tag{2}
$$
We use stable normalized phases $p\in\mathcal P_0$ so that $x-t+a-1\equiv2^t p\bmod D$.

**Signed theorem.** Fix $0<\eta<1$. There exist $\epsilon>0,C_1>0$ such that the inputs at all integer clocks $i$ with
$$
       0\le i\le(1-\eta)P,\qquad
        -\epsilon P\le x(i)\le P b^{-C_1\sqrt{r\log\log(10+r)}}
                                                                    \tag{3}
$$
stay in the chart and have **one common endpoint $x(P)$ per normalized phase**. Equality is at equal final clocks even from different starting clocks. The output has magnitude $O_b(r)$ and distinct normalized phases give distinct outputs.

The existence of the intervals in (1) is important here. Ordinary subcritical upper bounds only concern nonnegative portions. They do not give equality after signed restarts, even for a bounded collection of initial inputs. This assertion is still for $a<a_0$, excluding the first unit coefficient.

## 3. One coordinate calculation for both results

Use a flag $\xi\in\{0,1\}$. In the ordinary case $\xi=0$ and $y$ denotes the displacement of a river position from row $tP$ as in InnerRows. In (2) take $\xi=1$, $A=a-1$ and $y=-1-x$. In both cases the updates are
$$
 \begin{array}{ll}
 y'=F(y)+s(t)-Dr-A, &y\ge0,\\
 z'=F(z)+A+\xi-s(t-1+\xi),\quad z=-1-y,\ z'=-1-y',
                                     &y<0 .
 \end{array}                                                       \tag{4}
$$
The condition needed on the negative portions is $A+\xi<a_0$. Their phase at the indicated clock is $z-t+A$, the negative of the shifted river phase in the ordinary case, and $x-t+a-1$ in (2). The index $t-1+\xi$ can be translated into the comparison at its actual clock, with the phase in the full stable cycle. The subcritical upper bound on the whole cycle therefore applies.

The initial return argument of InnerRows, Section 1, works in both cases. The right side of its input window is the same positive interval for $y$ in (4). For (3) take $\epsilon$ slightly smaller and $C_1$ slightly larger than the required constants to allow the unit in $y=-1-x$. The negative portion has peak $O_b(U+r)$ from magnitude at most $U$. Use $t$ instead of $t-1$ for its return in the signed case. This only changes the end index by one, and the aligned list ending just before $J_*$ of that argument still fits. After a switch, $|y|=O_b(r)$ through clock $P$ at either flag, by the same two bounds as in InnerRows. The later cutoff shifts below use $M\asymp_b r$.

Take $C,j_*$ of AdvancingWraps. Choose a fixed integer $v_*$ with $s(v_*)=C+j_*-A$ and $v_*\bmod b=j_*$, possible since $A<C$. Put
$$
           V=b^{r-h}-1-v_*,\qquad I=VM,\qquad N=(V+j_*-1)M .
$$
Use prefixes $U=V+j_*-j$ for $j=j_*,\ldots,2$. At global clock $t=UM+i'$ with $0\le i'<M$ we have $s(t)=s(U)+s(i')$ and
$$
                    Dr+A-H-s(U)=C+j .
$$
The initial bound at $I$ is now
$$
                    -O_b(1)\le y(I)\le M+3D\delta_b M .             \tag{5}
$$
For the upper bound any positive portion above $M$ after the initial switch at the large scale enters with excess at most $H+Dl+O_b(1)$. This follows from (4) and $Dr=M-1+H+Dl$ whether crossing from $[0,M)$ or changing sign. Use subadditivity on the excess and [AnyStride, (2)](../comparison/AnyStride.md) with reverse coefficient $1-A$ and floor $2D\delta_b M$ for large $h$. The peak is at most $3D\delta_b M$. The lower bound follows as in InnerRows, Section 2, since the last $r$ clocks before $I$ have both digit sums $Dr-O_b(\log r)$, and the final fixed number have digit sums $Dr-O_b(1)$. A fresh negative entry stays negative for at most one more input throughout the final $\lfloor\sqrt r\rfloor$ clocks.

With $w=M-1-y$ the two rules for $w<M$ are the same as in [AdvancingWraps, (1)](AdvancingWraps.md). When $w\ge M$ use $z=w-M$ in (4). Thus
$$
                     w'=M+F(w-M)+A+\xi-s(t-1+\xi),
$$
which gives exactly [WideWraps, (1)](WideWraps.md), including the case $i'=0$, $\xi=0$ since $b\nmid U$. The phase $w-i'+C+j-1$ is $-1-y-t+A\bmod D$ in both cases. In the signed case this equals $2^t p$. As $g\mid I$, the initial phase is in the required orbit. The assertion in the ordinary case likewise follows from its phase hypothesis as in InnerRows. The input bound (5) gives the required initial chart.

WideWraps thus supplies a common visit inside the final block per phase, before $N$. The outer bounds justify continuing in (2) through clock $P$. This proves the signed theorem. In the ordinary case $N=P-O_b(r)<P$, and the same visit proves (3) of InnerRows at the new $N$. The proof of LongPowerRows uses just that conclusion applied to $A-1$, at this very exponent. All its other estimates hold for every large $r$, so its claim follows as well. $\square$

## 4. Using a programmed height inside a band

There is a simultaneous version with the prescribed targets of [GrowingTargets, Section 5](GrowingTargets.md). Keep the label and the chosen orbit above. Take any fixed external drift $e_0$, fixed coefficient $C'$ and a fixed finite early list
$$
         (\tau,w_*),\qquad \tau\ge1,\qquad
              \zeta=1-C'-\tau-w_*\bmod m\in\mathcal R .
$$
Choose $d_0>e_0$ with $d_0\equiv2-C'\bmod D$. Prescribe any fixed earlier target at drift $d_0$ for each hit phase $\zeta$. At all sufficiently large regular $h$ there are intervals of consecutive $r$ inside (1), of length tending to infinity, on which each list has these target meetings in the coordinates above the cut. This allows any prescribed arithmetic progression in the selection of $r$. We detail what the meetings mean.

Put $X=M-1+H+D\lfloor\delta_b M/3\rfloor$. Apply GrowingTargets with drift $d_0$, origin residue zero, coefficient $C'$ and cutoff $X$. Its origins lie within $o(X)$ above $X$, and the available additive window in multiples of $D$ has length tending to infinity and $o(X)$. Thus all the resulting $r$, on dividing the parameters by $D$, are inside the band. The meeting assertion concerns the outputs obtained from
$$
      Dr-1-C'-F(w_*)-s(\tau),\qquad
            z\gets F(z)-C'-s(j-1)\quad(j=\tau-1,\ldots,1).
$$
They meet the prescribed targets at $d_0$ before position $2X$. With $k=(P+Dr-C'+1-d_0)/D$ this fits in a block of width $b^k$. Use boundary $Y=U b^k$ where $U$ is the repunit of length $d_0-e_0$. The identities of [PhaseBridge, Section 4](PhaseBridge.md) show that this is ordinary iteration at $e_0$ from $Y-\tau P-1-w_*$, and the meetings are with the translated targets $Y+z_\zeta$. In particular taking a single target merges the whole list. These target visits require the same $r$ as the signed and ordinary statements, but the actual orbits under consideration must still be shown to enter the early list. No such implication is assumed.

The [checks](verify_wide_wraps.py) test both flags and the relation of the exponent endpoints, positions and target inputs.
