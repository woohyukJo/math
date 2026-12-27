# The second term in the passage scale on long cycles

Use the long-cycle hypotheses of [LongHarmonic](LongHarmonic.md), in particular a nonzero stable cycle of length $\ell\ge b^{3/4}$ modulo $D=b-1$. Write $s=s_b$, $L=\log b$, $l=\log L$ and
$$
   \epsilon=\exp(-l^{3/2}),\qquad
   \beta=\Xi+\Lambda,\qquad K=\beta b/L,\qquad
             \boxed{\quad K'(\log K'+2\gamma-1)=\beta b.\quad}       \tag{1}
$$
Here $\gamma$ is Euler's constant, and we use the positive solution greater than one. Keep the full-cycle ordered upper threshold $a_0$ and raised coefficient $C$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md). Thus
$$
   1/2<\beta\le2/3,\quad U=1/2+O(b^{-1/5}),\quad
    \Xi=1/2+O(b^{-1/5}),\qquad
        |a_0+b\Lambda|+|C+b\Lambda|=o(\epsilon^2 b)
$$
with $U$ as in [GroupSpeed](GroupSpeed.md). These estimates follow as in LongHarmonic, using $1-U\le\Xi\le1/2$ and [FasterMargin](FasterMargin.md).

**Theorem (hand proof candidate).** Put $P=b^h$, $Q=P/b$. Take the exact comparison at coefficient $a\ge C$ from clock zero with initial height $0\le y(0)<P$, in the phase order of the cycle. Follow
$$
           y(t+1)=y(t)+s(y(t))+a-s(t),\qquad
             y(t)-t+a-1\equiv 2^t p\pmod D
$$
on nonnegative inputs, with signed continuation below zero as in [HarmonicPassage](HarmonicPassage.md). Let $T$ be its first hitting time of $P$. Use
$$
        x=\frac{a-a_0+y(0)/Q}{K'},\qquad
        \Phi(x)=\frac{1+H_i-x}{i}\quad(H_i\le x\le H_{i+1}),\qquad
                           \Phi(x)=1\quad(0\le x\le1)
$$
where $H_i$ denotes the $i$th harmonic number. For a sufficiently large absolute $B_0$, uniformly on
$$
                  1+B_0\epsilon\le x\le(\log K')/5 ,
$$
we have
$$
           \boxed{\qquad T/Q=K'\Phi(x)+O(\epsilon K').\qquad}       \tag{2}
$$
The order is sufficiently large at each sufficiently large base. The lower bound holds also for the ordered upper comparison at $a\ge a_0$, with any nonnegative entry clock and the stated starting height as an upper allowance, on the entire range $0\le x\le(\log K')/5$. On $x\le1-B_0\epsilon$ it gives the stronger lower bound $T/Q\ge b-3-\lfloor y(0)/Q\rfloor$.

In particular the passage scale has the expansion
$$
 K'=\frac{\beta b}{L}
      \left(1+\frac{\log L-\log\beta-2\gamma+1}{L}
               +O\left(\frac{(\log L)^2}{L^2}\right)\right).
                                                                    \tag{3}
$$
This follows by substitution in (1). In (2) the implicit form of $K'$ is essential at the stated precision. For example inside the first interval the time in $Q$ units is $2K'-(a-a_0+y(0)/Q)+O(\epsilon K')$. The error in (2) is smaller than $K/L^m$ for each fixed $m$. It is still large in integer clock units.

## 1. The last full period before speed $b$

We sharpen the first-period exclusion of [SpeedEnvelope](SpeedEnvelope.md) on these cycles. From height $o_h(P)$, the ordered upper comparison at
$$
                    a_0\le a\le b(1-U-\epsilon)
$$
has peak $o_b(P)$ through clock $Q$. This means that the upper limit of peak divided by $P$ at each base tends to zero. We allow the same arbitrary entry clocks as in that note.

Here are details of the change of parameters. In SpeedEnvelope take
$$
  m_0=\lceil\epsilon^{-40}\rceil,\quad T_0=\lceil b/m_0\rceil,\quad
  w=T_0/b,\quad \rho=\epsilon^4,\quad
  \lambda_0=(L-100l^{3/2})/(1-U-a_0/b).
$$
Use $g(\xi)$ of its Section 1 with $T_0$ periods, $\xi=U+a/b$. We claim
$$
 g(\xi)\le(1+\epsilon^2)
       \exp\{\xi-1-\lambda_0(1-\xi)_+-(1-\xi)_+^2\}
                           \qquad(|a|\le2b).                        \tag{4}
$$
Indeed its Section 2 first gives $g(\xi)\le e^{\xi-1}+O(w+b^{-1/5}+1/T_0)$ by the same weighting over $T_0$ periods. The right side error is $O(\epsilon^{40})$. A maximizing violation of (4) must therefore satisfy $\xi\ge U+a_0/b$ and $1-\xi\ge10\rho$, since $L\rho=o(\epsilon^2)$ and $\lambda_0\asymp L$. At a violation $G=g(\xi)\gg\epsilon^{-100}/b$. Repeat Sections 3–5 there. The subdivision into $m_0$ intervals gives (4) of that note unchanged. Its supporting exponential has slope $O(L)$, so the error $O(L^3 w)$ there suffices. The estimates (8) there follow from the first bound on $g$ with the new error and $1-\xi\ge10\rho$. The intervals around fractional time $\rho$ still have mesh $o(\rho^2)$, and the exponential weight there is at least $1/2$. The final loss is a fixed multiple of $G\rho^6$. Both $G L^3 w$ and $1/T_0$ are $o(G\rho^6)$ because $L^3\epsilon^{40}=o(\epsilon^{24})$ and $\epsilon^{-40}/b=o(\epsilon^{-76}/b)$. This is the same contradiction, proving (4).

For $\lambda=1+\lambda_0$ the right side of (4) is at most $(1+\epsilon^2)e^{\lambda(\xi-1)}$ on both sides of one. Now work on just the first clock period, time in units of $Q$ and running maximum $y$ in units of $P$. Until first attaining one, the shorter intervals of SpeedEnvelope, (4), give
$$
           \Delta y\le
     (1+\epsilon^2)e^{O(\lambda w)}
           e^{\lambda(-\epsilon+y-t)}\Delta t+O(1/b)+o_h(1),
$$
where $t,y$ denote left endpoints. This is the same prefix argument with the time prefix digit at least $bt$ and position prefix of weight at most $by+1$. The initial floor can be $o_h(P)$ since the next pivot starts with a fresh entry. A crossing at the last interval uses at most its full length. Multiply by $\lambda e^{-\lambda y}$ and sum, bounding the drop of $e^{-\lambda y}$ by this upper estimate. The left Riemann sum for $\lambda e^{-\lambda t}$ is at most $1+O(\lambda w)$. We obtain at the end, or at a first attainment, after the height limit,
$$
             e^{-\lambda y}\ge
               1-(1+O(\epsilon^2+\lambda w))e^{-\lambda\epsilon}
                         -O(\lambda m_0/b)
                 \ge\lambda\epsilon/2 .
$$
Hence $y=O(l^{3/2}/L)=o(1)$, excluding even a first attainment. This proves the first-period assertion.

## 2. Counting complete periods from below

Set
$$
          W_-=\lfloor b(1-U-\epsilon)\rfloor-a_0,\qquad
                            D_*=\lfloor2\beta b/3\rfloor .
$$
For $0\le d<W_-$ let $m(d)$ be the minimum of $b$ and the integers $\lfloor b g(1)\rfloor$ in [HarmonicBound, Section 1](HarmonicBound.md) at coefficients $a_0+p$, $0\le p\le d$. In this paragraph $g$ is the last passage time of a limiting running maximum, in units of $P$ on both axes. The maximum starts at zero and must strictly exceed one. Thus $g(1)$ is the last clock at height one. Write $r(d)=m(d)-1$.

First $m(d)\ge2$ throughout. Otherwise on a realizing limit $S(g(1))\le p+1$ by [CriticalSpeed, (2)](CriticalSpeed.md), with $S$ the digit sum of a terminating fraction. In units of $Q$ the fractional part of the clock $b g(1)$ is at most $(p+2)/b$, by its first fractional digit. The first period gives only $o_b(P)$ by Section 1. If necessary the following fraction of a period adds at most $((p+2)/b+o_b(1))P$ by [TightSpeed, (1)](TightSpeed.md). To apply that bound one subtracts the period prefix in time and stays below the target through the first attainment. One can also use the bound up to a level $1-\delta$ and then let $\delta$ decrease. Since $p/b\le2/3+o(1)$, this cannot reach one.

Use (8) of [IntegerPeriods](IntegerPeriods.md) to define $k(d)$ from $r(d)$, and $F(d)$ there with $W=W_-$. We have
$$
                         \max_{d<W_-} k(d)=o(b).                    \tag{5}
$$
For each fixed $\delta>0$, up to $d\le(\beta-\delta)b$ the bound (4) in HarmonicBound gives $m(d)\ge b^\zeta$ for some fixed $\zeta>0$ when the range is nonempty. Thus only $o(b)$ subtractions in (8) are possible there. Above it there are at most $\delta b+o(b)$ additional ones since $r\ge1$. Let $\delta$ tend to zero.

We prove $r(d)\ge F(d)$. It suffices to consider $m(d)\le\lfloor b/10\rfloor$. On a realizing limit at increment $p\le d$, take all levels $i/b$ from $i=0$ to $b-1$. With last times $g(i/b)$ put
$$
        \lfloor b^2 g(i/b)\rfloor=b u_i+z_i,\qquad
        D_i=p+i-u_i,\qquad d_i=D_i-z_i .
$$
The digit-sum bound gives $d_i\ge0$. From a level to the next while $u$ is unchanged, the two-digit argument of HarmonicBound, (5), gives
$$
                        d_{i+1}\le d_i-r(d_i)                       \tag{6}
$$
as long as $d_i<W_-$. It applies also at level zero, using the last time at zero. After subtraction of the time prefix the portion can start at an arbitrary clock with vanishing initial height. The definition of $m$ uses a strict excess over the next level, which the last-passage construction provides. The estimate needs only $d_i<W_-$, even if $p+i$ is larger.

Group the levels by equal $u_i$. At the first level of such a group write $D'=D_i$. If $D'<W_-$, the number of unchanged steps is at most $k(D')$, by (6) and monotonicity of $r$. At the beginning of the next group the new value is at most $D'+k(D')$, since a change of $u$ costs at least one. A group starting at $D'\ge W_-$ must occur: otherwise even the last level would have $D_{b-1}<W_-+o(b)$ by (5), whereas $D_{b-1}\ge b-1-\lfloor b/10\rfloor$.

At the first such group, with initial index $i$ and clock digit $u$, we have
$$
                     F(d)\le u,\qquad i\le W_-+o(b)+u-p .
$$
Indeed the initial parameter is at most $p\le d$, and the nondecreasing step map defining $F$ dominates the group changes. The second bound uses (5) on the preceding group. At clock $uQ$ the limiting height is at most $i/b$ in units of $P$. The final last time $g(1)$ must have leading digit **at least $u+1$**. Otherwise its fractional time in this period is at most $(p+2)/b$, as before. TightSpeed would give total height at most
$$
                   (i+p+2)/b+o_b(1)\le 2/3+1/10+o_b(1)<1.
$$
This proves $m(d)\ge1+F(d)$. The extra one pays for the last period after the change of speed.

For the preliminary lower bound in (9) of IntegerPeriods, use HarmonicBound, (6), with $K_-=0.90K$ and the corresponding cutoff $0.95\beta b+O(1)$. For these fixed relative margins the proof there uses only $0.90<0.95<0.975<1$ at the successive cutoffs and the uniform lower bound on $\beta$. Thus $r(d)\ge R_{0.90K}(d)$ up to that cutoff. Until reaching it, one step $d\gets d+k(d)$ reduces $R_{0.90K}$ by at most one, as in (11) of IntegerPeriods. At the cutoff the value is $o(1)$. It follows that $F(d)\ge R_{0.90K}(d)-o(1)$ through $D_*$, also when capped. This exceeds $R_{0.80K}(d)$ there for large $b$: the larger scale gives at least the ratio $0.90/0.80$, and even the smaller function tends uniformly to infinity on this range by the harmonic number estimate.

We can now apply Proposition 2 of IntegerPeriods. Since $W_-=\beta b+O(\epsilon b)$, the scale in its conclusion is $K'+O(\epsilon K')$. For the required lower bound on $T$ allow a general initial height bound $\theta P$. Begin at the first level $i/b$ strictly above $\theta$, with $i=\lfloor b\theta\rfloor+1$ and coefficient $a=a_0+p$. We have $p+i\le D_*$ in the range of the theorem. If $T/Q\ge b/10$ the first bound is automatic. Otherwise the same group argument forces $T/Q\ge F(p+i)$ in the height limit. The internal levels are strictly exceeded, and the last extra period is unnecessary now. Replacing $p+i$ by $K'x$ costs at most one. Replacing the scale by $K'$ costs $O(\epsilon K')$, since on the $j$th piece the derivative of $R_t(d)$ in $t$ is $(1+H_j)/j\le2$. At $x\le1-B_0\epsilon$ with a sufficiently large absolute constant, $F(p+i)\ge R_{K'-O(\epsilon K')}(p+i)>p+i$, hence $k(p+i)=0$. Every step must change the clock digit until the last level. This gives at least $b-2-\lfloor b\theta\rfloor$ periods in the limit, implying the stated stronger bound with one period of slack. As in HarmonicBound one may use the last nonnegative portion ending at the first hit, so signed restarts do not weaken the bound.

## 3. Starting the fast schedule at a finite order

Put
$$
  A=\lceil(-\Lambda+\epsilon/L^2)b\rceil,\qquad
  B_+=\lceil b/2\rceil+50,\qquad W_+=B_+-A,\qquad
  J=\lceil K'(1+10\epsilon)\rceil .
$$
Use the integer array (1) of IntegerPeriods at $J$. We have
$$
                       W_+\le Y_0,\qquad Y_0-W_+=O(\epsilon b) .     \tag{7}
$$
Indeed $W_+=\beta b-(\epsilon/L^2)b+o((\epsilon/L^2)b)$ and $\mathcal W(J)=\beta b+ (10+o(1))\epsilon\beta b$ by differentiation, with $\sqrt J\log J=o(\epsilon b)$.

We will prove by induction on $h$ the following assertion for all $J\le p<W_+$. At coefficient $A+p$, signed order at least $h$ on negative inputs, allow additional nonnegative multiples of $D$ at each update preserving the phase. From any nonnegative entry at clock zero through 30 reach $P$ by
$$
                              (M(p)+1)Q .                           \tag{8}
$$
As in [Interpolation](Interpolation.md), subtractions of prefixes in the proof use this stronger assertion. We need (8) even when $M(p)=1$.

Take $l_*=\lceil l^{4/5}\rceil+500$ and $h_0=l_*+20$. We record the details of the two uses of the finite ascent of [ShrinkingMargin, Section 2](ShrinkingMargin.md). The first uses
$$
                  \varepsilon=\epsilon/(4L^2),\qquad G=\exp(-l^3)
$$
at $l_*$ and $h_0$. In [ScaleError](ScaleError.md) take $\tau=\varepsilon^2$. As in [FasterMargin, Section 1](FasterMargin.md), for the sign condition use [DescentTime, (1)](DescentTime.md) in place of $2^{-(l_*-2)}=o(\varepsilon)$. Its error $\exp(-(\tfrac12-o(1))(l_*-2)^2\log(l_*-2))$ is $o(\varepsilon)$. All required inequalities hold:
$$
 \begin{gathered}
       h_0^2\tau=o(\varepsilon),\quad
       (\tau/32)^{h_0+1}=\exp(-O(l^{23/10}))\gg G,\qquad
       b^{1/4}\tau^{3h_0}=b^{1/4-o(1)},\\
       G\varepsilon=b^{-o(1)},\quad
       \varepsilon/2^{h_0}=b^{-o(1)},\qquad
       (100l_*+5)b<\varepsilon b^{l_*}/128 .
 \end{gathered}
$$
In particular the cell errors of ScaleError are $o(G\varepsilon)$ with the required ratios between successive subdivisions, the first $\lceil4/G\rceil$ periods cost $o(b\varepsilon)$ digits of clock prefix, and $bG/2>\lceil4/G\rceil$. Recovery time $O(\varepsilon^{-1}b^3)$ is below $b^{l_*-1-1/3}$, and $1/(G\varepsilon)=o(b\varepsilon)$. These verify the finite ascent at $h_0$ and the unit comparison and reverse bound at orders above $l_*$ used in [Interpolation, Sections 2–4](Interpolation.md), exactly as in [RelativeFront, Section 1](../rivers/RelativeFront.md). An initial nonnegative count or the short recovery of Interpolation is sufficient for each use. For $h=h_0$ the finite ascent gives a hit by $\lceil4/G\rceil Q$. This proves (8) if $M(p)\ge\exp(2l^3)$.

For the remaining $p$, the width formula (7) of IntegerPeriods gives
$$
    Y_0-p\le\sum_{j=1}^{M(p)} w_j=O(J(1+l^3)),\qquad
                         A+p\ge b/2-O(J l^3).
$$
A second use of the finite ascent takes
$$
                    \varepsilon_2=l^{-5},\qquad G_2=\exp(-l^{9/10}).
$$
There is fixed positive slack in normalized cost since $(1-A-p)/b=-1/2+o(1)$ and $\Lambda\ge-1/6$. The same conditions hold with these parameters, in particular $h_0^2\varepsilon_2^2=o(\varepsilon_2)$ and $(\varepsilon_2^2/32)^{h_0+1}=\exp(-O(l^{4/5}\log l))\gg G_2$. Here the initial count is nonnegative since $A+p>b/3$ at the first 30 clocks. The **first-period** bound of ShrinkingMargin now gives height at least $G_2 P/2$ by clock $Q$, unless already finished. Use the value at $Q$. Subtract $iQ$ in space with $i=\lfloor G_2 b/4\rfloor$, and $Q$ in time. Until reaching $P$ the new coefficient is $A+p+i-1\ge\lceil b/2\rceil+8$, since $G_2\gg l^3/L$. [SpeedB, part 1](SpeedB.md) gives the remaining $(b-i)Q$ within $(b-i)Q/b+1<Q$ clocks. Thus (8) holds even with just two periods.

## 4. Ascent in the order

Suppose (8) is proved at $h-1$. As in HarmonicPassage put $R=Q/b$. Enter period $u$ with $i$ complete position intervals of length $Q$, which means $y\ge iQ$ at $uQ+v_0R$ or by 30 clocks later. Use $v_0=0$ initially at $u=i=0$, and $v_0=1$ later. Write $d=p+i-u$.

When $d<W_+$ begin at $v=v_0,z=d-v$. While $z\ge J$, schedule the next full interval with duration $(M(z)+1)R$. This applies (8) at the smaller order with coefficient $A+z$ since $z\le d<W_+$. Indeed after $l'$ such spatial steps,
$$
                             z=d+l'-v .
$$
Subtract $(i+l')Q$ in space and $uQ+vR$ in time. Before the next target the spatial prefix adds exactly, including the local signed convention. When the spatial prefix is zero the larger signed order is allowed. The time prefix adds at cost at most $u+v$ by subadditivity. These translations preserve the phase condition and any saving is a multiple of $D$. Use the full-level wait of Interpolation, Section 3, after each attainment, also if that level was already reached. It gives another restart within 30 clocks of the scheduled time. Its coefficient condition holds since $z$ changes to $z-M(z)\ge0$, and $A\ge-b/5$.

The total number of scheduled steps is $N=k(d-v_0)\ge1$. In later periods $d>J$ since each completed period increases $d$ by at least one. We have
$$
        N\le J+1,\qquad 0\le d+N-v_{\rm end}<J,\qquad
                  v_{\rm end}\le W_++J+1<0.8b .
$$
All scheduled times thus fit inside the period. Always stop at the final attainment of $P$. Otherwise the remaining parameter places the coefficient $A'=A+d+N-v_{\rm end}$ in $[A,A+J)$. Interpolation, Section 4, gives **one further interval** by $(u+1)Q+R$ with the required restart. More explicitly the unit comparison attains $(i+N)Q+(b-v_{\rm end})R$ by $(u+1)Q$ and the reverse bound keeps a loss below $R$ there. Above the pivot one $R$ lower the coefficient becomes $A'+b-2$, so SpeedB supplies the remaining $(v_{\rm end}+1)R$ in less than $R$ clocks. The final full-level wait gives the next restart.

The new $d$ equals the old $d+N$. By (3) of IntegerPeriods this reduces $M$ by at least one. Consequently after at most $M(p)$ periods either the target was reached or $d\ge W_+$. In the latter case $i\ge2$. Remove the actual starting clock, of digit weight at most $u+1+30$, and the spatial pivot $iQ$. The resulting coefficient is at least $B_+-31\ge\lceil b/2\rceil+8$ on nonnegative inputs before the target. SpeedB gives attainment within $(b-i)R+1$ clocks without a negative step. **One** period suffices since $R+30+(b-i)R+1\le Q$ for $i\ge2$. This is why (8) has $M(p)+1$ rather than a larger terminal allowance. It completes the induction.

## 5. Arbitrary initial height

Use $i=\max(0,\lfloor y(0)/Q\rfloor-1)$ and $p=a+i-A$. For $x$ in (2),
$$
            p=K'x+o(\epsilon K'),\qquad
             J\le p<W_+,\qquad p\le J(\log J)/4
$$
with a sufficiently large absolute $B_0$. For $i>0$ the height above $iQ$ starts at least at $Q$. The nonnegative-count comparison in HarmonicPassage, Section 3, preserves this chart until the target. At $i=0$ the signed convention applies directly. The translated target is at most $P$, so (8) and (4) of IntegerPeriods give
$$
                T/Q\le M(p)+1\le R_J(p)+O(J^{1/3})
                              \le R_{K'}(K'x)+O(\epsilon K').
$$
Together with Section 2 this proves (2). $\square$

The [integer checks](verify_sharp_passage.py) test the decreasing-table bounds, the scheduling of the last period, the residue translations, and the relation between the two scales. The order-limit proof is independent of this finite testing.
