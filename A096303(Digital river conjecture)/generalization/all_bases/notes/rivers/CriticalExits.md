# An intermediate exit at most once on a sequence of powers

Take any sufficiently large base $b$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Fix a nonzero doubling label $\mathcal R$ modulo $m$, of period $\ell$. Use the **full** negative stable lift modulo $D$ and its ordered upper threshold $a_0$ from [GrowthEquivalence](../comparison/GrowthEquivalence.md). With the raised coefficient $C$ of [RaisedCoefficient](RaisedCoefficient.md) and $U,\omega$ of [LinearClasses](LinearClasses.md), put
$$
 \Delta=C-a_0,\qquad \omega=1-U-a_0/b,\qquad
 \rho=\omega/2,\qquad q=\Delta+1 .
$$
In particular $\omega\gg(\log b)^{-2}$ and $q=o(b\omega)$. We will take $b$ large enough that $10(q+2)<\rho b$.

For a sufficiently large exponent $h$ write
$$
 P=b^h,\quad Q=P/b,\quad d=P-Dh-a_0,\qquad
 T_i=b^{h+i},\quad B_i=T_i P,\qquad
 i_0=\lceil10\log_b(h+2)\rceil,\quad J=\lfloor\lambda\sqrt h\rfloor ,
$$
where $0<\lambda<\sqrt{2/D}$ is fixed. The symbols $T_i$ in this note denote **clock values**. The physical map at drift $d$ is written $F+d$. For each start in $[0,2P)$ of label $\mathcal R$ at this drift, let $x_i$ be its first position at or above $B_i$, minus $B_i$.

**Theorem.** There is a fixed $\epsilon_b>0$ such that each start has
$$
                 \epsilon_b P<x_i<(1-\rho)P                       \tag{1}
$$
at most once for $i_0\le i\le J$. At every other index its offset lies in the two windows of a single row test. This result does not assume survival or early hits of the exact comparison at $a_0$.

Here are consequences for a label with more than $\ell$ classes at any fixed drift.

1. There must be at least $J-i_0$ different first offsets at $B_{i_0}$ in a single narrow range near $P$ specified below. In fact for each $i_0<i\le J$ there must be a path giving (1) at $i$.
2. Each such path supplies an ordinary critical comparison at times $T_{i_0}$ through $T_i$ with **no change of the clock rule**. Its depth at the earlier powers stays in a band of width $\Delta Q+O_b(h^3)$. At the last power it reaches at least $\rho P-1$, and it must pass through many intermediate bands in a prescribed order.
3. At every $0<\xi<1/4$, apart from $o_b(\sqrt h)$ indices, all these intermediate bands must be entered with surplus greater than $b^{h^\xi}$ over their respective left pivots.

The excess over the period is already excluded by [ConstantExcess](ConstantExcess.md) except possibly on cycles of length at least a fixed positive fraction of $b$. A single class on each label is the stronger goal. The current result gives a different necessary condition even for the weaker count.

## 1. One global clock

Until the largest cut use
$$
       X=(t+1)P-1-v,\qquad 0\le v<P
$$
on the nonnegative depth side. At the start take $t=\lfloor X/P\rfloor$, which is zero or one. On this side compute $v'=F(v)+a_0-s(t)$. When the result is at least $P$ keep $t$ and use $v'-P$ instead. Call this a hold. In all other cases advance $t$ by one, including on a negative input where $y=-1-v$ has rule
$$
                        y'=F(y)+s(t+1)-Dh-a_0 .                     \tag{2}
$$
These are exactly the ordinary updates of $X$. The depth phase $v-t+a_0-1$ is congruent to $-(X+d)$ modulo $D$. At the large clocks used below it is stable and doubles on every update.

Choose $D\lambda^2/2<\theta<1$. A sign change or hold enters its new range with magnitude $O_b(h)$. In (2) complement the clock below $b^{h+J+1}$ to use the decreasing-clock upper rule with coefficient $D(J+1)-a_0$. By [AnyStride, (9)](../comparison/AnyStride.md) from a floor of order $h$, the logarithm to base $b$ of its peak is at most
$$
                     D\lambda^2 h/2+O_b(\sqrt h\log h)<\theta h .
$$
In particular $y\le P^\theta$ on every such run. A first-failure argument justifies the sign formulas through $T_J$. Two immediate consecutive holds are impossible since the reset has size $O_b(h)$. The first exit at $B_i$ is therefore read either at $t=T_i-1$ with negative depth and $x_i\le P^\theta$, or at $t=T_i$ with
$$
                        x_i=P-1-v(T_i)\le P+P^\theta .             \tag{3}
$$
Use the state on arrival at that clock, before any hold there.

After **any** hold or sign change at clock at least $h^3$, all subsequent nonnegative portions have height $O_b(h)$. Indeed their entrances have that bound and the quadratic late-entry estimate at $a_0$ in GrowthEquivalence applies on the full, untranslated clock. It precludes a further hold. Thus (1) is impossible at every strictly later cut once the corresponding arrival is past this event. A negative run persisting through a cut already gives a small offset or (3) near $P$.

At $T_l$ with $i_0\le l<J$, suppose
$$
                          v(T_l)\ge qQ+2b .                        \tag{4}
$$
Remove $qQ$ in space and $T_l$ in time. The remaining coefficient is $a_0+q-1=C$, with unchanged cycle. Indeed the two digit prefixes add exactly until the target $(b-q)Q$ on the remaining time range of length $(b-q)Q$. By RaisedCoefficient, Section 2, this target is hit by its own clock without a negative output. Thus there is a hold strictly before $T_{l+1}-1$. This argument covers a hold at the initial clock too.

## 2. Bands required by a late intermediate exit

Suppose (1) occurs at $i>i_0$. At every earlier power $T_l$, $i_0\le l<i$, the state is nonnegative, and it stays nonnegative with no hold through arrival at $T_i$. Otherwise the preceding late argument contradicts (1). A hold or sign change producing the state at $T_i$ could not itself give (1) by the reset size. Write $v(t)$ for the resulting exact comparison on this interval. It satisfies
$$
             Q-h^3 < v(T_l)< qQ+2b,\qquad
                       v(T_i)\ge\rho P-1 .                          \tag{5}
$$
For the lower bound apply [GrowthEquivalence, (2)](../comparison/GrowthEquivalence.md) with spatial exponent $h-1$ and clock exponent $h+l$. Since $l\ge i_0$, the required separation of exponents holds. A height at most $Q-h^3$ would give peak at most $Q+O_b(h)$ on the entire remaining unheld path. The upper bound follows from (4). Thus (5) proves the at-most-once assertion, including the possible first bad index $i_0$. Since the earlier arrival cannot have occurred with negative depth, (3) and (5) give
$$
           P-1-qQ-2b < x_{i_0}< P-1-Q+h^3 .
$$

For the last interval put
$$
              T=T_{i-1},\qquad m_*=\lfloor\rho b/3\rfloor .
$$
At **every** $1\le k\le m_*$ we have
$$
                    kQ-h^3<v(kT)<(k+\Delta)Q+2b .                  \tag{6}
$$
For the upper bound use the time prefix $kT$ and spatial prefix $(k+\Delta)Q$, again retaining coefficient $C$ and forcing a hold well before $bT$. For the lower bound, on positive excesses over $kQ$ remove $kT,kQ$. Up to the last clock $bT$ and before a hold, the comparison is exact at $a_0$. If initially $v(kT)\le kQ-h^3$, any crossing from below is delayed by $\gg_b h^2$ steps since single gains below $P$ are $O_b(h)$. Every such crossing starts a portion from $O_b(h)$, so the sharper late-entry bound [GrowthEquivalence, (3)](../comparison/GrowthEquivalence.md), with delay $h^{1+o(1)}$, gives peak $O_b(h)$ on it. This contradicts the terminal lower bound in (5). Statement (6) follows.

## 3. A common survivor calculation across different last powers

Fix $1\le k\le m_*$, $0<\xi<1/4$ and $L=\lceil b^{h^\xi}\rceil$. The number of different $i>i_0$ permitting (1) **with any witnessing start** and
$$
                              v(kT)-kQ\le L                          \tag{7}
$$
is at most $h^{2\xi+o_h(1)}$. This even bounds the number of different terminal depths at those indices counted as pairs with the index.

To see this, consider $z(t)=v(kT+t)-kQ$ through $t=(b-k)T$. Its last nonnegative portion begins before $t=h^3$ since otherwise its $O_b(h)$ initial height and the late bound would contradict $z((b-k)T)\ge\rho P-1-kQ$. It starts at most at $L+O_b(h)$ by (7) or a crossing, and has exact coefficient $a_0$. Set $H_*=2L$ and $T_*=b^{5\lceil\log_b H_*\rceil}$. This clock is much smaller than $T$. By [ExactLiftSurvival, (2)](../comparison/ExactLiftSurvival.md), all the resulting exact survivors have at most
$$
                       (\log_b H_*)^{2+o_h(1)}=h^{2\xi+o_h(1)}
$$
possible states at $T_*$. Here the phase set is the full stable cycle and $kT$ is a permitted shift. It is important to remove the time prefix **before** applying the survivor count.

No two different last powers can use the same such state. Suppose $T<T'$ do, so $T'\ge bT$. The two translated trajectories agree up to $(b-k)T$. The longer has by then reached at least $\rho P-1-kQ$. At its local clock $bT$ it is still at least $qQ+2b$. We justify the latter estimate. On the entire nonnegative portion with $z<P$, the complement $P-1-z$ obeys a reverse upper comparison with coefficient $D(J+1)-a_0$, by complementing the clock up to $b^{h+J+1}$. Rounding its initial value up to the next multiple of $b^{h-r}$ with $r=\lfloor\lambda'\sqrt h\rfloor$ and $0<\lambda'<\sqrt{2/D}-\lambda$, the excess above this pivot starts at $O_b(h)$ and gains an extra coefficient at most $D(r+1)$. By (9) of AnyStride its peak has base-$b$ logarithm at most
$$
                     D(\lambda+\lambda')^2 h/2+o_h(h)< h-r .
$$
As in Section 4 there, the loss of $z$ is $o_h(P)$. This estimate is uniform on all the portions considered here. Since $k\le\rho b/3$ and $q<\rho b/10$, the claimed lower bound follows.

At clock $bT$ on the longer portion, subtract $bT$ in time and $qQ$ in position. The new coefficient is $C$ until a hit of $(b-k-q)Q$ in the excess. This target is positive, and it is reached within $P$ more clocks by RaisedCoefficient. There is room because $bT+P<(b-k)T'$. This would force a physical hold on the longer path, a contradiction. For a fixed last power the common state already determines the endpoint. This proves the count. Summing over the finitely many $k$ at the fixed base costs only a constant, so outside $o_b(\sqrt h)$ indices every witness must exceed the pivots in (6) by more than $L$, simultaneously.

## 4. Realization of the exit tests

Choose the post-cut drift
$$
                   d'=d+1-D=P-Dh-(a_0+D-1).
$$
Apply [SuccessiveRows](SuccessiveRows.md) at $A=a_0+D-1$. Its width on the left exceeds $\rho P$ since $2-U-A/b=\omega+2/b$ and the subtracted error is $o(\omega)$. Its upper coefficient condition holds for the same reason. Its lower condition and the frequency of high phases follow from $A/b\ge5/6-o(1)$ by RaisedCoefficient and the binary-digit estimate used in [LinearRows, Section 1](LinearRows.md). Take $\epsilon_b<1/4$ small enough for the windows on the right. For every offset outside (1) use row zero when $x_i\le\epsilon_bP$ and row one otherwise. The excess over $P$ in (3) is $o(P)$. These offsets therefore meet at at most $\ell$ positions, determined by their corrected phases at drift $d'$.

For each tested $i$ this is part of one natural first exit. Use the map of drift $d-D$ up to $b^2B_i$, on all starts of the label below $d-D+D(2h+i+2)<2P$. Every such start reaches the child of width $B_i$ with prefix $D$, at offset below $2P$ by the previous step bound. Its local drift is $d$. The next child, with prefix $b$, has drift $d'$. The row meetings fit in it by their $O_b(P^2)$ position bound and $b^i\to\infty$. Thus the natural rank here is at most $\ell$ plus the number of distinct offsets (1) at this $i$ on the original domain $[0,2P)$.

If $r>\ell$ disjoint orbits existed at any fixed drift, every one of these natural ranks would be at least $r$ by [ExitCertificate](ExitCertificate.md), for all large $h$. Hence at least $r-\ell$ different intermediate exits are required at each index. All of them for $i>i_0$ come from distinct offsets at $B_{i_0}$ across all the indices, by determinism and the at-most-once property. This proves the stated necessary conditions. In particular if the number of initial offsets in (5) is $o_b(\sqrt h)$ even along an unbounded sequence, all permanent class counts on this label are at most $\ell$. The bound on those offsets has not been established.

The [integer checks](verify_critical_exits.py) compare the single global clock, the two translated pivots, the exit convention and the placement inside a larger natural domain. At the illustrative small orders the negative coordinate can leave its stated range. The script reports those stops separately and tests the identities only within range. Its sample coefficients need not be the actual upper threshold.
