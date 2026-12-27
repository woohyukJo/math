# A count for repeated comparisons at one fixed coefficient

Use the nondegeneracy hypothesis and notation of [HarmonicRuns](HarmonicRuns.md), with $D=b-1$, $s=s_b$, $C$ the raised coefficient and $\ell$ the length of a nonzero physical label. Take the full cycle of its negative stable lifts. Write
$$
       L=\log b,\quad K=(\Xi+\Lambda)b/L,\qquad
                  B=b^n,\quad R=B/b,\quad H=Dn .
$$
Fix $0<\eta<1/4$. Use integer indices and coefficients in the range
$$
                       \eta K\le j\le(1-\eta)K,\qquad a=C+j .        \tag{1}
$$
Constants may depend on $\eta$ and the fixed lower bound on the cycle moment. The base is sufficiently large and then the order $n$ sufficiently large at that base.

From an integer $z$ with $z+a-1$ in the negative stable cycle run
$$
       y(0)=z,\qquad y(t+1)=y(t)+S_n(y(t))+a-s(t),\qquad
                 S_n(y)=s(y\bmod B)+\lfloor y/B\rfloor
$$
through clock $B$ and define
$$
                          G_j(z)=y(B)-B .                            \tag{2}
$$
There is **no hold** at a crossing of $B$. The same formula and coefficient are used on the next iteration of $G_j$. The phase advances by $2^B$ and stays in the same minimal rotation orbit.

**Theorem.** Fix an initial allowance
$$
                           -3H/2\le z\le B+D_0 n
$$
with $D_0$ any fixed constant at this base. There are a constant $D_b$ at fixed base and a fixed $M>0$ independent of the base such that the following holds. Let $\mathcal E_n$ be the set of **distinct pairs** $(j,w)$ for which some allowed $z$ and some $d\ge b/3$ give
$$
                         w=G_j^d(z),\qquad MKR\le w<B-D_b n.
$$
Then
$$
             \boxed{\qquad
              \limsup_{T\to\infty}\frac1T\sum_{n\le T}|\mathcal E_n|
                             \ll \frac{\ell}{L} .\qquad}             \tag{3}
$$
The count already takes a union over all lengths and all coefficients in (1). It holds also on one minimal orbit of size $u$ with $u$ in place of $\ell$. In particular, for a sequence with $\ell=o(\log b)$ the lower density of orders with no such exception tends to one. A version for actual first exits is in [HarmonicGrid](HarmonicGrid.md).

We prove that an arrival in the exceptional range requires a long string of **different** intermediate states at the same coefficient. To add over the coefficients we then use the common coordinate of [NormalizedRuns](NormalizedRuns.md), with the change required by not holding the clock.

## 1. The ends of the state interval

Use
$$
               l_0=\eta K R/4,\qquad l_1=M K R .
$$
For large bases $l_0<l_1<B/4$. We claim, uniformly over (1), the following properties.

1. After one step the state is in $[-3H/2,B+D_b n]$, and this range is preserved. A state at most $l_0$ maps into $[-3H/2,O_b(n)]$ and stays there.
2. A state at least $l_1$ maps above $l_1$ and is in $[B-D_b n,B+D_b n]$ within three steps. That last interval is invariant.

We may take $D_b$ larger than $D_0$. To see the first lower bound, apply the simple-target estimate of [FasterMargin](../comparison/FasterMargin.md) at $a\ge C$ with the count initialization of [RaisedCoefficient, Section 2](RaisedCoefficient.md). From a negative input of magnitude at most $3H/2$, the signed step at clock zero or one recovers a nonnegative input by clock two. Any early sign change before the count becomes nonnegative is also recovered, since it has bounded depth. Indeed the signed gain on the indicated negative inputs is at least $H-O_b(1+\log n)$. Thus $B$ is attained by clock $B$, if not attained already. A fresh fall below $B$ enters at deficit at most $H+O_b(1)$. Continued deficits $r=B-1-y$ obey
$$
                          r'=F(r)-a-s(B-1-t)
$$
while below $B$ and above zero. The [reverse estimate](../comparison/AnyStride.md) keeps the deficit at most $H+o_n(n)$ at the fixed base and verifies the chart.

For the upper end subtract $B$ in position on any portion above it. Up to the first crossing of $2B$ the excess $w$ has coefficient $a+1$. In fact on $-B\le w<2B$ the digit identity is $S_n(B+w)=1+S_n(w)$. The original excess can be as large as $D_b n$ and fresh ones are $O_b(n)$. [HarmonicBound, Section 3](../comparison/HarmonicBound.md) at scale $B$ shows that crossing $2B$ is impossible before the last $3R$ clocks for large $n$. The normalized parameter is at most $1-\eta/2$ for large bases. Indeed the last nonnegative portion above $B$ begins at a vanishing fraction of $B$, and the proof there gives $(b-2)R-o_n(B)$ as lower time bound at fixed base. On the last three intervals of $R$ clocks the coefficient for any nonnegative excess over $2B$ is at most $a+2-(b-3)$ by removing the leading time digit. The invariant ceiling of [SpeedB, Section 1](../comparison/SpeedB.md) gives peak $O_b(n)$ from fresh crossings, also across the three intervals. This bound is independent of the initial constant $D_b$ after increasing the height cutoff. This argument by first crossing stays below $3B$. Choose $D_b$ to dominate this bound and the later fixed multiples of $n$ used below. For $z\le l_0$, the same proof at the first crossing of $B$, with scaled parameter at most $1-\eta/2$, gives $G_j(z)\le O_b(n)$. A possible initial negative part merely delays the nonnegative portion.

At the top endpoint, $z\ge B-D_b n$ gives $w(0)=z-B\ge-D_b n$. We verify stability of this larger negative allowance explicitly. A negative input recovers by a bounded clock depending on $D_b$. To avoid invoking the simple-level result at a potentially large starting clock, take the first power $U$ of $b$ larger than that recovery bound plus ten. At $U$ or within two further clocks the excess is nonnegative, since any intervening fresh negative entry before these clocks has bounded deficit. On the clock shifted by $U$, subadditivity gives lower coefficient $a$ with the same phase. A simple target $B-U$ is not needed. Instead use the aligned waiting argument of [PhaseBridgeDelay, Sections 3–4](PhaseBridgeDelay.md) with the fixed shift $U$. Its unit comparison is at $a\ge C$ and every boosted comparison gains a nonnegative multiple of $D$. The signed order at any negative input is at least the order of the fixed mesh. With the mesh chosen sufficiently large, those sections give attainment of $B-O_b(1)$ by clock $B$ in the excess coordinate. If $B$ was already reached earlier, use its attainment. After a fall from the attained level $B$ in these coordinates the reverse estimate again gives deficit at most $H+o_n(n)$. If attained only within a fixed distance and never hit, the reverse estimate from that fixed floor gives a bounded deficit. This gives $G_j(z)\ge B-D_b n$ after choosing $D_b>2D$. In the fixed-shift argument a larger choice of $U$ affects the height cutoff and the bounded miss, not the coefficient $2D$ of the linear bound.

## 2. Entering the upper interval

Put $v=\lfloor\eta K/8\rfloor$. Choose $M$ large enough that $\Phi(M)<\eta/20$ for [HarmonicPassage](../comparison/HarmonicPassage.md). From any $l_1\le z<B$, the first hit of $B$ occurs by $vR$. Indeed for a larger than bounded normalized height subtract the position pivot $(\lfloor MK\rfloor-1)R$. Its excess starts at least at $R$ and has the shifted coefficient up to the desired hit. Apply (7) there as in its Section 3, with the auxiliary slack sufficiently small. A start already at or above $B$ needs no initial hit.

In the excess $w=y-B$, the deficit at clock $vR$ is at most $H+o_n(n)$ when present by Section 1. Unless $2B$ has been reached, the remaining comparison after removing the clock prefix $vR$ has lower coefficient $a+1-v\ge C$ with the correct phase. With the same short recovery it reaches $(b-v)R$ in the excess by clock $B$. Any fall below that level leaves deficit at most $H+o_n(n)$ by complementation on the shifted time and space interval, as in [LowerTerminal, Section 1](../comparison/LowerTerminal.md). We conclude
$$
                         G_j(z)\ge B-vR-3H/2.                       \tag{4}
$$
If $2B$ is reached at any point, a fresh fall and the reverse upper estimate relative to $2B$ give $G_j(z)\ge B-3H/2$ directly. The two prefixes there differ by one in weight, so the reverse coefficient is $-a-1$.

On the next step of $G_j$, for an input as in (4) below $B$, translate its negative excess $w$ by $(v+1)R$. Until reaching zero this gives an ordinary rule at coefficient $a+D-v$ by complementation in the last $n-1$ digits. Thus [SpeedB, part 2](../comparison/SpeedB.md) gives the return by $(v+1)R/b<R$ without a lower exit. The coefficient lies in its stated window since $a/b=-\Lambda+o(1)$ and $v=o(b)$. Applying the rest of the preceding paragraph at clock $R$ gives the stronger lower bound
$$
                              B-R-3H/2 .                             \tag{5}
$$

For a third step from (5), first reach the level $B-R$ by clock two if below it. Indeed the deficit is at most $3H/2$ at a pivot of order $n-1$, and the clock is bounded. The coefficient above $B-R$ until reaching $B$ is $a+D$, so SpeedB gives this hit by $R/b$. In the new excess $w=y-B$ use the delay shortening of [PhaseBridgeDelay, Section 4](PhaseBridgeDelay.md) with initial shift $R/b=B/b^2$. Its ordinary coefficient is $a+1$ and the shifted coefficient is at least $a$. The nonnegative-count argument of RaisedCoefficient applies at $a$, while $a+D$ gives the boosted passage by the required clock. On negative inputs this excess uses the ordinary signed order $n$ instead of the physical boost, which suffices in each recovery by complementation. Thus $w$ attains $B-O_b(1)$ by its deadline or hits $B$ earlier. The last reverse estimate of Section 1 proves the claimed entry to the invariant interval. These lower bounds keep all three outputs above $l_1$.

## 3. Intermediate transitions

Suppose both $z$ and $w=G_j(z)$ lie in $(l_0,l_1)$. Let $\mathcal P_r$ be the minimal orbit at the beginning of this comparison. Put
$$
             c=c_r,\quad v_r=C-c,\quad k_r=\min(2,v_r),
                       \qquad q=j+1+v_r .
$$
Write $T$ for the first clock with $y(T)\ge B$. Then
$$
                       (q-k_r)R<T<qR .                              \tag{6}
$$
In particular $v_r>0$. The initial position stays positive to the crossing, because before it the complement below $B$ has the reverse bound of Section 1 from a floor at most $B-l_0$, a fixed fraction away from $B$ at the given base. A previous crossing of $2B$ is impossible by Section 2.

For the lower inequality, $T\le(j+1)R$ is excluded by the argument of (4) at that clock since $a+1-(j+1)=C$. If $v_r>2$, a hit by clock $(q-2)R$ gives a signed start at $c+2$ after removing $B$ in position and $(q-2)R$ in time. Its deficit if present is at most $H+o_n(n)$. By [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) and [FiniteTracking](../comparison/FiniteTracking.md), the remaining target $(b-q+2)R$ is attained by its clock or missed by a bounded amount. Indeed $d_r\le c_r$ in that test. The phase parameter is still in $\mathcal P_r$, since all removed clock prefixes are multiples of $R$. A fall leaves a deficit at most $O_b(n)$ by the reverse estimate. As $q=o(b)$ this contradicts $w<l_1$.

For the upper inequality if $T\ge qR$, use the last nonnegative portion of $y-B$ ending at the output. It starts at $O_b(n)$ and, after subtracting $qR$ in time, has ordinary coefficient $c$. By [FirstUnitCoefficient, (2)](../comparison/FirstUnitCoefficient.md) the output would be at most $(1+3\Delta)R+O_b(n)$ or equal to $(b-q)R+O_b(n)$. Both alternatives contradict $l_0<w<l_1$. This proves (6). In this calculation no extra doubling is inserted at $T$. The unit increase in $q$ comes from the spatial prefix $B$.

## 4. One count over the coefficient range

Let $\mathcal V_n$ consist of pairs $(j,w)$ for which there is a triple $z,w,G_j(w)$ in $(l_0,l_1)$ with $G_j(z)=w$. We prove
$$
                        \langle |\mathcal V|\rangle\ll K\ell ,      \tag{7}
$$
where brackets denote upper averages over $n$ at fixed base.

First assign the integer
$$
                              Z=w+jR .
$$
A fixed $Z$ occurs at at most three indices. Indeed suppose there are occurrences at $j$ and $j+l$ with $l\ge3$. On the next comparison the two initial positions are $w,w-lR$ and the two coefficients are $a,a+l$. The phases agree since $R\equiv1\bmod D$. Thus (6) uses the same $r$ with clock parameters $q,q+l$. Both paths stay positive through the first hit on the first path. Until this hit the second state is exactly $lR$ lower, since removing $lR$ from two such inputs in $[0,B)$ removes $l$ from the digit sum. At clock $qR$ the second has retained at least $(b-l-1)R+2b$ by [AnyStride](../comparison/AnyStride.md) on the complement, since it attained $B-lR$ or more and $b$ was fixed first. Above this lower pivot on the next clock interval of length $R$, its coefficient is
$$
                       a+l+b-l-1-q=c+D-1 .
$$
SpeedB, part 1, gives a hit of $B$ within $(l+1)R/b+1<R$ further clocks. This contradicts (6) since $k_r\le2$.

Next count the possible $Z$ on each minimal orbit. Remove $(q-k_r)R$ in time and $B$ in position on the last nonnegative portion of $y-B$. Its coefficient is now $c+k_r$, its entry is at most $O_b(n)$ and its horizon is $dR$, $d=b-q+k_r$. The terminal deficit $D'=dR-1-w$ determines $Z$ since
$$
                         Z=(b-1-v_r+k_r)R-1-D' .
$$
No earlier attainment of $dR$ is possible on this portion since a loss of a fixed fraction is excluded by complementation. These data satisfy the hypotheses of the **union** count of [NormalizedRuns, Section 2](NormalizedRuns.md) with $B,R$ in place of its $P,Q$. We spell out the constants that change.

Put $J=\lfloor b\omega/100\rfloor$, $W'=\lfloor J/20\rfloor$ and use the two losses $Z_{1,n-1}(r),Z_{2,n-1}(r)$ in that note. The range of horizons has width $O(K)$, $l_0/R\gg_\eta K$, $K=o(W')$ and $\Delta=o(K)$. At the first layer the first low cut cannot occur before a fixed positive multiple of $K$ by the small-or-continuing alternative at $c$. The possible relative deficits therefore cost $O((b/K)Z_{1,n-1}(r))$. At the second layer a first low cut before a sufficiently small multiple of $K$ reduces to the same first-layer argument with terminal lower bound $l_0/2$ and the larger entry allowance $JR/b$. Otherwise its terminating component has longest chain length $s\gg_\eta K$. The number of remaining lengths over **all** the horizons at that component is at most $\min(b,s+O(K))$, bounded by a constant times $(b/W')\min(s-1,W')$. This gives $O((b/W')Z_{2,n-1}(r))$ more relative deficits. These arguments are for fixed $k_r$ and omit unavailable layers.

For an orbit of size $u$, [LogarithmicCount, (3)](LogarithmicCount.md) gives upper mean bounds $u$ and $O(bu/(L\omega))$ on those losses. Here $\omega$ is bounded below by the moment assumption by [SpeedEnvelope, Section 2](../comparison/SpeedEnvelope.md), and $K\asymp b/L$. Thus the upper mean of the number of pairs on the orbit is $O((L+K)u)=O(Ku)$. Summing proves (7).

## 5. Long trajectories at a fixed index

Choose one trajectory per $(j,w)\in\mathcal E_n$. It cannot visit the lower invariant interval. Its first visit at or above $l_1$ occurs at most two steps before its end, by Section 2 and invariance. Before this visit there are at least $b/3-2$ steps with inputs in $(l_0,l_1)$. All those inputs at this index are different. A repeated input would give a cycle below $l_1$ and no visit to it. Discard the first and last inputs, keeping at least $b/4$ pairs of $\mathcal V_n$ from that trajectory for all sufficiently large $b$.

If two trajectories share such a pair, their first visit at or above $l_1$ is at exactly the same state by determinism. Thus at most three distinct endpoints counted in $\mathcal E_n$ can use any such pair, including the two subsequent steps. Consequently
$$
                      (b/4)|\mathcal E_n|\le3|\mathcal V_n| .
$$
This gives (3), separately on each minimal orbit as well. $\square$

The [finite checks](verify_repeated_cells.py) use unheld clocks throughout. They include the higher pivot, both signs of the cell coordinate, the common index and the union bound for terminal vertices.
