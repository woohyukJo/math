# Height bounds for agreement at speed $b$

Put $D=b-1$, $F(x)=x+s_b(x)$, and use [FiniteHarmonic](FiniteHarmonic.md) on a nonzero stable cycle. In what follows, a bound **of fixed tower height** means a bound by some $E_j(b)$, where
$$
                 E_0(b)=b,\qquad E_{j+1}(b)=b^{E_j(b)}
$$
and $j$ is an absolute integer. A fixed finite number of additions, products, exponentiations and compositions of bounds of this kind again have fixed tower height. The proofs use this coarse scale only to compare two ranges of orders. All results are for sufficiently large $b$ and are uniform over the cycle. A fixed numerical margin or a fixed bound of this kind in an input may affect the choice of $j$.

Put $P=b^n$, $Q=P/b$, $R=Q/b$. As before $\beta=\Xi+\Lambda$, $K=\beta b/\log b$. Use
$$
                A=b+c,\qquad |c-a_0|\le 10K,\qquad
                S_n(y)=s_b(y\bmod P)+\lfloor y/P\rfloor .
$$
Thus $|c|\le b/5$ eventually. The phase at clock $t$ is $y-t+A-1$ modulo $D$ and is to double on our cycle. Stop at the first hit of $P$ in
$$
                 y'=y+S_n(y)+A-s_b(t),\qquad 0\le t<Q .
$$
Write $s=s_b$.

**Theorem.** The following assertions hold for every $n$ above a bound of fixed tower height.

* From any start at clock zero with $|y|\le b^{-22b}P$, the first hit is at $Q-\tau$, with excess $w$, with one fixed pair $(\tau,w)$ per deadline tag, and $\tau\ge1$. Both coordinates have bounds of fixed tower height.
* The same record applies from ordinary nonnegative inputs at clocks zero, one or two with heights at most $n^{12}$. Any nonnegative portion from that floor at any clock gives bounded first-hit data if it hits by the deadline.
* In the agreement test of [GridDescent, Section 1](../rivers/GridDescent.md) at a spatial step $V$ the allowance $[-C_b n,\theta V]$ works with $\theta=\beta/1000$ and any given $C_b$ of fixed tower height. Agreement is reached by the fourth short cell, for grid index at least five and coefficients in the indicated range.

We detail the time to force uniqueness since a descending sequence of finite sets by itself would give no bound on the last deletion.

## 1. Many collision orders in a fixed range

We use the following observation also at speed one. Suppose finite sets $\mathcal D_j$ of records at order $j$ are nested from some order $j_0$ on. Every member of $\mathcal D_{j+1}$ has the same data in $\mathcal D_j$ and is also a successor of some member of $\mathcal D_j$. The successor uses the deterministic signed rule of [ExactAttainment, (8)](ExactAttainment.md) with time order $j$, space order $j+v$, speed $b^v$ for $v=0,1$, and coefficient $a$ with $|a|\le2b$. It may be undefined. Use positive-lead hits $(\tau,w)$ or misses $[e]$ with the deadline tags there. Assume the starting order, number of records and all record coordinates from that order have bounds of fixed tower height.

Then above a bound of fixed tower height there is **at most one record per tag**. The statement allows empty lists and later deletions. To prove it fix an integer $M\ge 100b^3$ dominating $j_0$, the list size and all coordinates. For any two records on the original list with a common tag we exhibit $M+1$ different orders at which the transfers agree before the next target. If both records persist to the last such order, every one of these orders costs a strict drop, which is impossible.

For full details put $H=Dj$. On a hit the first deficit is $H-2-a-F(w)-s(\tau-1)$ and the following $\tau-1$ deficit updates are
$$
                 r'=F(r)-a-Dv-s(-1-i)
$$
on the corresponding negative clocks $i$. After a miss take $r(0)=e$. At clock one
$$
                    z_1=H+Dv+a-2-F(r(0)).
$$
See ExactAttainment, (9), or [SpeedBRecords, Sections 3–4](SpeedBRecords.md). Two equal leads give first deficits $H+c_i$ differing by a multiple of $D$, and two misses give such a pair at clock one. This uses the invertibility of doubling on the stable group. Equal arguments already agree. Otherwise their gap $g$ is positive, divisible by $D$, at most $M^3$. Set $q=(g+1+s(g-1))/D$. Take the smaller argument $U b^{q+1}+b^q-g$, choosing $U$ in the required residue modulo $D$ to give integral $j$. Here $b^q>g$ and $F$ is equal on the two arguments by complementation. Use $M+1$ consecutive choices in that progression above $M^{10}$.

For unequal leads or different kinds assign $\gamma=-\tau$ on a hit and $\gamma=1$ on a miss, ordering $\gamma_1<\gamma_2$. Choose $N$ a multiple of $2D$ and $U$ a positive multiple of $D$ with
$$
             U+\gamma_1 N\le-N/2,\qquad U+\gamma_2 N\ge N/2,\qquad
             U\le 2MN .
$$
The midpoint works for two hits. With a miss one may use $U=N/2$. Write $J$ for the repunit of length $N$ and take $H=J b^\lambda+U$. For $N\ge M^{20}$ and $b^\lambda>10M^3 N$ the positions at clock two are
$$
                    J b^\lambda+U+\gamma_iN+O(M^4\log N).
$$
Indeed the first hit deficit has low part $U+O(M^2)$, each remaining deficit update adds $N+O(M^2\log N)$ to that low part, and $z_1=-\tau N+O(M^4\log N)$ is negative. The next signed update yields the formula. A miss instead gives $z_1=H+O(M^2)$ and one ordinary update. The low corrections are independent of $\lambda$, since all the positive low parts added to the repunit fit below $b^\lambda$. In the midpoint case and with $U=N/2$ the initial low parts are positive by $U\ge N/2$.

The two positions are $J b^\lambda-f,J b^\lambda+l$ with $N/3\le f,l\le4MN$. Their phases give $D\mid f+l$. Set $\lambda=(2+F(f-1)+F(l))/D$. This is an integer, satisfies the required separation, and gives equality after applying $F$. The signed chart sizes $b^j,b^{j+v}$ exceed all clocks and offsets in these formulas. Choose
$$
               N=2D(M^{20})^i,\qquad 1\le i\le M+1 .
$$
The resulting $j$ are distinct since $b^{N-2}<j<b^{20MN}$. In both cases all collision orders are at most $b^{b^{M^{10}}}$ for large $M$. This proves the observation. If two records already agreed on the first equal-type update, any $M+1$ large orders in this bound work.

## 2. An upper allowance uniform in the order

Let $E=b^k$, $S=E/b$. For a nonnegative portion starting anywhere on $[0,S]$ the following peak bounds hold for all $k$ above a bound of fixed tower height:
$$
 \begin{array}{c|c}
       \text{entry at most}&\text{peak}\\ \hline
      \theta E & E+b^{-1/4}E\\
      b^{-1/4}E & E+\theta S\\
      \theta S & E+O(b^3 k).
 \end{array}                                                       \tag{1}
$$
Here and in local projections $F$ with ordinary digits suffices below the first target. The upper estimates after it also hold with a prefix adding one at the crossing.

For the first row, [FiniteSpeedB, Sections 1–2](FiniteSpeedB.md), with $Z=\log b$, gives the unrestricted upper bound $\theta+t/S+O((\log b)^{-7})$ in units $E$, using only its finite (4) and the first part of Section 2. Thus even after rounding down to a multiple of $S/b$ the first hit is after $(1-3\theta)S$. On each subsequent nonnegative portion above $E$ remove the level and that clock prefix. The new coefficient is at most $c+3b\theta+2$. Its distance $1-U'-a'/b$ in [FiniteHarmonic, Section 1](FiniteHarmonic.md) is at least $0.9\beta$ with $\eta=1/200$. Until an excess $b^{-1/4}E$ the further spatial prefix in the short-interval proof costs at most $b^{3/4}+1$. The same finite envelope there thus gives normalized gain at most
$$
                  2((\log b)^{150}/b)^{1/2}
                        +O((\log b)^{60}/b)< b^{-1/4}
$$
over one period, as in [UniformGrid, (4)](../rivers/UniformGrid.md). The time available after the removed clock is at most one period. This proves the first row.

In particular the allowance $\theta E$ is invariant at matched cuts. Apply the first row successively at clock mesh $S/b^3$ and position mesh $E/b^3$. The projection in SpeedBRecords, Section 2, works with entry $\le\theta E/b^3$. All crossings of a new pivot are $O(b(k+3))$. In the last mesh before a coarse cut $(jS/b,jS)$, $1\le j\le b$, the two maximal time digits leave upper coefficient at most $A+1-2D$ on the positive excess. The ceiling of [SpeedB, Section 1](SpeedB.md) gives peak $O(b^3 k)$ for that excess. The first hit of the whole target projects to the final coarse cell with the same lead and overshoot at order $k-1$, since the inherited positive excess or later crossing fits its allowance. The same applies at an interior target $jS$ and time $jS/b$ from the smaller floor or from a fresh crossing above the preceding pivot. Project down to one fixed starting order of fixed tower height. Hence all such leads and overshoots are bounded by a number $M$ of fixed tower height, increasing it to dominate the finite list size. There is no need yet for a uniqueness conclusion.

For the second row of (1) subtract $s' S$ in space with $s'=\lceil b^{3/4}\rceil$. Take the last nonnegative excess up to a proposed first hit of $E$. Its entry is zero or $O(b(k+3))$ since the initial height is at most that pivot. Up to the target its coefficient is $A+s'$. This still has $|c+s'-a_0|\le 11K$ and the first row and projection just proved apply with exactly the same margins. The interior target $(b-s')S$ thus cannot be reached before $(b-s')S/b-M$. Increase the height bound so that $M<S/b$. After a hit of $E$ remove $E$ from position and $(b-s'-1)S/b$ from time. The coefficient is at most $c+s'+2$ with
$$
               (1-U'-(c+s'+2)/b)/\omega'=1-o(1).
$$
Use the finite version of [SpeedEnvelope, (9)](SpeedEnvelope.md) established by the proof of FiniteHarmonic, Section 1, with $\nu=0.999$ in its final variant. Take distance $D_*=\min(\omega',1-U'-(c+s'+2)/b)$ and target $0.0005D_* S<\theta S$. The excluded time is $b^{0.999-o(1)}$ periods of length $S/b$, more than $s'+1$. For lower coefficients the same prefix bound uses this capped distance. This proves the second row.

For the third row apply the first row on the $b$ smaller matched cells, using $b^{-1/4}<\theta$. In the last cell the first row's time lower bound puts the hit within the last quarter of that cell. The two removed time digits have sum at least $D+\lfloor3b/4\rfloor$ and the excess coefficient is below $-\lceil D/2\rceil-3$. This gives the last row by SpeedB. All arguments have fixed tower bounds since the only new size conditions on $k$ compare a fixed polynomial or $M$ with a positive power of $b^k$.

## 3. Exact tables and the negative side

For the exact small starts use SpeedBRecords, Section 3. The simple targets are attained by their own clocks with no negative step by SpeedB, part 2. Its positive-lead argument uses $|c|\le b/5$ and sixteen groups of $2\lceil\log_2 b\rceil+2$ phases. These uniform statements apply also at the interior simple multiples. After a fall below a matched target the deficit on the final cell has reversed coefficient $-D-A$. From a floor $D(k-2)+O(b)$ its peak is at most $1.1D(k-2)$ using (6) of FiniteHarmonic, also by monotonicity for more negative coefficients. It recovers by the second clock at the next cell. The inherited or recovered excess fits $(k-1)^{12}$. Thus each record projects from the last cell, and its predecessor from the penultimate one. The initial rotations at each scale allow every deadline tag. The lists are nested and have predecessors with signed orders differing by one, exactly as in SpeedBRecords. The observation of Section 1 now makes them singletons per tag at all orders above a fixed tower bound.

For clarity we specify the allowance on the signed side. Use the proof of [FiniteClasses, Section 1](../rivers/FiniteClasses.md) with the choice $m_0=20b$ of [QuantitativeImages, Section 1](QuantitativeImages.md). The coefficient $A$ here obeys every inequality used there, since $0.8b\le A\le1.2b$ and the lower ordinary coefficient $A-1$ exceeds $\lceil b/2\rceil+8$. The new upper allowance is (1). We give the uniformity checks in the delay argument.

* Start with shift $U_0=Q/b^{m_0+3}$ as in [BoostedShift](BoostedShift.md), larger than the absolute input bound. From a negative input add $U_0$ to position until recovery, giving ordinary lower coefficient $A+D(n-\log_b U_0)-1$. SpeedB forces recovery by $U_0/b+1$. A fresh fall has the reverse bound through $U_0$ from its floor $D\log_b U_0+O(b)$ by FiniteHarmonic, (6), and at most two further clocks restore a nonnegative input. On a clock shifted by $U$ the ordinary barrier of BoostedShift, (4), gives lag at most $20bn$ from $b(t-U)$, including a repair of order at most $n$. Indeed such a repair has depth at most $3Dn$ below its level and lasts at most six clocks past that level's deadline.
* Shorten by factors of $b$ down to the least power $U_*\ge b^5 n$. For a change at $I=b^{m_0}(U_0+\cdots+U)$, let $p=\log_b U$. Use $Y=b(I-U)$ as in QuantitativeImages. By the shifted barrier the deficit at $I$ is bounded by $O(b^2)$ if $Y$ has not been attained in $[I-U,I]$. Indeed a repair in progress must have been started within this interval since $U>b^5 n$, and its watched level is in $[Y-6b,Y)$. If $Y$ has been attained, the reverse coefficient at a fall is $-(A-1)-D$ on the shifted clock. The initial deficit is at most $Dp+O(b)$, since a falling input is within $O(bn)<bU$ of $Y$. Bound the deficit by $1.1Dp$ using FiniteHarmonic, (6). This applies throughout since $\log_b U_*\ge b^{b^2}$ upon increasing the fixed tower bound. Thus at $I+i$ for $0\le i\le2$ the target $Y$ is reached or already exceeded.
* Above $Y$ the exact coefficient through the next $U/b$ clocks is $A+Dm_0-1\ge10b^2$. The speed-$b^2$ checkpoint estimate of QuantitativeImages forces $bI$ by $I+U/b$. The proof uses only a first loss at order at least $10b$ and the ceiling $3Dk$ at a loss of order $k$, with return within six further steps of the corresponding deadline. After a fall below $bI$ the reversed coefficient in BoostedShift, (5), is $1-A-D(m_0+2)$. Use monotonicity of the unrestricted reverse envelope to replace it by $-b$ from above. The floor $Dp+O(b)$ thus gives at most $1.1Dp$, so recovery is again by two further clocks. All changes occur before $Q/2$. This gives $y(t)\ge bt-b^9 n$ on the last half while the hit is pending.
* At the penultimate coarse cell start $I=(b-2)Q/b$, the deficit below $bI$ is therefore at most $b^9 n$. Use the fixed shift $b^{11}$ in the last wait of FiniteClasses. There is recovery by that shift and at most two extra clocks, since the decrement of a negative deficit is at least $D(n-1)/2$ there. At the next cut $I'=(b-1)Q/b$ the deficit is again at most $1.1D(n-2)$ or the target has been reached. Indeed a prior hit allows the reversed argument. Without it, any repair still in progress on the shifted clock watches a level in $[b(I'-b^{11})-6b,bI')$, of order at most 13. The barrier then gives $O(b^{12})$ deficit. Recovery at $I'$ permits the last ordinary table. No hit of $P$ could have preceded this last cell by the fine-mesh cap applied to each fresh nonnegative portion.

This proves the first two assertions. For the third use the spatial prefix translation at $-jV$ of GridDescent. At a polynomial signed entrance the first assertion applies. For a larger positive displacement with bound $\theta V$, the successive rows of (1) reduce the positive excesses at three cuts to $O(b^3 n)$. The negative sides have the stated recoveries after attainment by the speed-$b$ lower bound. Thus the fourth cell gives the unique record, and the first target $jV$ has not yet intervened. All negative entries of size $C_b n$ are covered as soon as $C_b n<b^{-22b}V$. These are still conditions of fixed tower height. $\square$

The [finite checks](verify_finite_fast_agreement.py) test the separated collision orders, both signed transitions, the cap arithmetic and the clock changes. The bounds measure dependence on the base and are not computational recommendations.
