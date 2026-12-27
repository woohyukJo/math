# A finite sum for the exceptional repeated cells

Use [FiniteLayers](../comparison/FiniteLayers.md) and the convention of [FiniteFastAgreement](../comparison/FiniteFastAgreement.md) for bounds of fixed tower height. Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and use a nonzero stable cycle $\mathcal P$ of length $\ell$. Keep $C,c_-,G=C-c_-,K=\beta b/\log b$, $\beta=\Xi+\Lambda$, $J=\lfloor b\beta/200\rfloor$ and $W=\lfloor J/20\rfloor$. In particular $G=o(K)$, $K=o(W)$ and $\beta\gg(\log b)^{-2}$.

Fix $0<\eta<1/100$. In [RepeatedCells](RepeatedCells.md) take
$$
 \begin{gathered}
 B=b^n,\qquad V=B/b,\qquad H=Dn,\qquad
              \eta K\le j\le(1-\eta)K,\quad a=C+j,\\
 y(0)=z,\qquad y(t+1)=y(t)+S_n(y(t))+a-s(t),\qquad
                         G_j(z)=y(B)-B,\\
 S_n(y)=\lfloor y/B\rfloor+s(y\bmod B),\qquad z+a-1\bmod D\in\mathcal P .
 \end{gathered}                                                    \tag{1}
$$
There is no held clock. In each iteration use the same $j$ and order. Let $M$ be a sufficiently large fixed constant depending on $\eta$. For a sufficiently large $D_b$ of fixed tower height, let $\mathcal E_n$ be the set of distinct pairs $(j,w)$ for which
$$
          w=G_j^l(z),\quad l\ge b/3,\qquad
            MKV\le w<B-D_b n,\qquad -3H/2\le z\le B+D_b n.         \tag{2}
$$
Any prescribed increase of $D_b$ bounded by a tower of fixed height is allowed, on raising the order cutoff. As in (1), apply the phase condition to the starting point.

**Theorem.** There is an $n_0$ of fixed tower height, and a set $\mathcal B$ of at most $\ell$ orders above this cutoff, such that for every integer $T\ge n_0$,
$$
          \sum_{\substack{n_0\le n\le T\\n\notin\mathcal B}}
                     |\mathcal E_n|
               \ll_\eta T\ell/\beta^2 + C_*                         \tag{3}
$$
with $C_*$ also of fixed tower height. The locations of the excluded orders need not be bounded. This finite sum is weaker in the coefficient of $T$ than the limiting result in [UniformGrid](UniformGrid.md). Its use will be at a finite choice of order.

## 1. Estimates at the two ends

Put $l_0=\eta K V/4$, $l_1=MKV$. Above a bound of fixed tower height the following properties hold, including at the excluded orders.

1. The starting range of (2) is invariant under $G_j$. Its part $z\le l_0$ maps into $[-3H/2,O(b^3 n)]$ and stays below $l_0$.
2. Its part $z\ge l_1$ maps above $l_1$ and enters $[B-D_b n,B+D_b n]$ within three applications. That last interval is invariant.

These are the estimates of RepeatedCells, Sections 1–2. We give the height details. By [FiniteHarmonic, (2)](../comparison/FiniteHarmonic.md), on the excess over $B$ the coefficient $a+1$ from a polynomial entry cannot give an attainment of $B$ until the last two $V$ cells. A subsequent excess has coefficient at most $a+2-(b-2)$ by removing the clock prefix. This is below $-\lceil D/2\rceil-3$, so the ceiling of [SpeedB, Section 1](../comparison/SpeedB.md) gives $O(b^3 n)$. The same argument on the original comparison from $z\le l_0$ uses the clock lower bound $(b-2-\lfloor\eta K/4\rfloor)V$. The coefficient after the first hit and prefix removal is again below that ceiling. This also bounds crossings from negative entries, since a fresh positive entry has size $O(b(n+1))$. The polynomial entry allowed above includes $D_b n$ on increasing $n_0$.

For the other direction use [RaisedCoefficient, Section 2](RaisedCoefficient.md) at $a$ and on removing prefixes at coefficients at least $C$ differing from it by $O_\eta(K)$. Its lower estimate applies because the cost is no greater than at $C$ and still has absolute value less than $b/5$. The nonnegative-count initialization takes at most $\lceil\log_2 D\rceil+3$ steps. The first negative input from a short early loss has bounded magnitude and the signed gain there is $H-O_b(1)$. An original deficit at most $3H/2$ returns to the nonnegative side within two steps with the same short initialization. This proves attainment of $B$ by its deadline. At a later fall below $B$ the reversed coefficient is $-a$, and the entry deficit is at most $H+2b$. Estimate (6) of FiniteHarmonic bounds it by $1.2H$. In particular the stated lower bound for the range holds. The same proof at $2B$ uses coefficient $-a-1$ and gives the upper-end interval after any attainment of $2B$.

Let $v=\lfloor\eta K/8\rfloor$. For $z\ge l_1$ the first hit of $B$ is by $vV$. For $z<B$ subtract the position pivot $(\lfloor MK\rfloor-1)V$ up to the hit. The excess starts at least at $V$, and the finite faster schedule of [HarmonicPassage, Section 2](../comparison/HarmonicPassage.md) with the parameters of [UniformHarmonic, Section 2](../comparison/UniformHarmonic.md) gives the hit within $vV$ on choosing $\Phi(M)<\eta/20$. Only the target up to the original $B$ is needed, so the shifted equation holds until that target. At $vV$ the deficit below $B$ if present is within $1.2H$, by the reverse bound applied also to a partial interval. Remove this clock prefix and $B$ in position. The new coefficient $a+1-v$ is at least $C$. The simple target $(b-v)V$ in the new coordinates is reached by its deadline, unless the old endpoint level $2B$ is reached first. On a fall after the shifted hit, the reverse argument at the one-digit multiple gives loss at most $3H/2$ by the deadline. Thus
$$
                         G_j(z)\ge B-vV-3H/2 .
$$
All the chart bounds here use at most the preceding explicit reverse estimates and the first-crossing argument of RepeatedCells.

On the next application reach $B$ before $V$: if below $B$, translate the position by the pivot $B-(v+1)V$. The coefficient $a+D-v$ gives the simple target $(v+1)V$ by clock $(v+1)V/b$ by SpeedB, part 2. The same remaining argument at $V$ gives the better bound $B-V-3H/2$. On the third application, or from any input at least $B-V-3H/2$, first reach $B-V$ by clock two if below. The coefficient above it is $a+D$, so $B$ is reached by $V/b$. Now on the excess above $B$ use [PhaseBridgeDelay, Sections 3–4](PhaseBridgeDelay.md) with initial shift $V/b$, ordinary coefficient $a+1$ and shifted coefficient $a$. This gives $B-O_b(1)$ by the end in that excess, or an earlier hit. For the latter case use the reverse bound just proved.

Here the cutoff and constant in the last delay estimate have fixed tower height. In detail, stop the shrinking shifts at $S=b^{\lceil b^{b^2}\rceil+20}$. The watched order $k$ is at least $\log_b S$, so the floor $Dk+2b$ gives deficit at most $5Dk/4$ by FiniteHarmonic, (6). Recovery takes one or two clocks using the digit bound at that floor. For each power $U$ being used as shift, at aligned time $t$ on the shifted clock the coefficient is $a+D\nu_b(t/U+1)$ on the next $U$ inputs. Without a boost use the simple target at $a$, and with a boost use the speed-$b$ estimate at $a+D$ as in PhaseBridgeDelay. In particular at a shift change the boost reaches the next level within $U/b$ clocks. The initial signed recovery only needs the ordinary signed digit on negative inputs. No physical extra boost is needed. The final deficit bound is $S+5D\log_b S/4+1$. One can take $D_b\ge 10S+b^{10}$ and require $D_b n<V/2$. Thus the high interval in property 2 is also invariant.

## 2. The window for an intermediate passage

Let $\mathcal B$ consist of the orders $n$ for which $n-1$ is a deletion order in Section 2 of FiniteLayers on some minimal orbit. Thus $|\mathcal B|\le\ell$. In the rest of this proof take $n\notin\mathcal B$. Suppose $z,w=G_j(z)$ are both in $(l_0,l_1)$ and let $T'$ be the first clock reaching $B$. Use the orbit $r$ at the beginning of (1), put $d=d_r$ and set
$$
                  v_r=C-d,\qquad k_r=\min(2,v_r),\qquad q=j+1+v_r .
$$
Then
$$
                             (q-k_r)V<T'<qV .                       \tag{4}
$$
Indeed an earlier hit by $(q-k_r)V$ allows removal of time $(q-k_r)V$ and position $B$. The signed coefficient becomes $d+k_r$. If $v_r\le2$ this is $C$, so use the early lower estimate above. Otherwise use [FiniteTracking](../comparison/FiniteTracking.md) with the finite witness for $d$. It applies to the $1.2H$ deficit allowance with the true phase. The shifted simple target $(b-q+k_r)V$ is attained by its clock or missed by a bounded amount. Both alternatives give $w>l_1$, using the reverse bound after a hit.

For the height dependence in this use of FiniteTracking, its mesh is $S'=b^{i-1}$ for $k\le i\le 2k$ in the notation of FiniteLayers. Its wait estimate is uniform over all levels of order at least $i-1$ by its Section 2. Recovery and the finite witness fit in the groups of at most $b$ mesh cells there, for all such orders. At the last level a distance at most $bS'$ plus its last wait allowance applies, of fixed tower height. To retain a near hit up to the deadline one may complement the shifted one-digit target, using the coarse estimate preceding (6) in FiniteHarmonic on that fixed floor. The result is still a fixed tower bound. These are the only final-clock estimates needed here.

If $T'\ge qV$, the terminal nonnegative portion of the excess starts at the hit or later at polynomial height. After dropping $qV$ from the clock it uses coefficient $d$. At this nondeletion order the alternative of FiniteLayers gives height at most $(3G+6)V$ or $(b-q)V+O_b(n)$, excluding $w$. If there is no hit, the endpoint is not positive. Throughout the calculation the depth before the first hit stays positive by the complementary estimate from Section 1 of FiniteLayers, since its loss bound $B/b^2+b^{O(b)}(n+1)$ is smaller than $l_0$. A previous hit of $2B$ is already excluded. This proves (4) and forces $k_r>0$.

## 3. Counting over the whole interval of $j$

Use triples $z,w,G_j(w)$ all in $(l_0,l_1)$ with $w=G_j(z)$. Write $\mathcal U_n$ for the set of pairs $(j,w)$ so obtained. One value
$$
                              Z=w+jV
$$
occurs at most three times. This is the argument of RepeatedCells, Section 4, with (4). To check the constants, two occurrences at $j,j+l$ have the same phase $Z+C-1\bmod D$ and start their next steps $lV$ apart, the second lower. The digit change cancels this displacement until the first hit on the first path. If $l\ge3$, the second path has then reached at least $B-lV$ and retains more than $(b-l-1)V+2b$ by $qV$, unless it has hit. For this retention use the reverse estimate below $B$ from floor $lV$ enlarged by $O(bn)$, rounding up at mesh $V/b^2$ as in FiniteLayers, Section 1. The error is less than $V/2$. At the indicated pivot and $qV$ the coefficient is $d+D-1$, giving the remaining hit within $(l+1)V/b+1<V$ by SpeedB, part 1. This contradicts (4).

For each $w$ remove $(q-k_r)V$ from time and $B$ from position on the final nonnegative portion. Its entry is $O(b(n+1))$ and the rule is exact at $d+k_r$ up to the terminal time $lV$, $l=b-q+k_r$. No attainment of $lV$ could precede this endpoint since a fall of even $B/10$ is impossible. The relative deficit $D'=lV-1-w$ determines $Z=(b-1-v_r+k_r)V-1-D'$ on this orbit.

Use the two losses of FiniteLayers at order $n-1$. Over this whole interval of horizons the number of possible deficits is
$$
                     \ll_\eta (b/K) Z_{1,n-1}+(b/W) Z_{2,n-1}.      \tag{5}
$$
Here is the finite count. At the first layer the first low cut cannot occur in the first $\eta K/16$ cells from index three. Otherwise the translated endpoint at coefficient $d$ would be below $l_0$ or near $(l-1)V$. This uses the nondeletion condition. A low cut must occur before the end since $w<l_1=o(B)$. Each contributing component costs $\gg_\eta K$ and has at most $b$ remaining lengths. The same argument with half the endpoint margin and half this first-cut exclusion works for the larger allowed initial height $JV/b$. At the second layer a first low cut before $\eta K/16$ reduces to precisely this first-layer case. The restored relative deficit adds just one $V$, independently of the low index. Otherwise the terminating component has longest chain length $l'\gg_\eta K$. Its remaining lengths over all horizons range over at most $\min(b,l'+O(K))$ integers, since the horizon range has length $O(K)$. This is $O_\eta((b/W)\min(l'-1,W))$, proving (5). As in [NormalizedRuns, Section 2](NormalizedRuns.md), the last high record and remaining length determine the relative data. For the second layer one may start testing from index two using its polynomial entry. At either layer the extra constant number of initial cells has no effect on these estimates.

Sum (5) with the threefold bound over the orbits and through the indicated finite orders. By (4) of FiniteLayers the resulting bound is
$$
     \sum_{n\le T,\ n\notin\mathcal B}|\mathcal U_n|
       \ll_\eta T\ell\big(b/K+b(b/J)^2\big)+C_*
       \ll_\eta T b\ell/\beta^2+C_* ,
$$
where the sum starts at a common $n_0$ of fixed tower height. Lastly, property 2 of Section 1 implies that each distinct endpoint in (2) requires at least $b/4$ different intermediate triples. Follow a realizing trajectory to its first entrance above or at $l_1$. This is within two steps of its end, and no earlier state can repeat or be $\le l_0$. Discard the first and last states. Any one pair $(j,w)$ counted at a middle step determines that first upper entrance and leaves at most three choices of endpoint. Thus $(b/4)|\mathcal E_n|\le3|\mathcal U_n|$, giving (3). $\square$

The [checks](verify_finite_repeated.py) cover the relative deficits, short terminating components, the phase at a translated cut, and summation with excluded orders. The bound in (3) is for orders up to a chosen finite $T$, with no need to know where the last excluded order occurs.
