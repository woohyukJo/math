# A single early record per tag at speed $b$

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and let $\mathcal P$ be a full stable nonzero doubling cycle modulo $D$. Use $a_0,C$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md) and fix an integer
$$
                     a_0\le c\le C,\qquad A=b+c.
$$
Write $S=b^h$. On nonnegative inputs consider
$$
           x(i+1)\le F(x(i))+A-s(i),\qquad
           x(i)-i+A-1\equiv 2^i p\pmod D,\qquad p\in\mathcal P . \tag{1}
$$
Call the equality case exact. A first hit $x(S-\tau)=bS+w$ by clock $S$ has record $(\tau,w)$ and deadline tag $2^S p$.

**Theorem.** For all sufficiently large $b$ and all sufficiently large $h$ at this base the following hold.

1. For (1) from any clock in $[0,S]$ and height at most $\epsilon_b bS$, every first hit by the deadline has $\tau,w=O_b(1)$, for some fixed $\epsilon_b>0$.
2. For the exact rule from clock zero, one or two and any nonnegative height at most $h^{12}$, there is a hit with **positive** lead and no prior negative step. There is just one record for each deadline tag and this table is independent of $h$.

The uniform speed estimate of [SpeedBCeiling](SpeedBCeiling.md) limits the distance gained up to a crossing. After the crossing the coefficient on the excess is smaller by almost $b$, so the strict estimate of [GroupSpeed](GroupSpeed.md) applies. This second estimate will prevent accumulation of errors between consecutive cells.

## 1. An invariant upper allowance

Take $L=\log b$, $\theta=L^{-3}$, and
$$
 U=\sup_{z\in\mathbb R}\frac1{|\mathcal P|}\sum_{d\in\mathcal P}\{z+d/D\},
               \qquad \omega=1-U-a_0/b .
$$
By [SpeedEnvelope, Section 2](SpeedEnvelope.md), $\omega\gg L^{-2}$. Also $(C-a_0)/b=o(\theta)$. We show that in a cell $[0,S]$ from any entry of height at most $\theta bS$ the peak is at most
$$
                                 (1+\theta)bS . \tag{2}
$$

Use $m,T,w$ of SpeedBCeiling. To distinguish the mesh width from an overshoot, write $w_0=T/b$ here. On the prescribed cycle at coefficient $a'$ with $|a'|\le2b$, the analogue $g_{\mathcal P}(a')$ of $g$ there, with the same $T$ and the ordered phases of (1) at $a'$, satisfies
$$
                  g_{\mathcal P}(a')\le e^{U+a'/b-1}+O(b^{-1/5}). \tag{3}
$$
This is the weight summation of GroupSpeed, Sections 1–4. In detail each period of length $P=b^k$ gives a weight increase of at most $(e^{U+a'/b-1}+O(b^{-1/5}))L_0^k$ in the notation $L_0=\sum_{d=0}^D e^{-d/b}$. A whole interval of length $bP$ at spatial index $j\le20T$ has weight at least $e^{-j/b}(1-O(b^{-1/4}))L_0^k$ by the same erased-row count. Here $20T<b$, so no higher order is encountered, and $e^{-j/b}\ge1-O(b^{-1/2})$. The starting weight is negligible as $k\to\infty$. The path cannot reach the end of $20T$ such intervals. Counting the complete intervals and allowing one more at cost $1/T$ proves (3).

Put $t=i/S$ and let $y$ be the normalized running maximum in units $bS$, including the starting allowance $\theta$. Apply (7) of SpeedBCeiling up to the first attainment of one. If there is no attainment, (2) holds. The first grid endpoint with $y\ge1$ has
$$
            t\ge 1-\theta-O(b^{-1/12})-o_h(1),\qquad
            y\le1+O(w_0)+o_h(1),
$$
by the single-interval estimate in the same proof. On each remaining grid interval as long as its left value satisfies $1\le y\le1+\theta$, the pivot $q+1$, $q=\lfloor by\rfloor$, has weight at most $2+b\theta$. The clock prefix $j$ is at least $b(1-2\theta)$ and less than $b$ on any interval needing a step after the pivot. Thus
$$
       a'=A+s(q+1)-s(j)\le c+3b\theta+2,\qquad
                      U+a'/b\le1-\omega/2 .
$$
The lower bound $a'\ge-2b$ also holds. These prefix removals preserve the ordered phases up to rotation, using the adjusted coefficient. By (3) each normalized increase is at most
$$
             \Delta t(1-\omega/4)+O(1/b)+o_h(1).
$$
The total increase above one is therefore at most
$$
    O(w_0)+(\theta+O(b^{-1/12}))(1-\omega/4)+O(m/b)+o_h(1)<\theta ,
$$
since $\theta\omega\gg L^{-5}$. This holds up to any first grid violation and excludes it, proving (2).

## 2. Projecting the first hit

Set $M=S/b^3$ and require the initial height to be at most $\theta bM$. On successive clock cells $[jM,(j+1)M]$ use the position pivots $bjM$. Each nonnegative portion of the excess over $bjM$ satisfies (1) in local coordinates, by subadditivity. Indeed the two prefixes have equal weight $s(j)$ and agree modulo $D$. Formula (2) therefore propagates an endpoint allowance $\theta bM$ to the next cell. A fresh crossing is of height $O_b(h)$, since the input is below $bS$ and $A$ is fixed. This covers starts or new portions later than the beginning of a cell as well. In particular the level $biM$, $1\le i\le b^3$, cannot have been hit before time $(i-1)M$.

Consider the coarser cuts
$$
          I_j=jS/b,\qquad Y_j=bI_j=jS,\qquad 1\le j\le b.
$$
If $Y_j$ is reached by its clock, it is first reached in $[I_j-M,I_j]$. At $I_j$ the excess over $Y_j$, if present, is $O_b(h)$. In fact on this final interval the time prefix in units of $M$ has digit sum $j-1+2D$, while $s(Y_j)\le j$. Each new nonnegative portion above $Y_j$ has entry $O_b(h)$, and its upper coefficient after removing the two prefixes is at most $A+1-2D$. Since $|c|\le b/5$ eventually, this is at most $-\lceil D/2\rceil-3$. The ceiling of [SpeedB, Section 1](SpeedB.md) applies on the interval.

On a path hitting $bS$ by its clock, take the last nonnegative portion above $Y_{b-1}$ within the last coarse cell up to that hit. It begins at height $O_b(h)$ in the excess coordinate, by the preceding estimate or a crossing. Removing $I_{b-1}$ and $Y_{b-1}$ gives the same hit pair at size $S/b$. All input digits add exactly on this portion, and the adjusted rotation is in the same cycle. For large $h$ the entry fits $\theta b(S/b)/b^3$. Thus the sets of first-hit pairs with this allowance are nested as the height increases. They are finite at each fixed height. This proves part 1 with $\epsilon_b=\theta/b^3$.

On an exact path, if $Y_j$ has been reached by $I_j$ and the path is below it at that clock, the deficit $r=Y_j-1-x$ satisfies
$$
                         r\le D(h-1)+o_h(h) . \tag{4}
$$
The fresh deficit at any fall is at most $D(h-1)+O_b(1)$ by the clock cost. While below $Y_j$ on the last interval before $I_j$ it satisfies
$$
                        r'=F(r)-A-D-s(I_j-1-i)
$$
by complementation. Thus [AnyStride, (2)](AnyStride.md) gives (4) and validates the range of the complements. At $I_j+i$ with $i=0,1$, for $j<b$, the rule while below becomes
$$
                        r'=F(r)+1-Dh-A+s(i).
$$
This gives a nonnegative local excess at clock zero, one or two with height $O_b(h)$. The same recovery holds for any bounded deficit at $I_j$, even without a prior hit.

## 3. A stabilized exact table

At $A=b+c$ use $\delta=-c$ in SpeedB, part 2. Its hypotheses hold on the stable nonzero cycle. Each path in part 2 of our theorem attains $Y_1,\ldots,Y_b$ by their clocks with no negative step. The last target has the form $b^{h+1}$. The first hit of that target has positive lead. In fact if the inputs through $S-1$ were below $bS$, take **sixteen** groups of length $2\lceil\log_2 b\rceil+2$ in place of fourteen in SpeedB, Section 3. For large $b$ their total length plus twenty is still less than $b$, so all the same quotient and phase estimates apply. The count at $S$ is at least $-12+16=4$. This gives $x(S)\ge bS-c+4D$, whereas the input below $bS$ and the last clock give
$$
                  x(S)\le bS+D+A-1=bS+2D+c ,
$$
a contradiction.

Use only records from the entrances in part 2. At the cuts $I_{b-2}$ and $I_{b-1}$ the recovery just proved gives an exact start above the position pivot by local clock two with height at most $(h-1)^{12}$. From this point SpeedB keeps the local coordinate nonnegative through the next hit. The preceding upper estimates exclude an earlier hit in either case. Thus the final record and its predecessor at $Y_{b-1}$ both project to this smaller table. In particular the finite tables stabilize by inclusion. Each deadline tag is present by taking a clock-zero input in the desired residue class and using the permutation of the cycle.

Write $k=h-1$ and let
$$
 \sigma_j(x)=
 \begin{cases}
 s(x),&0\le x<b^j,\\
 Dj-1-s(-1-x),&-b^j\le x<0 .
 \end{cases}
$$
From the predecessor at $Y_{b-1}$ to the terminal hit the local update at $i=I_{b-1}+u$, $x=Y_{b-1}+z$ is
$$
                    z'=z+\sigma_{k+1}(z)+A-\sigma_k(u). \tag{5}
$$
It starts at $u=-\tau,z=w$ for the predecessor. The bounded lead, the deficit estimate and the subsequent recovery justify these two digit ranges throughout. For every large integer $k$, every stabilized record has a predecessor in the same table under (5). This deterministic partial map on the finite table must therefore be a permutation.

## 4. Same-tag collisions

We give the change to [RecurringPassages, Section 3](../rivers/RecurringPassages.md), since the two orders in (5) differ. A record has tag $2^\tau(\tau+w+A-1)$ modulo $D$. Put $H=Dk$. After the initial step at $-\tau$ the positive deficit $v=-1-z$ is
$$
                 v=H-2-A-F(w)-s(\tau-1).
$$
For the remaining inputs before zero it becomes $v'=F(v)-A-D-s(-1-u)$ and stays positive for sufficiently large $k$. Then
$$
 z_1=H+D+A-2-F(v),\qquad
 z_2=H+D+A-3-F(-1-z_1)\quad\text{if }z_1<0. \tag{6}
$$
The phase $z-u+A-1$ doubles at every step.

If two records have equal leads and equal tags, the overshoots agree modulo $D$ by invertibility on the stable subgroup. Their initial deficits have the form $H+c_i$ with difference divisible by $D$. If distinct, put $d=|c_1-c_2|$ and $q=(d+1+s(d-1))/D$. As in RecurringPassages, choose the smaller deficit $X=M b^{q+1}+b^q-d$ with $M$ arbitrarily large in the appropriate residue class so that $D\mid H$. Then $F(X)=F(X+d)$, since $b^q>d$ and the digit sums differ by $d$. This gives equality after the next step, including when it is the step to clock one.

For unequal leads $\tau_1>\tau_2$ of the same tag take a large multiple $N$ of $2D$, the repunit $J$ of length $N$ and $U=(\tau_1+\tau_2)N/2$. Put $L_1=J b^\lambda$, $H=L_1+U$. For $b^\lambda$ larger than a sufficiently large fixed multiple of $N$, (6) gives
$$
              z_1=-\tau N+O_b(\log N),\qquad
              z_2=L_1+U-\tau N+O_b(\log N).
$$
Indeed all the prior deficits consist of $L_1$ plus a positive low part of size $O_b(N)$, so each digit sum is $N+O_b(\log N)$ independent of $\lambda$. Thus the two values at clock two are $L_1-f$ and $L_1+j$ with $f,j$ positive of order $N$ and independent of $\lambda$. Equal tags give $D\mid f+j$. Choosing
$$
                   \lambda=(2+F(f-1)+F(j))/D
$$
is integral and satisfies the separation for large $N$. It gives $F(L_1-f)=F(L_1+j)$ by complementing the final $\lambda$ digits. Hence there is a collision by clock three.

Both collisions occur before the next hit for arbitrarily large $k=H/D$, contradicting the permutations. This proves part 2. $\square$

The application of this table is in [FiniteClasses](../rivers/FiniteClasses.md). The [integer checks](verify_speed_b_records.py) test the coarse cuts, signed formulas and both collisions, independently of any stabilization bound.
