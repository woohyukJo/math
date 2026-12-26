# A finite height for the speed-$b$ bound and the exact zero phase

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and consider a nonnegative portion of
$$
                x(i+1)\le F(x(i))+A-s(i). \tag{1}
$$
For a doubling cycle $\mathcal P$ modulo $D$ let
$$
      U=\sup_z\frac1{|\mathcal P|}\sum_{p\in\mathcal P}\{z+p/D\}.
$$
Require $x(i)-i+A-1$ to run through this cycle in doubling order. The zero cycle is allowed, with $U=1$. Equalities in (1) will be called exact.

**Theorem (hand argument).** There is an absolute constant $Z_0$ with the following properties for all sufficiently large $b$. Take
$$
 Z_0\le Z\le\log b,\quad
 n_0=\lceil Z^{34}\rceil+10,\qquad
 \lceil b/2\rceil+10\le A\le(2-U-Z^{-2})b.
$$
Set $S=b^n$, $n\ge n_0$, $\theta=Z^{-3}$ and $H_n=b^4 n^{12}$.

1. From height at most $\theta b S/b^3$ at any clock in $[0,S]$, a first hit $x(S-\tau)=bS+w$ by the deadline satisfies
$$
                   0\le\tau\le b^{n_0},\qquad 0\le w\le D(n_0+1)+A . \tag{2}
$$
Thus for a fixed positive margin in the upper coefficient, the lead is polynomially bounded in $b$.
2. On the zero cycle at equality in (1), from **any** nonnegative height at most $H_n$ at any clock from zero to six, the first hit exists with
$$
                    \boxed{\ \tau=0,\qquad w=b-A\ }. \tag{3}
$$
There is no negative step before the hit.

For nonzero cycles [SpeedBRecords](SpeedBRecords.md) obtains uniqueness by collisions on a stabilized table. Here the cutoff is low enough to reach a range where the exact zero phase returns to a particular straight line by elementary carries. No stabilization index is required for (3).

## 1. Quantifying the speed estimate

Use [SpeedBCeiling](SpeedBCeiling.md) with the parameters
$$
 R=Z^9,\qquad \lambda=Z^{-7},\qquad
 \beta=\lambda/(4R),\qquad
 f(u)=\exp(\lambda u-\beta u^2).
$$
Keep $m=\lceil\sqrt b\rceil$, $T=\lceil b/m\rceil$, $w_0=T/b$. Without any phase restriction let $g_i(a)$ be the maximum peak divided by $TbP$ on $[0,TP]$, $P=b^i$, from an entry of at most $H_i$ at any clock, with coefficient $a$. For $i\ge\lceil Z^{34}\rceil$ we claim
$$
                 g_i(a)\le1+O(Z^{-7})\quad (|a|\le4b). \tag{4}
$$
All constants in this section are absolute.

The rough weight estimate (3) of SpeedBCeiling holds with this $R$ since $1\le R\le(\log b)^9$, $\log_b\sum_{j=0}^D e^{-j/(bR)}\ge1-1/\log b$ and hence the same bound on the power of $bR$ holds. In particular $g_i(a)\ll R$ at $i\ge30$, $a\le bR$. For $a<-b$ the ceiling $3bH_i$ of [SpeedB, Section 1](SpeedB.md) gives $g_i(a)\le b^{-10}$. Throughout this range of heights the normalized initial height is also below $b^{-10}$.

Put $\xi=1+a/b$ and let $M_i$ be the maximum of $g_i(a)/f(\xi)$ for $-b\le a\le bR$. There is an absolute $c>0$ such that, for $i\ge31$,
$$
                  M_i>1+\lambda\quad\Longrightarrow\quad
                  M_{i-1}>(1+c\beta\lambda/R)M_i . \tag{5}
$$
To check this, take a maximizing coefficient and trajectory and put $G=g_i(a)$. The maximum is attained at $\xi<R/2$ since $f(R/2)\gg R^2$ for large $Z$. In particular $G>1+\lambda$. The grid estimate (4) of SpeedBCeiling now uses $g_{i-1}(a')$ on the right, with error $O(R/b)$ and no limiting error. Indeed the spatial level before the next pivot is at most $O(RTbP)$, so an excess enters at most at $D(i+3)+bR<H_{i-1}$. The shortened clock uses the same prefix as there. In particular $a'\le bR$ and $\xi'\le\xi+z+O(Rw_0)$ for the fractional difference $z$ at the left endpoint of a grid interval.

If (5) fails then $g_{i-1}(a')\le(1+c\beta\lambda/R) M_i f(\xi')$ when $\xi'\ge0$. For $\xi'<0$ use $b^{-10}$. Thus with $\nu=\lambda-2\beta\xi$ the increase of the normalized peak satisfies
$$
 \Delta y\le
 \Delta t\,G e^{\nu z}
 \big(1-\tfrac12\beta z^2+O(\lambda Rw_0+c\beta\lambda/R)\big)
            +O(R/b).
$$
Here $0<c\le1$. As in Section 3 there, the interpolated difference $y(t)-t$ is $O(R)$-Lipschitz and increases overall by at least $\lambda T/2$, since $y(T)=TG$ and $y(0)\le b^{-10}$. Its traversals of the middle half of integer intervals give $\sum z^2\Delta t\gg\lambda T/R$. In particular the estimate is uniform for $Z_0\le Z\le\log b$, since $Rw_0=o(1)$ and $\lambda T\to\infty$ uniformly. Sum the preceding inequality with the weight $e^{-\nu\{y\}}$ using its primitive as in that section. After division by $TG$ the result is
$$
 0\le -c_*\,\beta\lambda/R
                +O(c\beta\lambda/R+Rw_0+mR/b+1/T+b^{-10})
$$
for an absolute $c_*>0$. Here $\beta\lambda/R=Z^{-32}/4$ dominates the grid errors uniformly. Choose $c$ sufficiently small. This proves (5).

If $M_i>1+\lambda$ at any $i\ge\lceil Z^{34}\rceil$, iteration down to 30 would give $M_{30}\ge\exp(\Omega(Z^2))$, contradicting $M_{30}\ll Z^9$. This proves (4), since $f(\xi)=1+O(Z^{-7})$ for $0\le\xi\le5$.

## 2. Projecting down to $n_0$

We give the finite versions of the cell estimates of SpeedBRecords. For $P=b^i$ with $i\ge\lceil Z^{34}\rceil+1$ and positions measured in units of $bP$, use any entry bounded by $\theta$. The running maximum through normalized clock $t\le1$ satisfies
$$
                         y(t)\le\theta+t+O(Z^{-7}).
$$
This follows from (4) exactly as in Section 4 of SpeedBCeiling. On each short interval one charges $1/b$ to reach the next pivot, and the subsequent portion starts below $H_{i-1}$.

On the given cycle we have the sharper bound
$$
                              y(t)\le1+\theta \qquad (0\le t\le1). \tag{6}
$$
Indeed the first grid endpoint at or above one has $t\ge1-\theta-O(Z^{-7})$ and $y\le1+O(w_0)$. On each remaining grid interval until violation of (6), the removed prefixes give $a'\le A-b+3b\theta+2$ as in SpeedBRecords. Hence $U+a'/b\le1-Z^{-2}/2$. The group estimate (3) there applies at the finite height $i-1$ with the same $O(b^{-1/5})$ error. The entry weight is at most $1+H_{i-1}$, negligible compared with $(\sum_{j=0}^D e^{-j/b})^{i-1}$ by a factor of at least $b^{10}$. The end-group error has size $O(b^{3/4}(1+(\sum_{j=0}^D e^{-j/b})^{i-2}))$ per period, as in [FiniteMesh, Section 1](FiniteMesh.md). The argument of [GroupSpeed](GroupSpeed.md) includes the zero cycle, for which the digit average is bounded directly by one. Thus the velocity on these intervals is at most $1-Z^{-2}/4$, up to an additive $O(1/b)$ in each increase. The total excess is at most
$$
             O(w_0)+(\theta+O(Z^{-7}))(1-Z^{-2}/4)+O(m/b)<\theta .
$$
This proves (6).

For $n>n_0$ apply (6) in clock cells of length $S/b^3$ using matching spatial lengths $bS/b^3$. As in SpeedBRecords, the coefficient does not increase on subtracting the two pivots, and the phase condition remains exact. A new portion above the pivot has entry $O(b(n+1))$. At the coarse cuts $I_j=jS/b$, $Y_j=jS$, $1\le j\le b$, the target $Y_j$ cannot have been attained before $I_j-S/b^3$. On that last time interval any nonnegative excess over $Y_j$ has coefficient at most $A+1-2D\le-\lceil D/2\rceil-3$. A new crossing enters at most at $D(n+1)+A$. Thus at the cut the excess is at most
$$
               3b(D(n+1)+A)<H_{n-1} \tag{7}
$$
by SpeedB, Section 1. These bounds are used only up to the first hit of $bS$.

If $bS$ is hit, use the last nonnegative portion above $Y_{b-1}$ from $I_{b-1}$ up to this hit. The two prefixes add exactly before the hit. This gives the identical lead and overshoot at height $n-1$ from an entry of size at most $H_{n-1}\le\theta b(S/b)/b^3$. Thus we can continue down to $n_0$. Bounding the lead by the whole remaining clock and the final gain by the digit bound proves (2).

## 3. The zero phase

Take $\delta=b-A$, so $b Z^{-2}\le\delta\le b/2$. We first justify projecting an **early start** to another early start. From clocks zero through six the barrier of SpeedB, Section 2, applies. Its initial lower bound $bi-8b+\delta+8$ is negative at each such clock and the first clocks through eight preserve nonnegativity. All its digit bounds hold for $n\ge n_0$. If $Y_{b-1}$ has not been reached at $I=I_{b-1}$, the barrier gives a deficit at most $8b$. In fact every exceptional recovery in that argument concerns a lower level of order $k\ge8$, at distance at least $b^k$ from the target, and ends by its own clock plus six.

If the level has been reached and lost, the deficit $r=Y_{b-1}-1-x$ when below the level enters at most at $Dn$. Up to $I$ it satisfies
$$
                    r'=F(r)-D-A-s(I-1-i).
$$
The peak bound $3Dn$ of SpeedB, Section 1, applies, which also verifies the complementary digit range. At $I+j$ while still below, $0\le j\le5$, the rule is
$$
                    r'=F(r)+1-Dn-A+j .
$$
Since $s(r)\le D\lceil\log_b(3Dn+1)\rceil\le Dn/4$ in this range, recovery occurs by local clock six. The global position stays positive. At the first local clock in $[0,6]$ with nonnegative excess the entry is at most $H_{n-1}$ by (7) or a new crossing. The local comparison is exact with zero phase. The same barrier prevents loss through its lower edge. There has been no earlier final hit, by Section 2.

At the **last projection**, from $n=n_0+1$ to $n_0$, the nonnegative entry is at most $D(n+1)+A$. Indeed at this height the coefficient bound after the earlier crossing is $A+1-2D\le-b-bZ^{-2}+3$. For every $0\le v\le D(n+1)+A$ one has $s(v)\le D+n+2$ by splitting off the units digit, since $n=O((\log b)^{34})$. This entire interval is invariant from above. The same small bound holds on recovery from below.

At height $n_0$ consider such a small entry, at local clock $i\le6$. Write
$$
              x_i=bi+\delta+D l_i .
$$
The integer $l_i$ is at least $-i$ by nonnegativity and at most $n_0+5<\delta$. Whenever $-6\le l_i\le\delta$ we have $0\le\delta-l_i<b$, so
$$
       x_i=b(i+l_i)+\delta-l_i,\qquad
       l_{i+1}=l_i+\frac{s(i+l_i)-s(i)-l_i}{D}. \tag{8}
$$
For a positive $l_i$, the index stays constant until $i+l_i=b$. It then decreases by one at each step through clock $b$, leaving zero there. For a negative index it stays constant until clock $b$, then increases by one whenever $i+l_i$ lies in the preceding block of $b$ integers and stays unchanged otherwise. In particular it increases at each subsequent multiple of $b$ while still negative. These assertions follow directly by splitting the two digit sums at a multiple of $b$, with all clocks below $8b<b^2$. No input or output in this argument is negative. Once $l_i=0$, the line $x_i=bi+\delta$ is exact at every subsequent clock. Its first hit of $bS$ is exactly (3) on that scale. All earlier projections preserve the hit data.

For clarity, the last-projection argument proves (3) for $n>n_0$. At $n=n_0$ itself with a general entry up to $H_n$, make the same small-entry projection once to $n_0-1$. The grid bounds only need $n-3\ge\lceil Z^{34}\rceil+1$, and all estimates of this section hold with this one extra projection. This proves the theorem. $\square$

The [integer checks](../rivers/verify_finite_speed_b.py) verify the phase and carry formulas, the short recovery and the prefix estimates. They do not compute an absolute value of $Z_0$.
