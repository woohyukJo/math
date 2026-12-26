# A uniform upper bound near speed $b$ at coefficients of order $b$

Let $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. We study nonnegative portions of
$$
                            x(i+1)\le F(x(i))+a-s(i) . \tag{1}
$$
Time is integral, consecutive and nonnegative. A portion may start at any clock in the specified interval. The estimate holds **without residue restrictions**.

For $P=b^h$ put
$$
 m=\lceil\sqrt b\rceil,\qquad T=\lceil b/m\rceil,\qquad w=T/b .
$$
Let $g_h(a)$ be the maximal peak divided by $TbP$ over portions of (1) on $[0,TP]$ from an entry of size at most $h^{12}$. Use $g(a)=\limsup_{h\to\infty} g_h(a)$ at fixed base.

**Theorem.** Uniformly for every integer $|a|\le4b$ and sufficiently large $b$,
$$
                         g(a)\le1+O(b^{-1/12}). \tag{2}
$$
The implied constant is absolute. As a consequence on $[0,P]$, with positions measured in units of $bP$, the increase from a starting bound $0\le\theta\le1/4$ is at most $t+O(b^{-1/12})+o_h(1)$ by normalized clock $t\le1$ when $|a|\le2b$.

This extends the two-scale method of [SpeedEnvelope](SpeedEnvelope.md) to the other side of speed $b$. The longer coefficient range used in the proof permits a slowly growing comparison function. An average velocity strictly greater than one in the normalized coordinates forces the gap between the coordinates to traverse whole units. This gives a strict loss in the estimate for the shorter intervals.

## 1. A rough bound with the required dependence on the base

Take $R=b^{1/10}$. For $a\le bR$, from height at most $H$ the peak in $N$ steps is at most
$$
                              C(H+1+bRN) \tag{3}
$$
with $C$ absolute. Here are details of the change of weight in [ExactLiftOneMore, Section 4](ExactLiftOneMore.md).

Use $p(x)=\exp(-s(x)/(bR))$, $L=\sum_{d=0}^{D}\exp(-d/(bR))$ and $\sigma=\log_b L$. Thus $1-1/\log b\le\sigma\le1$, and $(bR)^{1/\sigma}\ll bR$. On $[0,M)$ the weight is at least $M^\sigma/(2e)$, by using the first $d$ blocks of size $b^j$ when $d b^j\le M<(d+1)b^j$, $1\le d<b$. Every interval of length $M$ has weight at most $3e M^\sigma$, by covering it with $d+2$ blocks of the same size.

Call a level $y$ good if $s(x)\le s(y)+3D+(y-x)/2$ for all $0\le x<y$. An exception has $y\bmod b^k<2Dk$ for some $k>3$, by the highest differing digit with a violating $x$. Thus in a whole power interval starting at zero the bad fraction of weight is at most $\sum_{k>3}2Dk/L^k=O(b^{-3})$. Rounding up to a power bounds the bad mass in $[0,M)$ by $O(b^{-2})M^\sigma$. On a step at $i$, a good level newly passed at distance $d'\ge1$ from the input has weight at most $e^4 p(i)\exp(-d'/(2bR))$. Its bound follows by substituting (1) into the good-level inequality. Summing over the new levels costs $O(bR p(i))$. At a peak $M$ every good level above the floor and below $M$ has been passed. Hence
$$
                 M^\sigma\ll (1+H)^\sigma+bR N^\sigma .
$$
This proves (3) and gives $g(a)\ll R$. At $a<-b$ one has $g(a)=0$ by the invariant ceiling of [SpeedB, Section 1](SpeedB.md).

## 2. Shorter intervals

As in SpeedEnvelope, write $t=i/P$ and use $y$ for the running maximum of $x/(bP)$, with constant extensions at both ends. A positive initial bound can also be included in the maximum. Divide each of the $T$ unit periods into $m$ intervals on the grid of spacing $1/b$, of lengths $\lfloor b/m\rfloor/b$ or $T/b$. Let $z=\{y\}-\{t\}$ at a left endpoint and put $\xi=1+a/b$. We need the following estimates at $-b\le a\le bR$, $\xi\le R/2$, with the entry size in the definition of $g_h$:
$$
 \begin{split}
 \Delta y&\le \Delta t\,g(a')+O(R/b)+o_h(1),\\
 \xi'=1+a'/b&\le\xi+z+O(Rw),\qquad a'\le bR . \tag{4}
 \end{split}
$$
They can be applied with the value zero instead of $g(a')$ when the next pivot is not reached. All height errors in this proof are uniform at each fixed base, since the grids and coefficient ranges are then finite.

For a proof put $Q=P/b$, $q=\lfloor b y\rfloor$. Charge $1/b$ for reaching $(q+1)P$. For any further increase use the last nonnegative portion of the excess over this pivot up to an attaining state. The crossing height is $O_b(h)$ by (3). Subtract $jQ$ from the clock, where $jQ$ is the last grid clock at or before the crossing. It is no earlier than the chosen left endpoint in physical time. On all remaining inputs the clock prefix adds exactly, since the interval lies in a single $P$-period. By subadditivity in space the coefficient becomes
$$
                       a'=a+s(q+1)-s(j).
$$
A crossing at the right endpoint only adds the single-step error. The new clock is in $[0,TQ]$ and the height at entry is below $(h-1)^{12}$. Thus the bound in the original units is $(T/b)g_{h-1}(a')$ in addition to the initial charge. By (3) $y\ll RT<b$ eventually, so $s(q+1)\le b\{y\}+O(RT)$ and $s(j)\ge b\{t\}$. This gives the second line of (4). Replacing $T/b$ by $\Delta t$ costs $O(R/b)+o_h(1)$ by (3).

## 3. A maximum over coefficients

Set
$$
             \lambda=b^{-1/12},\qquad \beta=\lambda/(4R),
          \qquad f(x)=\exp(\lambda x-\beta x^2).
$$
Take a maximizer of $g(a)/f(\xi)$ on the integers $-b\le a\le bR$. Suppose this maximum exceeds $1+\lambda$. It occurs at $\xi<R/2$, since $f$ is increasing on $[0,R+1]$ and $f(R/2)$ grows faster than any fixed power of $R$. Write $G=g(a)>1+\lambda$ and $\nu=\lambda-2\beta\xi\in(0,\lambda]$.

On trajectories approaching this maximum in the definition of $g(a)$, (4) implies
$$
 \Delta y\le \Delta t\,G e^{\nu z}
       (1-\tfrac12\beta z^2+O(\lambda Rw))+O(R/b)+o_h(1). \tag{5}
$$
Indeed whenever $\xi'\ge0$ use $g(a')\le G f(\xi')/f(\xi)$ and the second line of (4). The exponent changes by $O(\lambda Rw)$ on replacing $\xi+z+O(Rw)$ by $\xi+z$. For $\xi'<0$ the coefficient has zero limiting growth. We also have $\Delta y\ll Rw+o_h(1)$ and $\Delta t\asymp w$.

For sufficiently large $h$ along this sequence,
$$
                          \sum z^2\Delta t\gg\lambda T/R . \tag{6}
$$
Indeed join the grid values of $y$ by a polygonal line. Its difference from $t$ is $O(R)$-Lipschitz and has net increase at least $\lambda T/2$, since $y(T)\to TG$ and $y(0)\to0$. For each complete integer interval traversed upwards, select the portion from its last quarter-point before first reaching the three-quarter point to that three-quarter point. These portions are disjoint and each has length $\gg1/R$. On every grid interval meeting a selected portion the left endpoint difference has distance at least $1/8$ from the integers, since $Rw=o(1)$. Its difference modulo one is $z$ modulo one. As $\lambda T\to\infty$ with the base, this proves (6).

Use the weight primitive
$$
             W_\nu(y)=\int_0^y e^{-\nu\{u\}}du,\qquad
             A_\nu=\int_0^1 e^{-\nu u}du.
$$
On an interval not crossing an integer in $y$, its increase is at most $e^{-\nu\{y\}}\Delta y$. On the others add $O(Rw)+o_h(1)$, on at most $TG+1+o_h(1)$ intervals. On multiplying (5) by the weight, the leading exponential becomes $e^{-\nu\{t\}}$. The left endpoint sum for the time weights differs from $T A_\nu$ by $O(Tw)$, and all weights are bounded below by $1/2$. Also $|W_\nu(y)-A_\nu y|\le1$.

Sum and pass to the limit in height at this fixed base. Using (6) and dividing by $TG$ gives, with an absolute $c_*>0$,
$$
 A_\nu \le A_\nu-c_*\,\frac{\beta\lambda}{R}
                   +O\!\left(Rw+\frac{mR}{b}+\frac1T\right).
$$
The loss has order $b^{-11/30}$, whereas the error is $O(b^{-2/5})$. This is impossible for sufficiently large $b$. Therefore $g(a)\le(1+\lambda)f(1+a/b)$ throughout the coefficient interval. Since $f(x)=1+O(\lambda)$ for $0\le x\le5$, and lower coefficients have zero growth, (2) follows.

## 4. One period and a positive initial bound

Now use $0\le t\le1$, $|a|\le2b$, with entry at any clock and height at most $\theta bP$, $0\le\theta\le1/4$. Include $\theta$ in the normalized running maximum. Until the first attainment of normalized position two, the prefix argument in Section 2 gives $a'\le4b$ and $a'\ge-4b$. Even for the larger entry, a crossing of the **next** pivot is from below with height $O_b(h)$ in local coordinates. Thus each increase is at most $\Delta t(1+O(\lambda))+O(1/b)+o_h(1)$. Summing over the $m$ intervals and using the right grid endpoint on a partial interval gives
$$
                             y(t)\le\theta+t+O(\lambda)+o_h(1). \tag{7}
$$
This excludes the stopping level and proves the consequence. $\square$

The application to early arrivals and finiteness is in [SpeedBRecords](SpeedBRecords.md). The [arithmetic checks](verify_speed_b_records.py) include the choice of exponents and the prefix estimates. They do not substitute a numerical speed fit for the maximum argument.
