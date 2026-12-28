# Four additional units guarantee survival and positive lower speed

**Status.** Hand proof for $b\ge128$. The coefficient is compared with the threshold for **ordered upper** growth on a single orbit. There is no hypothesis about the speed at that threshold, the period of a repeating witness, or attainment of an exact line there. We need a positive lower speed, which may be very small. We do not obtain a unit-speed deadline.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and take a minimal rotation orbit $\mathcal P$ of a stable nonzero doubling cycle modulo $D$. Thus the orbit is transitive under multiplication by $2^{b^n}$ at all sufficiently large $n$, for example $n\ge\lceil\log_2 b\rceil$. Use the phase condition at coefficient $a$,
$$
                 x(t)-t+a-1\equiv 2^t p\bmod D,\qquad p\in\mathcal P.
                                                                    \tag{1}
$$
Let $a_0$ be the first growing coefficient of [GrowthEquivalence](GrowthEquivalence.md) for the upper rule $U'\le F(U)+a-s(t)$ with (1). Denote by $c$ the exact finite-peak threshold of [ExactFloor](ExactFloor.md), and by $a_*$ the least coefficient admitting a nonzero exact macroscopic limit from zero as in [ExactAttainment](ExactAttainment.md).

**Theorem.** At every integer $A\ge a_0+4$ and every bounded set of nonnegative starting clocks, all sufficiently large starts with (1) at $A$ in the lower comparison
$$
                     x'\ge F(x)+A-s(t)                             \tag{2}
$$
remain positive forever and satisfy $\liminf x(t)/t>0$. In particular
$$
                          a_0\le c\le a_*\le a_0+4 .                 \tag{3}
$$
As usual a lower comparison is required to take the next step until its first negative output. The phase condition means its additional gains are nonnegative multiples of $D$.

The main point is to select the upper coefficient and two **finite** orders together. We can take a coefficient at or below $a_0$. The witness need not continue beyond the trial. The powers of time and position used as a mesh need not be equal. Their exponent difference controls the cost of a wait and will be much smaller than the error permitted by four digits.

## 1. Two separated tests with the same transition

For a positive integer $r$ use the bounded test of [FiniteBounds, Section 1](../common/FiniteBounds.md) with stride one and modulus $D$ on the specified stable orbit, as in GrowthEquivalence. Say the test passes **through $a$** if from floor $b^r$ at every $-Dr<a'\le a$, on $0\le t\le b^{4r+2}$ all upper peaks are at most $2b^{2r}$ and all final values at most $b^r$. Include arbitrary entries under (1) at $a'$. Smaller coefficients keep the floor invariant.

Let $A_-=\lceil D/2\rceil+3$. The test passes through $-A_-$ at every $r\ge b^{20}$ by [SpeedB, Section 1](SpeedB.md). Indeed the peak is at most $3b^{r+1}$ and the final $2b^{2r}$ clocks have digit sums exceeding all possible input digit sums, even with restarts. At $a_0$ it fails at every such order. By the upper and lower comparisons in [UpperDigit](UpperDigit.md) and [ThirdPassage](ThirdPassage.md), $1-A_-\le a_0\le\lceil b/3\rceil$.

Use $r_i=b^{20\cdot20^i}$ for $0\le i\le b$. For each $i$ take the smallest coefficient in $[1-A_-,a_0]$ for which **none** of the tests through this coefficient at $r_0,\ldots,r_i$ passes. These integers are nondecreasing and take fewer than $b$ values. Choose two consecutive equal ones $a$, and put
$$
                    r=r_i,\qquad R=r_{i+1}=r^{20} .
$$
Thus the test through $a$ fails at $R$, and one through $a-1$ passed at some order at most $r$. This choice uses existence of the threshold only. It is immaterial where the first passing test through $a_0-1$ lies.

We use two explicit consequences.

* At coefficients at most $a-1$ the peak from floor $b^r$ is at most $2b^{6r}$ on arbitrary clocks. At $a$ the same holds from this floor for entry clock at least $b^{13r}$. These are the direct bounds of FiniteBounds, also when the passing order is smaller than $r$.
* At coefficients at most $a-1$ the peak from the much larger floor $b^R$ is less than $b^{R+2}$. Indeed take pivot $b^{R+1}$. The first $b^{13r}$ inputs cannot reach it since each increment before the pivot is at most $D(R+1)+b<b^r$. An excess begins later at most at $b^r$ with upper coefficient at most $a$ and therefore has peak at most $2b^{6r}$. These prefix removals preserve the ordered phase with the corresponding coefficient, as in GrowthEquivalence.

Consequently there is an upper path at $a$ from the floor $b^R$ reaching $2b^{2R}$ by clock $b^{4R+2}$. If the failing test had no peak beyond $2b^{2R}$ the last $2b^{2R}$ inputs would restore its floor, by complementation of the clock at $b^{4R+2}$. Even at the largest permitted height the digit sum is at most $2DR+2$, whereas on those inputs the time digit sum is at least $D(2R+1)$. The second consequence excludes every smaller coefficient as a source of failure.

## 2. A mesh whose two exponents are close

Use the same floor $b^R$ and put $\Gamma=b^{20r}$. For $R+4\le h\le 2R$ let $n(h)$ be the least integer such that a path at $a$ from this floor reaches $P-\Gamma$ by clock $b^{n(h)}$, with $P=b^h$. We claim
$$
                   h-r\le n(h)\le h+100r .                         \tag{4}
$$
The step bound before attainment is at most $D h+b<b^{r/2}$, giving the lower bound. For the upper bound we give a finite version of the persistent gap of GrowthEquivalence. Suppose an upper trajectory has $x(b^m)\le P-\Gamma$ at $m\ge h+100r$. On $[b^m,b^{m+1})$ remove $b^m$ in time and $P$ in space on every nonnegative excess. The upper coefficient stays $a$, the entry height is at most $D h+b<b^r$ and the entry is delayed by at least $b^{13r}$ clocks after this translation, since $\Gamma/(D h+b)>b^{13r}$. Thus the peak is at most $P+2b^{6r}$ on the whole interval. On the last $b^{21r}$ inputs the clock costs at least $D(m+1-21r)$ and the digit sum of the state is at most $Dh+1$. Therefore the endpoint again has a gap at least $\Gamma$, if present. A path entering only after $b^{h+100r}$ has peak below $b^{R+2}$ in its first partial power interval by removing its leading power of time alone and applying Section 1 at $a-1$. At the next power it satisfies the gap condition. Applying these observations to the path to $2b^{2R}$ proves (4).

For any upper path from our floor through clock $T=b^{n(h)}$ the peak is at most $P+2b^{6r}$. Before or at $T/b$ it cannot reach $P-\Gamma$ by minimality. On the remaining interval the same delayed crossing proof applies after removing $T/b$ in time. It works also from an original entry later in this interval since its height is at most $b^R$. Thus $n(h+1)\ge n(h)+1$. The integers $n(h)-h$ are nondecreasing in a range of width at most $101r$, so there are adjacent orders with the same difference. Fix such an $h$ and put
$$
       n=n(h),\qquad j=n-h,\qquad P=b^h,\quad T=b^n,\quad
                     n(h+1)=n+1 .                                  \tag{5}
$$

For a witness at the higher order, through time $bT$, split into $b$ cells of length $T$ with position increments $P$. Every excess over its own matched pivot has upper coefficient at most $a$ on removing the two prefixes. The first entry fits $b^R$, all inherited excesses are at most $2b^{6r}$ by the preceding bound, and fresh crossings have size at most $D(h+1)+b$. Hence the target $bP-\Gamma$ is first attained in the last cell.

Given any incoming parameter on $\mathcal P$, choose $1\le l\le|\mathcal P|<b$ so that advancing it by $lT$ clocks gives the deadline tag of the witness. Take the final nonnegative portion above $(b-l)P$ on the last $l$ cells through the hit. Signed deficits before this portion are not needed. Subtract $(b-l)T,(b-l)P$ to obtain the required upper witness $U$ at $a$ and that parameter with
$$
               U(i_0)\le b^{7r},\qquad
              U\text{ reaches }lP-\Gamma\text{ by }lT             \tag{6}
$$
in the last cell. Indeed the original entry cannot exceed the positive pivot. The translated phase is the one prescribed, since $P\equiv T\equiv1\bmod D$ and the rotation is transitive on the orbit.

## 3. Four digits of tracking distance

Put
$$
     p=r^8,\qquad s_1=\lceil\log_b(Dp)\rceil,\qquad
     s_2=\max(3,\lceil\log_b(Ds_1)\rceil),\qquad
                    W=b^p+b^{s_1}+b^{s_2}+b^2 .
$$
Since $i\le b-1$, $p=b^{160\cdot20^i}$ and $160\cdot20^{b-1}<b^{b-3}$ for $b\ge128$ (use $(b/20)^{b-1}>160 b^2$). Thus $s_1\le b^{b-3}+1$ and $2<s_2\le b+1$. In particular $Ds_2\le b^2$. The powers are strictly decreasing. We have
$$
       F(v)\le W+4\qquad(0\le v\le W,\quad v\equiv4\bmod D).         \tag{7}
$$
For $v<b^p$ the digit sum is at most $Dp\le b^{s_1}$. Otherwise remove the first digit and use that same argument twice more. For the last power $b^2$ use [ExactLiftMargins, (2)](ExactLiftMargins.md) at residue one. In particular $W<b^p+3b^{s_1}\le2b^p$.

Here is a uniform reverse bound for the subsequent waits. Use the upper comparison on a clock decreasing by one at coefficient $a'$, with arbitrary restarts up to $L$, and denote its peak by $R_{a'}(L)$ as in [AnyStride](AnyStride.md). For any integer $s_0\ge b^{10}$,
$$
              R_{s_0}(b^{s_0})< b^{10s_0^2}.                       \tag{8}
$$
We include the constants. At $-A_-$ start with bound $b^{s_0+3}$ by SpeedB. If the bound at $a'-1$ is $b^l$ strictly, put $m=l+\lceil (a')_+/D\rceil+2$ for the next coefficient through $s_0$. In a full descending word of depth at least $m$, starting even from $b^l-1$, the ceiling returns to the floor before leaving $[0,b^l)$ in the initial part of the word. Indeed on its complement below $b^l$ the lower coefficient is at least $D(m-l)-a'\ge\lceil b/3\rceil$ on an increasing clock from zero. Use [ThirdPassage, (1)](ThirdPassage.md) to reach $b^l$ by its own clock if the floor has not intervened. In the envelope the chosen lower position at an input may exceed the complementary state. Its sequence still satisfies the lower inequality, and the final output may be appended unchanged, as in AnyStride, (7). This proves the return and justifies the chart.

For depths at most $m$, the bound $b^{l+3s_0}$ follows by first crossing since
$$
             b^{s_0}+(D(l+3s_0)+s_0)b^m<b^{l+3s_0}
$$
for the exponents $s_0+3\le l\le10s_0^2$ used here. For larger depths split into the $b$ children. Every nonfinal child has coefficient at most $a'-1$ and preserves the strict bound $b^l$, using the initial return just proved if the child starts above the floor. The last child starts below $b^l$, first returns, then uses the smaller depth estimate by monotonicity of the running upper envelope with restarts. Partial words are covered by the whole words. This closes the induction as in AnyStride, Section 1. There are fewer than $2s_0$ coefficient increases, proving (8).

Consequently at any $a'\le r^2-1$, for $L\ge W$,
$$
                       R_{a'}(L)\le (b+1)L .                       \tag{9}
$$
Take the least power $b^l>L$. Every excess there starts below $2bl$, with coefficient at most $a'+1$. Use (8) with $s_0=\max(r^2,\lceil\log_b(2bl)\rceil)$, for which $10s_0^2<l-1$ since $l\ge r^8$. This bounds the excess by $L$, proving (9).

## 4. Waiting when the mesh is slow

We first use $A=a+4$. Consider levels $Y$ that are positive multiples of $P$ with clocks $C_Y=b^jY$. For $q=\nu_b(Y)\ge h$, the order of the clock is $q+j$. On approaching $Y$ from below within its last $b^{q+j}$ clocks, a deficit $v=Y-1-x$ in the chart $0\le v<b^q$ has
$$
                     v'\le F(v)+Dj-A-s(C_Y-1-t).                  \tag{10}
$$
This uses both complements. The upper coefficient in (10) is at most $r^2-1$. Thus from distance at most $W+\Gamma$ or a fall with deficit at most $4bq$, use
$$
                    L_q=2W+4bq,\qquad V_q=(b+1)L_q
$$
as entry and peak bounds by (9). We have $V_q<b^q/2$, so this estimate verifies its own chart.

Wait at a reached level until its clock, also beginning a wait from below within $W+\Gamma$ in the stated time range. When a new fall occurs before the clock, use the highest differing place $q'$ of $x$ and $b^{-j}t$ and the next multiple $Y'$ of $b^{q'}$ strictly above $b^{-j}t$. Equivalently compare the integer parts at places at least $q$. The condition $b^{-j}t<Y\le x$ with $Y$ the next multiple of $b^q$ gives $q'\ge q$, $Y'\ge Y$, $Y'\le x$, $\nu_b(Y')=q'$ and $C_{Y'}-t\le b^{q'+j}$. At the input $s(x)\ge s(Y')$, while $s(t)\le s(Y')-1+D(q'+j)$. Thus the resulting deficit is at most $4bq'$ and we may resume at $Y'$. This is the waiting rule of [FastTracking](FastTracking.md) with the clock exponent changed. When the waiting procedure ends it gives a matched start at a level at least $Y$ with deficit at most the corresponding $V_q$. If the procedure changes level infinitely often it covers all remaining clocks, since a change requires an update. The lower speed estimate below applies throughout all such waits.

At a matched start use $z=x-Y$ and $i=t-C_Y$. The parameter for the translated comparison is the old parameter advanced by $C_Y$ steps, since $Y\equiv C_Y\bmod D$. Choose (6) at this parameter. Until any new level $Y+(d+1)P$ is reached in its cell $dT\le i<(d+1)T$, $0\le d<l$, we have
$$
 \begin{array}{ll}
 z'\ge F(z)+A-s(i) & (z\ge0),\\
 v'\le F(v)+1-Dq-A+s(i)& (z=-1-v<0).
 \end{array}                                                       \tag{11}
$$
In the first line the local position prefix is no greater than the time prefix, so the prefix inequality of MeshTracking, Section 3, applies with $P,T$. The second uses borrowing below $Y$ and subadditivity on the clock. Start a new wait immediately if already beyond the next level at a cell entrance.

Let $I=\lfloor W/r^{12}\rfloor$. Any initial negative run in (11) is over by $I$. Indeed for $v\le V_q$ its digit sum is at most $D(p+6+\lceil\log_b q\rceil)$, and $s(i)\le D(p+1)$ on these clocks. Thus the deficit decreases by at least $Dq/2$ per step, and $IDq/2>V_q$ from $q\ge r^{20}$. In any later negative run a fresh deficit is below $D(n+1)+2b$ by the first line of (11). As
$$
                        s(i)=Dn+l-1-s(lT-1-i),
$$
the reverse coefficient in the second line is at most $Dj+l-A<r^2$. Apply (8) with $s_0=r^2$ to bound every fresh deficit by $b^{10r^4}$. These estimates hold strictly inside the signed chart.

## 5. Attaching and continuing forever

Attach at the later of $i_0$ in (6) and the end of the initial negative run, unless a wait intervenes first. If $i_0$ is later, $U-z\le b^{7r}+1+b^{10r^4}<W$. Otherwise the reference stays below $W$ through $I$ by
$$
             b^{7r}+I\big(D(p+1)+b\big)<W .
$$
Thus it has not ended and $U-z\le W$ at attachment in this case too.

The gap has residue four by (1). While $0\le z\le U$ use (7) and subadditivity to preserve the bound. For $z<0$ use
$$
      1+s(U)=s(P+U)\le s(P+z)+s(U-z)=Dh-s(-1-z)+s(U-z)
$$
and $q\ge h$ in (11). This identity uses $U<lP$ before the witness stops and $l<b$. If $z>U$, use $D(h+1)<W$ as an upper bound for the new gap. Thus a new wait begins no later than the end of the witness. Indeed at that point the distance to $Y+lP$ is at most $W+\Gamma$ if still below it, and this is in the required clock range by (6). Each new matched start advances by at least one level.

Initially take a level $b^s$, $s\ge h$, whose clock exceeds all the specified starting clocks. Every starting height at least $b^s$ begins with a wait at this level. At a wait the position is at least half the watched level and the clock at most its matched clock. In a group after a matched start at $Y$ the position is at least $Y/2$ and the time at most $(1+b)b^jY$. Thus throughout, including an unending sequence of changes during a wait,
$$
                             x(t)\ge \frac{b^{-j}t}{2(1+b)} .
$$
For positivity one also has the uniform lower bound $P/2$. These bounds prove the result at $A=a+4$.

At $A=a+4+d$ with $d\ge0$, use $x+d$ at coefficient $a+4$, by subadditivity and (1). Choose the initial level at least $4d+2P$, so the translated lower bound by half the initial level prevents any first negative output of $x$. Indeed that comparison applies to the prefix through the proposed negative output using only nonnegative inputs before it. Every coefficient at least $a_0+4$ is covered. Finally, taking equality gives an ordinary infinite path from a fixed height at any such coefficient. Its positive lower speed and compactness of rescaled running maxima as in [CriticalSpeed](CriticalSpeed.md) give a nonzero record limit. This proves (3). $\square$

The [integer checks](verify_four_unit_survival.py) test the signed inequalities for both clock orders, the moving levels, the scale margins, and the arithmetic of the four-digit gap. None of the very long finite witnesses needs to be searched for the proof.
