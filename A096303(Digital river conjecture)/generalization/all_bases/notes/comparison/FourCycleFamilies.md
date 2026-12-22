# Return through every power for four nonzero doubling cycles

Write $D=b-1$, $M=b^2$, $s=s_b$ and $F(x)=x+s(x)$. Consider any one of the four cycles
$$
 (1,2)/3,\qquad(1,2,4,3)/5,\qquad(1,2,4)/7,\qquad(3,6,5)/7 .
$$
Use any cyclic rotation $(\alpha_i)$ and require the denominator to divide $D$. Thus $d_i=D\alpha_i$ is an integer. In particular both a cycle and its negative belong to the list.

**Theorem.** For all sufficiently large allowed radices, take an integer $|\delta|\le b/100000$. On the increasing clock let
$$
 x_{i+1}\ge F(x_i)+1-\delta-s(i),\qquad
 x_i-i-\delta\equiv d_i\pmod D . \tag{1}
$$
The congruence is required at every step, including an exit. Start at $i_0=0,1$ or 2 with $0\le x_{i_0}<E=d b^n$, $1\le d\le D$. Then the state reaches at least $E$ by clock $E$ with no intervening negative output.

The comparison also works from any clock divisible by $b^3$ with state at least the clock and below $E$. In (1) the difference from the exact right side may be any nonnegative multiple of $D$. In particular the result applies to the physical row comparison in Section 6 of [CycleThreshold.md](CycleThreshold.md).

This is a statement at unbounded depth for coefficients in a range growing linearly with $b$. For the denominator 3 at $\delta=0$ the [index proof](OrderTwoReturn.md) also covers small radices. Here the new cases include cycles of lengths three and four. The theorem does not identify the actual river classes.

## 1. The two local estimates

We use the step function $V$, the threshold $\theta$, and the scalar walk of [CycleThreshold.md](CycleThreshold.md). Extend $V$ to all real inputs by $V(u+1)=V(u)+1$. All asymptotic estimates in this note are uniform over the four cycles and their rotations.

We describe one units block. The clock is $t=0,\ldots,b-1$, and $A$ is a fixed integer. On a translated spatial interval write
$$
 Y=t+A+d_i+Dn,\qquad Z=t+A-n,\qquad
 T_i(Z)=Z+1-\epsilon_i+\left\lfloor\frac{Z+d_i}{b}\right\rfloor ,
 \qquad \epsilon_i=\lfloor2\alpha_i\rfloor .
$$
Here $i$ is the current phase index, increasing by one at each step. Suppose that for $-M\le Y<M$ the lower rule is
$$
 Y'\ge Y+\left(Y-D\lfloor Y/b\rfloor\right)+1-A-t . \tag{2}
$$
For $0\le Y<M$ the parentheses equal $s(Y)$. Formula (2) gives
$$
 Z'\le T_i(Z),\qquad
 n'\ge n+\epsilon_i-\left\lfloor\frac{t+A-n+d_i}{b}\right\rfloor .
 \tag{3}
$$
At a seam where $A$ increases by one, the count at local clock zero becomes $n_{\rm end}+1$, using the count after the last update in the old coordinates. The scalar becomes $Z_{\rm end}-b$.

The lower comparison on $n$ is nondecreasing in $n$ and nonincreasing in $A$. We may thus take a larger fixed cost and a smaller initial count for a lower estimate, without changing the sequence of the $d_i$. In the equality comparison $n$ first does not decrease and then does not increase within each block. Indeed for $Z\le b/2$ the increment of $Z$ is at most 1. For $Z>b/2$ it is at least 1. In particular the minimum count on a contiguous part is at an endpoint.

Throughout the two local estimates take $-2b\le A\le2b$ and allow any entry from $Y\ge M$ back below $M$ to be at least $M-4b$. On such an entry $n\ge b-10$. We justify these hypotheses in each application.

### A. Gaining a full interval

The following table bounds the number of consecutive units blocks needed to move from $Y\ge-30b$ to $Y\ge M$.

| Maximum cost in the indicated blocks | Number of blocks |
|---:|---:|
| $3b/50$ | 3 |
| $b/10$ | 4 |

At the end of these blocks $Y\ge M-30b$. Until the first crossing the value stays above $-60b$. When starting from an ordinary, unshifted origin with $A\ge0$ and initial count $n\ge0$, nonnegativity is preserved. In this latter case the first block may start at clock 1 or 2 as well as 0.

Here are the details. In the equality comparison start with count $-40$ (or 0 at an unshifted origin), and take initial cost $\lceil ab\rceil$ with $a=3/50$ or $1/10$, increasing by one at each seam. This dominates the actual costs in the required direction and gives scalar start $ab+O(1)$. For a block beginning at $zb+O(1)$ write $f(z)b+O(1)$ for its next scalar start. When $V(z)>0$ and $z$ is not a breakpoint, $f(z)$ is determined by
$$
 \int_z^{1+f(z)}\frac{du}{V(u)}=1.
$$
The passage-time proof in Section 3 of the threshold note applies on the whole indicated interval because the positive speeds are bounded below and all the increments are nonnegative for large $b$ there. More explicitly the increment list consists of two adjacent integers, so a positive mean rules out any negative member. For $z$ in the interior of a zero-speed interval all increments are zero there, giving $f(z)=z-1$. An initial omission of at most two updates affects the scalar estimate only by $O(1)$.

The successive scalar starts in the comparison, divided by $b$ and with the $O(1/b)$ errors suppressed, are as follows. Each row is obtained by traversing the constant pieces of $V$ until their lengths divided by their heights total 1. A dash marks an earlier completion.

| Phase representative | $a$ | $f(a)$ | $f^2(a)$ | $f^3(a)$ | $f^4(a)$ |
|---|---:|---:|---:|---:|---:|
|$1/3$|$3/50$|$-23/150$|$-16/25$|$-41/25$|—|
|$1/5$|$3/50$|$-3/50$|$-23/60$|$-16/15$|—|
|$1/7$|$3/50$|$-11/210$|$-41/140$|$-181/140$|—|
|$3/7$|$3/50$|$-7/75$|$-223/350$|$-573/350$|—|
|$1/3$|$1/10$|$-1/30$|$-2/5$|$-7/5$|—|
|$1/5$|$1/10$|$3/50$|$-3/50$|$-23/60$|$-16/15$|
|$1/7$|$1/10$|$1/21$|$-1/12$|$-19/56$|$-75/56$|
|$3/7$|$1/10$|$1/15$|$-1/15$|$-39/70$|$-109/70$|

For instance for $1/3$ the heights from 0 to 1 are $1/2,1,3/2$ in thirds. From $1/10$ the first two pieces take $7/15+1/3=4/5$ units of time. The remaining $1/5$ reaches $2/3+3/10=29/30$. The next scalar start is therefore $-1/30$.

All displayed transitions strictly decrease the scaled scalar, and the last entry is strictly less than $a-1$. Thus each block increases the endpoint count by a positive multiple of $b$ for large $b$, until the crossing. Since the minimum count is at an endpoint, $n\ge-40$ throughout and $Y>-60b$ before crossing. At the unshifted origin $n\ge0$ instead. If there were no crossing, the last count would exceed $b$ by a positive multiple of $b$, impossible with $Y<M$.

After a crossing, on any re-entry below $M$ we have $n\ge b-10$. This bound persists for the remaining steps: $Z=t+A-n\le b/10+O(1)<b/2$, and the seam increases $n$. It gives $Y\ge M-30b$. This proves A.

We shall also use a one-block version when $A\le-9b/10$. The same comparison now starts at $Z=-9b/10+O(1)$. In all four cycles $V(-9/10)<0$. In a neighborhood of that point the increments are nonpositive with negative mean. Once $Z$ decreases they can only decrease, so after one block the count has gained more than $b$ by a positive multiple of $b$. The same conclusion follows. In fact this last argument also covers more negative costs without a lower bound on $A$: start at the actual count, observe that $Z\le-9b/10+O(1)$ if $Y\ge-30b$, and bound the **increase** of the count until the crossing. The change of $Y$ is the change of $Dn$ plus $O(b)$ within one block. On a re-entry from $M$ the count cannot decrease since $Z\le b/2$.

### B. Retaining a level

Use the constants
$$
 \xi=269/10000,\qquad \zeta=268/10000,\qquad
 d_*=\theta+\zeta<1/5 .
$$
If $A\le(1-\xi)b$, a block starting at $Y\ge(1-d_*)M$ ends at least there. Its intermediate values exceed $M/2$. These assertions also apply from a later entry at least $M-4b$.

To prove this, put $I(t)=\int_0^t du/V(u)$ for $t\ge0$ and define
$$
 g=\max_{t\ge0}\big(I(t)-I(\theta)-t\big)
   =I(1/2)-I(\theta)-1/2 .
$$
The maximum is at $1/2$ because $V$ is nondecreasing and equals 1 there. The following small table uses only the defining integrals.

| Cycle | $\theta$ | $g$ |
|---|---:|---:|
|$1/3$|$1/6$|0|
|$1/5$|$3/25$|$2/75$|
|$1/7$|$17/126$|$1/84$|
|$3/7$|$1/9$|$1/42$|

In particular $g<\zeta<\xi$. Use the comparison cost $\lceil(1-\xi)b\rceil$. At clock zero take initial count $(1-d_*)b-O(1)$, rounded down to a valid lower bound. Then $Z_0\le(\theta-\xi+\zeta)b+O(1)$. Since $J(\theta-\xi+\zeta)>1$, the scalar walk ends strictly below $(1+\theta-\xi+\zeta)b$ by a positive multiple of $b$. This follows from the passage-time estimate, shortening the integral interval slightly while its time remains above 1. Thus the final count exceeds $(1-d_*)b$ by a positive multiple of $b$.

For a later entry at $t=\tau b$ use initial count $b-10$. Its scalar start is at most $(\tau-\xi)b+O(1)$. Write $w=\max(0,\tau-\xi)$. The bound needed is
$$
 I(1+\theta-\xi+\zeta)-I(w)>1-\tau
$$
with a uniform positive margin. For $w>0$ use $I(1+\theta)=1+I(\theta)$ and $V\ge1$ on the shortened end segment. The margin is at least $\xi-g-(\xi-\zeta)=\zeta-g$. For $w=0$ it is at least $I(\theta)-(\xi-\zeta)>0$. This gives the same lower endpoint count. Minimum counts at the two ends of each proposed path give the intermediate bound. If the actual path rises past $M$, apply the later-entry argument at any subsequent downward crossing. This proves B.

## 2. A uniform bound on the reverse clock

Let
$$
 R=\lceil27b/1000\rceil,\qquad L=\lfloor14b/1000\rfloor,\qquad
 C_0=\lfloor b/50000\rfloor .
$$
For the reverse comparison $w'\le F(w)+c-s(j)$ with $j$ decreasing use the phase
$$
 w\equiv j-c-1+d^*_j\pmod D.
$$
Here $d^*_j$ advances by doubling as $j$ decreases, in one of the four cycles. Use $A_C(H)$ for the supremum of all states with fixed coefficient $c\le C$ and arbitrary entries up to $H$, over all such phases. As usual only nonnegative parts count. We prove
$$
 A_{C_0}(M)\le(R+1)M . \tag{4}
$$

Partition the clock into blocks of length $M$, decreasing the coefficient by the digit sum of the high prefix. In each block we may replace this coefficient by a congruent larger one in $(C_0-D,C_0]$. This weakens the upper bound and leaves the phase unchanged. Use $c$ for the resulting coefficient. It suffices to show that from an incoming height at most $RM$ we stay below $(R+1)M$ and return to $RM$ at the end. A partial first block begins by a fresh entry.

Put $j=M-1-i$, $i=qb+t$, $0\le q<b$, and
$$
 y=(R+1)M-1-w .
$$
While $0\le w<(R+1)M$, $s(w)+s(y)=R+2D$. Thus
$$
 y'\ge F(y)+1-(R+c+1)-s(i),\qquad
 y-i-(R+c+1)\equiv-d^*_j .
$$
The minus sign exchanges the two cycles of denominator 7 and preserves the other two as sets. A fresh entry $w\le M$ puts $y\ge RM-1$. We use three successive parts of the block.

**First part.** Start with $y\ge M-1$. For $r=1,\ldots,R-1$ move from $y\ge rM-30b$ to $y\ge(r+1)M-30b$ by A on $Y=y-rM$. The effective cost is
$$
 A=R+c+1+q-r .
$$
For the first $L$ moves use three units blocks each. Thereafter use four. The largest effective cost in the first part of the schedule is at most $R+C_0+2L+O(1)<3b/50$, and in the second at most $4R+C_0-L+O(1)<b/10$.

For these translations $s(rM+Y)=r+s(Y)$ for $0\le Y<M$. For $-M\le Y<0$ the same calculation using $M+Y$ gives
$$
 s(rM+Y)=r+D+Y-D\lfloor Y/b\rfloor .
$$
Thus (2) is valid on both signs. An entry from above loses at most $4b$ by the original inequality for $y$. Throughout this schedule $Y>-60b$ whenever below $M$, so $y$ stays positive. The same reasoning applies if a restart occurs during the schedule, since it supplies $y\ge RM-1$.

**Middle part.** Through $q=b-R+1$ use B at pivot $(R-1)M$. The effective cost is $q+c+2\le(1-\xi)b$ for large $b$. The first part finished with $Y\ge M-30b$, and any fresh entry gives $Y\ge M-1$. Thus $y$ stays positive and at the end of this part $w\le2M$.

**Last $R-2$ units blocks.** Work directly with $w$. If the incoming ceiling is $rM$ with $2\le r<R$, use the excess $z=w-rM$ on nonnegative excursions. Each entry is at most $3b$ by the digit bound below $rM$. Since $s(j)\ge D-t$, $s(z)\le D+z/b$ and $r+c<0.03b$, the update satisfies
$$
 z'\le (1+1/b)z+0.03b+t .
$$
It suffices to start at $3b$ at local time zero. Iterating the affine bound gives at the end at most
$$
 3b(1+1/b)^b+
 b^2\big((1+1/b)^b-2+0.03((1+1/b)^b-1)\big)<M
$$
for large $b$, since $e-2+0.03(e-1)<0.8$. The same upper path covers all the intermediate values. Thus each block increases the required ceiling by at most $M$. At the end the bound is $RM$ as desired. This proves (4).

For later use, the coefficient argument of Section 3 of [OrderTwoReturn.md](OrderTwoReturn.md) gives
$$
 A_{C_0}(b^r)\le b^{6r}\quad(r\ge2),\qquad
 A_{C_0}(D(p+2))\le (R+1)b^p\quad(p\ge2). \tag{5}
$$
Indeed (4) gives the starting exponent 3. An increase by one in the coefficient takes an exponent $\ell$ to $2(\lceil3\ell/2\rceil+1)$, since $C_0+2<D$. In the induction at $b^r$ the excess over that pivot has coefficient at most $C_0+1$ with entry at most $Dr+C_0+1$. If this ceiling is at most $M$, use exponent 12 for the excess. Otherwise $r\ge b-1$ and, with $v=\lceil\log_b(Dr+C_0+1)\rceil$, the induction followed by one raise gives $18v+2\le r$. For the last bound in (5) use (4) or $6\lceil\log_b(D(p+2))\rceil\le p$ when $D(p+2)>M$.

## 3. From a local input to the next cube

Use a clock origin $C$ divisible by $b^3$, allowing $C=0$. Put $X=x-C$ and $i=C+j$. For $0\le X,j<b^3$ the prefix cancels, giving
$$
 X'\ge F(X)+1-\delta-s(j),\qquad X-j-\delta\equiv d_i .
$$
If $C>0$ and $-M\le X<0$, the complementary digits give at least the lower rule (2) at the origin, because the higher borrow supplies an additional positive multiple of $D$. We stop if $X\ge b^3$.

Write $j=hM+qb+t$. We use fewer than 40 values of the prefix $h$. For $Y=X-rM$ at $0\le r<b$, the effective cost in (2) is
$$
 A=\delta+h+q-r .
$$
The same translation as in Section 2 applies. At $r=0$ we use the higher-borrow observation for a negative $X$ if $C>0$. All downward entries in these applications lose at most $4b$, since $s(C+X)\ge s(C)-1$ and $s(j)\le 2D+40$ in the relevant range.

**First group of $M$ clocks.** We allow either of the following starts.

1. At $j=0,1,2$ we have $0\le X<b^3$. If $X<M$ the initial count $n$ is nonnegative, since $d_i\le6D/7$ and $j+\delta+d_i<D$. At the origin $C=0$ the count stays nonnegative in the first move by (3) with comparison cost $3b/50$. Even if the actual cost $A$ is slightly negative, $A+d_i>0$ since $d_i\ge D/7$. Thus the state stays nonnegative. Larger initial values are covered by downward entry if they come back below $M$.
2. At $C>0$ the start is at $j=q_0 b$ with $0\le q_0\le R+3$, $X\ge-30b$.

Use the schedule in Section 2, now for $R$ moves with $r=0,\ldots,R-1$. Use the first $L$ moves of three blocks each and then four blocks each. The maxima of $A$ are at most $\delta+R+2L+O(1)$ and $\delta+4R-L+O(1)$, within the bounds of A. Thus $X\ge RM-30b$ by the end of this short schedule. The rest of the group is covered by B with pivot $(R-1)M$, since $A\le\delta+D-R+1<(1-\xi)b$. Hence at the next multiple of $M$,
$$
 X\ge(R-d_*)M .
$$

**Successive groups.** If we have $X\ge(r-d_*)M$ with $r\ge R$ at the start of a group, begin at the lower pivot $(r-1)M$. Use A for up to $R$ moves with the same schedule. The initial local value is at least $(1-d_*)M$. The effective costs only decrease relative to the preceding bounds, apart from the bounded addition $h$. In particular the estimates still hold for large $b$. Stop at an actual hit of $b^3$. If the last target is $b^3$, A guarantees a hit, not just a final value near it. Otherwise repeat the retention estimate at the last completed level, increasing $r$ by $R-1$ per group. There is a hit in fewer than 40 groups since $R/b\to0.027$.

In this construction a start below $C$ can only be within the indicated error of $30b$ and any further fall before crossing $C$ is bounded by $60b$. Thus all the uses of (2) are valid. The passage reaches at least $C+b^3$ by clock $C+40M$.

## 4. Crossing between cubes

Suppose the state lies in a strictly higher $b^3$-block than its clock and is still below $E$. Let $k\ge3$ be their highest differing digit. Put $C$ equal to the next multiple of $b^k$ above the clock. Then $\nu_b(C)=k$ and $C+b^k\le E$. Follow the path up to clock $C$, stopping the passage earlier if the state reaches the right endpoint of the common parent block of length $b^{k+1}$. An early stop of this kind either reaches $E$ or again has the state in a strictly higher cube at a later clock.

Put $H=Dk$ and $r=C-x$. Before the boundary, while $r>0$, the variable $w=r-1$ at descending clock $u=C-i-1$ follows
$$
 w'\le F(w)+\delta-1-s(u),\qquad w\equiv u-\delta-d_i .
$$
Every entry from the right is at most $H+\delta$. Indeed while the state is in the common parent block and at least $C$, $s(x)=s(C)+s(x-C)$. The comparison advances through the negative of the original cycle, in its forward doubling order as $u$ decreases. This is one of the cycles in (4).

If $H+\delta\le M$, use (4) to give $r\le(R+1)M+1<b^k$ throughout. Otherwise put $p=\lfloor\log_b(H+\delta)\rfloor\ge2$ and subtract the pivot $b^{p+1}$ from $w$ on excursions above it. The new coefficient is $\delta\le C_0$, and the injection bound is $D(p+2)$. By (5),
$$
 r\le1+(b+R+1)b^p\le 1+(b+R+1)(H+\delta)<b^k .
$$
The last inequality holds since $k\ge b-1$ in this case. These estimates justify the adjacent-block formulas by first crossing and preserve nonnegativity through clock $C$.

If the state at that time is already at least $C+b^3$, go directly to the next passage. Otherwise write $X=x-C$ and $j=i-C$. We first obtain the second starting condition in Section 3.

* If $H+\delta>M$, while $r>0$ the update gives
  $$
   r'\le r+s(r-1)+\delta-H+s(j).
  $$
  In the first $3b$ steps the digit sums are $o(H)$ uniformly in $p$, since $r-1\le(b+R+1)b^p$ and $H+\delta\ge b^p$. Each positive-input step decreases $r$ by at least $H/2$. Hence $r\le0$ occurs by $j=3b$. A subsequent crossing to positive $r$ has $r\le\delta+s(j)$, which is less than $4b$, so we may start at $j=3b$ unless the next cube has already been reached.
* Otherwise put $U=R+2$. Start at $X\ge-UM$. For $j=qb+t$, $0\le q<U$, use successive pivots $C-(U-q)M$. For $r_0=U-q$ and $0\le Y=X+r_0M<M$, we have
  $$
   s(C-r_0 M+Y)=s(C)+D(k-2)-r_0+s(Y).
  $$
  For $-M\le Y<0$ the extra $D$ in the negative formula of Section 2 is again present. Thus the cost in (2) is
  $$
   A=\delta+q+r_0-D(k-2)=\delta+U-D(k-2)\le-9b/10 .
  $$
  Downward entries from above have size at least $M-4b$ in the local variable by $s(C+X)\ge s(C)-1$. The one-block version of A moves the lower bound forward by one pivot at each block with the same $30b$ allowance. It yields $X\ge-30b$ at $j=Ub$, or the next cube has been reached earlier.

Therefore Section 3 carries us to $x\ge C+b^3$ while the clock is still below that boundary. Throughout these passages the clock strictly advances, and there is no negative value. The conclusion follows by repeating the argument until $E$ is reached.

For completeness, a target below a cube is also covered from a start at $0,1,2$. During the first four periods of the unshifted comparison the count gains at least one per period when starting below $M$, unless an upper exit has already occurred. In the comparison from count zero the scalar satisfies $Z\le \delta+O(1)$ throughout these steps and $d_i\le6D/7$, so the floor vanishes. This reaches every target at most $3b$ before its deadline, since any target above the start exceeds $D/8$. Larger targets up to $M$ are reached in the first three units blocks by A. For $E=dM$ up to $40M$ the first $d$ moves suffice, taking at most $4db$ steps, and larger targets below $b^3$ are reached by the full passage of Section 3. This proves the theorem. $\square$

## 5. Actual delays at a large drift

For the same large radices put $H=\lfloor b/100000\rfloor$, $P=b^h$ and $d=P-Dh-1-H$. Start the actual orbit of $X\mapsto F(X)+d$ at any $0\le X\le Dh+1$ whose shifted residue $X+d$ belongs to one of the four cycles. Take $h$ sufficiently large after fixing $b$.

With the row convention of Section 4 of [OrderTwoCoefficients.md](OrderTwoCoefficients.md), there are at least $2H+1$ repeats before reaching assigned row $(2H+1)P+1$. Indeed at $X=qP+y$, $-P\le y<P$, the nonnegative coordinate in row $q=\ell P+t$ has update
$$
 y'=F(y)+\ell-1-H-s(P-1-t).
$$
All nonnegative portions remain at most $Dh+o(h)$ by the unrestricted reverse estimate of [Note 02](../../papers/BeyondTernaryRivers/BeyondTernaryRivers.tex), applied to the finitely many blocks for this fixed $b$. The entry at a sign change is at most $Dh+2H+1$. Thus no row is skipped.

For $y<0$, the variable $w=-1-y$ on clock $q-1=\ell P+j$ satisfies
$$
 w'=F(w)+1+H-\ell-s(j),\qquad
 w-j-(\ell-H)\equiv-(X+d)\pmod D.
$$
When $w'$ reaches $P$, the row is repeated. As $d>0$ and there are no skips, the path visits assigned row $\ell P+1$ for each $0\le\ell\le2H$. If the coordinate is nonnegative there, its first surviving nonnegative output is $o(h)$ and the next is negative. The negative comparison therefore begins at $j=0,1$ or 2. The cycle list is closed under negation and doubling. Apply the theorem with $\delta=\ell-H$ and target $P$. This forces a repeat in each disjoint row range $[\ell P+1,(\ell+1)P]$.

This common lower bound on the actual delay applies to every phase in the four cycles. It gives no equality between their total delays.
