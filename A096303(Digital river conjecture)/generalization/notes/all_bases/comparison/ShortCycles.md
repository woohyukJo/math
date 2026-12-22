# Return through every power for all periods up to six

Let $D=b-1$, $M=b^2$, $s=s_b$ and $F(x)=x+s(x)$. For a fixed nonzero rational doubling cycle $(\alpha_i)$ of period $l$, take radices with $d_i=D\alpha_i$ integral. At every step require
$$
 x_{i+1}\ge F(x_i)+1-\delta-s(i),\qquad
 x_i-i-\delta\equiv d_i\pmod D. \tag{1}
$$
The phase list may begin at any rotation. The inequality permits nonnegative boosts that are multiples of $D$.

**Theorem.** For every sufficiently large radix, every doubling cycle with $2\le l\le6$ and every integer $|\delta|\le b/100000$, let $E=d b^n$, $1\le d\le D$. A start in $[0,E)$ at clock 0, 1 or 2 reaches at least $E$ by clock $E$ with no intervening negative value. This also holds from any clock divisible by $b^3$ with state at least its clock and below $E$.

The period bound includes the length-six cycle of denominator 9, but the large-radix hypothesis does not give that assertion at $b=10$. The result is a comparison theorem. It does not imply that the original river has exactly one class on each of these cycles.

This note extends [the four-family proof](FourCycleFamilies.md). We use the scalar-walk estimates and changes of coordinates proved there. Two refinements are important.

* At the end of a descending block the state can require several units blocks to pass one level of width $M$. We exploit the whole passage time.
* During an ascent we need only gain more than the maximum subsequent loss.

## 1. Short tests on a rational step function

Use $p,V,\theta$ as in [CycleThreshold.md](CycleThreshold.md) with $V$ extended by $V(t+1)=V(t)+1$. Define
$$
 I(t)=\int_0^t\frac{ds}{V(s)}\quad(t\ge0),\qquad
 g=I(1/2)-I(\theta)-1/2 .
$$
On $0\le t\le1$ the function $V$ is determined by the ordered breakpoints $1-\alpha_i$. In particular $I(1/2)-I(\theta)-1/2$ is the maximum of $I(t)-I(\theta)-t$ over $t\ge0$.

For a real start $z$ use the following upper value $f(z)$ for one scalar block, after dividing by $b$ and making the seam subtraction. If $V(z)>0$ solve
$$
 \int_z^{1+f(z)}\frac{ds}{V(s)}=1 .
$$
If $V(z)\le0$ set $f(z)=z-1$. This is an upper bound even if the true scalar decreases. In each case the upper comparison is valid with an $o(1)$ error when the input is at most $z+o(1)$ in scaled units. For positive speed use the passage-time estimate of the four-family proof and approach a breakpoint from the right. For nonpositive speed the adjacent integer increments are nonpositive just to the right. Monotonicity in the initial scalar gives the general upper bound.

A **forward test** $(k,a)$ is successful if
$$
 f^j(a)<a-1\quad\text{for some }1\le j\le k,
$$
using strictly decreasing iterates through that point. We use $0<a<1/8$. By Section 1A of the four-family proof, a successful test allows the comparison to gain one level of width $M$ in $k$ blocks of $b$ clocks at effective costs at most $ab$. The error $30b$ at the two ends, the bound $60b$ on any intervening fall, and the initial omission of at most two inputs are as in that proof. At an unshifted starting origin even a slightly negative cost is allowed when the count is nonnegative and the residues offset that cost. This is the case here since all $\alpha_i$ lie in $[1/63,62/63]$.

A **reverse test** $(j,u)$, $|u|<1/20$, uses the numbers
$$
 \begin{aligned}
 H_1&= I^{-1}\big(I(1/2)+1/2+u\big)-1-u,\\
 H_{r+1}&= I^{-1}\big(I(u+H_r)+1\big)-1-u .
 \end{aligned} \tag{2}
$$
We require $0<H_1\le\cdots\le H_j<1$ and $u+H_1>0$.

Here is the reason for (2). In the lower comparison (2) of the four-family proof suppose that $Y$ starts at least at $M-4b$, possibly part way through a units block. Suppose also that all effective costs are at most $(1+u)b$ and at least $-2b$. There is no drop to zero in $j$ units blocks, counting the first partial one. At a downward crossing use the same entry bound. In fact put $A=\lceil(1+u)b\rceil$ for comparison. At local time $t=\tau b$ the scalar starts at most at $(u+\tau)b+O(1)$. If $u+\tau\ge0$, its maximum endpoint on this shorter block is bounded by $(1+u+H_1)b+o(b)$, since
$$
 I(u+\tau)+1-\tau\le I(1/2)+1/2+u.
$$
If $u+\tau<0$ we may begin at 0 instead, provided $I(1/2)+1/2+u>1$. This last inequality holds in our tables since $I(1/2)+1/2+u=1+I(\theta)+g+u$ and $I(\theta)\ge\theta>1/25$, $u\ge-1/125$.

The resulting lower count is $(1-H_1)b-o(b)$. Use it at the next start, allowing a bounded roundoff, to obtain $(1-H_2)b-o(b)$ and so on. The actual lower count is bounded below by the minimum of the two proposed endpoint counts during each block. This follows from (3) of the four-family proof and its monotonicity in the incoming count and cost. In particular the position stays strictly positive. A later downward entry below $M$ is covered by the first line of (2) on a shorter suffix.

Equivalently, on the **original reverse clock**, a fresh excess of at most $3b$ at a pivot takes more than these $j$ blocks to reach $M$. Indeed complement the excess $z$ by $Y=M-1-z$. The two phases change sign under complementation. We will always choose the cycle in (2) to be the one **after** that sign change.

## 2. Sufficient inequalities

Let $\beta=2/100000$. Choose positive $\rho,\omega<1/20$ and two finite lists:
$$
 (\lambda_i,k_i,a_i)_{1\le i\le v},\qquad
 (\mu_i,j_i,u_i)_{1\le i\le w}.
$$
The multiplicities $\lambda_i,\mu_i$ are positive reals, with $\lambda=\sum\lambda_i<1/20$. The block counts $k_i,j_i$ are positive integers. Each test in Section 1 must succeed. We use the strict inequalities
$$
 \begin{aligned}
 &g<\omega-\beta,\qquad
 \sum\mu_i<\rho<\lambda,\qquad
 \sum j_i\mu_i>\omega,\\
 &\rho+\beta+\sum_{i\le t}(k_i-1)\lambda_i<a_t
      \quad(1\le t\le v),\\
 &-\omega+\beta+\sum_{i\le t}(j_i+1)\mu_i<u_t
      \quad(1\le t\le w).
 \end{aligned} \tag{3}
$$
The tables also have $0\le g<1/20$, $1/25<\theta<1/5$ and satisfy the first-part length restriction $\rho+\sum k_i\lambda_i+\omega<1$.

### 2.1. The descending clock

Put $R=\lceil\rho b\rceil$, $C_0=\lfloor\beta b\rfloor$. Use the reverse comparison of Section 2 of the four-family proof but only with the cycle **negative** to the one currently being proved. We obtain
$$
 A_{C_0}(M)\le(R+1)M . \tag{4}
$$
The coefficient and prefix convention is unchanged. On one descending block of length $M$ put $y=(R+1)M-1-w$, where $w$ is its state. At its start $w\le RM$ is allowed and every restart has $w\le M$. Thus $y\ge M-1$ at a full block start and $y\ge RM-1$ at a restart. The complement follows the chosen positive cycle.

Begin with the spatial pivot $rM$ for $r=1$. Advance it one level at a time, using up to $\lceil\lambda_i b\rceil$ forward tests of type $i$ in the listed order. Stop when the position is bounded below by $RM-30b$. Only $R-1$ moves are needed, available by (3). With $q$ the increasing units-block number and $c\le C_0$ the effective reverse coefficient, the local comparison cost is $R+c+1+q-r$. In any move of type $t$ it is at most
$$
 b\left(\rho+\beta+\sum_{i\le t}(k_i-1)\lambda_i\right)+O(1)
$$
since the premium in clock blocks over each spatial advance is $k_i-1$. The strict forward inequalities of (3) suffice. All digit formulas on either sign and the bounds on downward entries are precisely those in the four-family proof.

Reserve the last $\lceil\omega b\rceil$ units blocks. Up to this suffix retain the level at pivot $(R-1)M$ using Section 1B of that proof. To adapt its constants choose
$$
 g<\zeta<\xi<\omega-\beta,\qquad
 \xi-\zeta<\theta/2 .
$$
The comparison cost $q+c+2$ is at most $(1-\xi)b$ before the suffix. The retention proof uses only $\zeta-g>0$, $I(\theta)>\xi-\zeta$ and $J(\theta-\xi+\zeta)>1$. It ensures $w\le2M$ on entering the last part. A restart before the suffix satisfies the late downward-entry bound for retention as well.

On the reserved suffix advance an upper pivot for $w$ from $2M$ by one level per group of $j_i$ units blocks, using up to $\lceil\mu_i b\rceil$ groups of type $i$. The last group can be truncated. From a starting bound $w\le rM$, downward complementation at $(r+1)M$ gives the effective cost $r+1+c+q$. In a group of type $t$ this is at most
$$
 b\left(1-\omega+\beta+\sum_{i\le t}(j_i+1)\mu_i\right)+O(1).
$$
When $w$ crosses up from below $rM$ the excess is at most $3b$. The reverse tests therefore give $w<(r+1)M$ throughout the group. The strict inequalities in (3) supply enough blocks and keep the last pivot at most $RM$. This proves (4).

The larger reverse bounds (5) of the four-family proof follow with this value of $R$ by the same coefficient increase. No uniformity over cycles outside the one under consideration is needed.

### 2.2. The ascending clock and high carries

At a carry between different blocks of size $b^3$ apply Section 4 of the four-family proof with (4). It uses only the negative cycle in that estimate. In particular, before starting the climb at the new clock origin we need to allow at most $R+3$ initial units blocks to recover the earlier deficit. The one-block comparison there uses $V(-9/10)<0$, which follows since a binary one followed by a zero supplies a member in $(1/2,3/4)$. The most negative recovery coefficient is harmless by the last paragraph of Section 1A of that proof.

Within the next cube use the forward list for all $S_b=\sum_i\lceil\lambda_i b\rceil$ moves, starting with pivot zero. In each group of $M$ clocks the cost for a local excess is $\delta+h+q-r$, where $h$ is the group number. For bounded $h$ the same forward inequalities apply, since the initial delay is at most $R+3$ and $|\delta|\le\beta b/2$. At an unshifted starting clock the initial count is nonnegative by the residue bounds. The first target at or above the next cube stops the construction.

The new point is how to keep a gain to the end of a group. Suppose the last completed spatial target is $rM<b^3$. At that point $X\ge rM-30b$, with $X$ the state relative to the cube origin. From now to the group end follow
$$
 w=rM-1-X
$$
when $w\ge0$. With remaining reverse clock $u=M-1-(qb+t)$, one obtains
$$
 w'\le F(w)+\delta+h-r-s(u),\qquad
 w\equiv u-(\delta+h-r)-1-d_i\pmod D .
$$
Every entry is at most $3b$ or the initial $30b$, below $M$. Hence (4) keeps $w\le(R+1)M$, and $X\ge(r-R-1)M-1$. This also proves by first crossing that $X$ remains positive during this part. The coefficient is at most $C_0$ for any fixed number of groups and sufficiently large $b$.

The next group can therefore begin at pivot $(r-R-2)M$. Each complete group gains at least $S_b-R-2$ levels. This is a positive fraction of $b$ by (3), so the number of groups used before a cube is reached is bounded independently of $b$. All cost estimates using bounded $h$ are thereby justified, and the clock remains within the cube. Continuation across any number of higher carries follows as in the earlier proof. For targets below $M$, the first bounded number of periods gains enough counts to reach all targets at most $(\max k_i)b$. This uses the vanishing floor at the beginning of the comparison from count zero, since $1-\alpha_i\ge1/63$. The first move reaches $M$ within $(\max k_i)b$ clocks. A target of $d$ levels of width $M$ is reached within $d(\max k_i)b$ clocks for $d\le S_b$, and for larger $d$ the bounded number of full groups suffices. This proves the theorem subject to the rational tests.

## 3. The finite rational inequalities

In this table **all real parameters** are given in units of $1/100000$. The block counts $k_i,j_i$ are actual integers, not scaled. Each list preserves its written order.

| Group | $\rho$ | $\omega$ | Forward $(\lambda_i,k_i,a_i)$ | Reverse $(\mu_i,j_i,u_i)$ |
|---|---:|---:|---|---|
|A|1400|4050|(1450, 4, 6000)|(1355, 3, 1500)|
|B|700|2550|(750, 5, 4000)|(640, 4, 1000)|
|C|1490|4420|(600, 3, 3000) (910, 4, 5500)|(1475, 3, 1500)|
|D|1330|3900|(1040, 3, 3500) (310, 4, 4500)|(1305, 3, 1500)|
|E|1110|3930|(680, 3, 2500) (340, 4, 3500) (100, 6, 4000)|(620, 4, $-800$) (485, 3, 1200)|

For example in group E, the successive forward left sides of (3) are 2472, 3492 and 3992 in the table units. The reverse ones are $-828$ and 1112. The total forward and reverse multiplicities are 1120 and 1105, and the reverse groups cover 3935 units of clock length. These comparisons use $\beta=2$ in the table units.

For the next table $G=\lceil10^5g\rceil$. Each parenthesized list in the last two columns gives the iterates of one test in order. Those entries are the **ceilings of 1000 times the exact rational values**. The forward lists stop when the target inequality first holds. The rounded numbers are provided for checking the inequalities, and are not inputs to subsequent steps.

To reproduce a row, list the fractions $1-\alpha_i$ in increasing order. The successive heights of $V$ start at $1-p$ and go up by $1/l$ each time. A segment of length $d$ and height $h>0$ uses $d/h$ units of the integration time. This is the only arithmetic in $I$, its inverse and $f$, with $V(t-1)=V(t)-1$ for the negative intervals. For example the row $1/9$ uses the breakpoints $1,2,4,5,7,8$ divided by 9, and $p=1/2$. One obtains $\theta=433/5040$, $g=11/280$ and the forward and reverse lists
$$
 \left(\frac{103}{12600},-\frac{677}{4725},-\frac{1669}{3150},-\frac{4819}{3150}\right),
 \quad
 \left(\frac{2248}{14175},\frac{20633}{64800},\frac{1224299}{1663200}\right).
$$

| Cycle | Group | $G$ | Forward iterates | Reverse iterates |
|---|---|---:|---|---|
|$1/3$|A|0|(-153, -640, -1640)|(175, 220, 367)|
|$1/7$|A|1191|(-52, -292, -1292)|(165, 233, 401)|
|$3/7$|A|2381|(-93, -637, -1637)|(153, 318, 799)|
|$1/15$|A|1889|(4, -120, -351, -1351)|(147, 226, 411)|
|$1/5$|A|2667|(-60, -383, -1066)|(168, 311, 720)|
|$7/15$|A|3778|(28, -133, -816, -1816)|(137, 318, 785)|
|$1/31$|B|2270|(-8, -102, -309, -1309)|(128, 202, 367, 773)|
|$3/31$|A|2973|(-17, -205, -645, -1645)|(163, 292, 640)|
|$5/31$|A|1275|(-79, -385, -1385)|(174, 248, 464)|
|$7/31$|A|3979|(-8, -244, -842, -1842)|(159, 331, 800)|
|$11/31$|A|2259|(-103, -594, -1594)|(166, 303, 767)|
|$15/31$|D|3871|(-4, -234, -1034) (26, -54, -525, -1525)|(124, 299, 728)|
|$1/63$|B|2462|(15, -39, -140, -473, -1473)|(115, 192, 359, 751)|
|$1/21$|A|3213|(16, -91, -315, -1107)|(154, 276, 596)|
|$5/63$|A|2025|(-31, -232, -665, -1665)|(165, 253, 489)|
|$1/9$|A|3929|(9, -143, -529, -1529)|(159, 319, 737)|
|$11/63$|A|2489|(-71, -418, -1418)|(171, 303, 717)|
|$13/63$|A|2699|(-64, -398, -1139)|(172, 306, 710)|
|$5/21$|C|4388|(-60, -397, -1223) (31, -59, -395, -1220)|(149, 325, 782)|
|$23/63$|A|3549|(-24, -361, -1028)|(157, 327, 822)|
|$31/63$|E|3861|(-8, -209, -1042) (24, -11, -235, -1068) (38, 32, 16, -41, -443, -1276)|(98, 192, 434, 982) (111, 266, 641)|

In every row $\theta>1/25$. All inequalities of (3) hold, and every test in both lists succeeds. To see that the cycle list is complete, the number of points whose period divides $l$ in $[0,1)$ is $2^l-1$, by $(2^l-1)x\in\mathbb Z$. Removing the shorter periods gives respectively $1,2,3,6,9$ cycles of exact periods $2,3,4,5,6$. The listed fractions are the least members of distinct cycles with precisely these counts. This completes the proof. $\square$

**Consequence for actual rivers.** The count of Section 5 of [FourCycleFamilies.md](FourCycleFamilies.md) applies verbatim with the new period range. Negation preserves the period, so the chart remains covered even when it changes cycles. For drift $b^h-Dh-1-\lfloor b/100000\rfloor$ and $h$ sufficiently large at fixed $b$, both the uniform delay and the impossibility of separating phases by the mere presence or absence of a repeat in those blocks hold for every period from two through six.
