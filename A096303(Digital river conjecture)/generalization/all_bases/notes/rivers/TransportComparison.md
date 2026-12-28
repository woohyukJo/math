# The meeting criterion from exact cost transport

**Status.** Hand proof candidate with rational certificates. The proof below applies to every nonzero label using bounds on real intervals. It has not been formalized in Lean.

**Theorem.** For every integer $b\ge2^{48}$ write $D=b-1=2^\alpha m$, $m$ odd. Let $e\ge0$ be an integer and put $T_e(x)=x+s_b(x)+e$ for nonnegative integers with $x+e>0$. Then
$$
   \boxed{\qquad \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
                   \quad\Longleftrightarrow\quad
              \exists l\ge0:\ x+e\equiv2^l(y+e)\pmod m .
                   \qquad}                                        \tag{1}
$$

Use [CentralComparison](CentralComparison.md) above and including $2^{56}$. In the rest of this proof $2^{48}\le b<2^{56}$. The change to the integer comparison is to keep the effective cost $(\delta+t-X)/(b-1)$ at every input. Its exact translation in [TransportCost](../comparison/TransportCost.md) removes the need to choose a time cutoff at each scale. A single long comparison now suffices on the middle interval of zero velocity.

## 1. The first width and the choice of scale

Fix any nonzero label, take the stable lift of its negative modulo $D$ and write $\mu$ for the uniform measure on the fractions of this cycle. Let $\ell$ be its period and $P=b/\ell$. Use $f_i,p_i,q_i,\Lambda$ of [RotationIteration](../comparison/RotationIteration.md) at $\mu$, and write
$$
   d_i=1+p_i-q_i,\qquad
   \lambda=1-\sup_z\int\{z+x\}\,d\mu(x),\qquad \omega=\lambda+\Lambda .
$$
The $d_i$ in this note denote widths. We use $a_i$ for the actual integer phase representatives.

We first record a bound at every such cycle:
$$
       \omega\ \ge\
       \max\{1/112,\ \min(d_1,1/24),\ d_1-1/12\}.                 \tag{2}
$$
The first bound is [BinaryWidth, (1)](../comparison/BinaryWidth.md). For the others write $H_0=\tfrac12\int\|x\|\,d\mu$, $J=H_0/(1+2H_0)$, $g=1-q_1$ and $\theta=p_1$. As in [RelativeWidth, Section 1](../comparison/RelativeWidth.md),
$$
       g\le J-\theta/2,\qquad
       \omega\ge\lambda-g,\qquad \omega-d_1\ge\lambda-2J .
$$
A minimizing representative $z$ for $\lambda=\min_z\int\{z-x\}\,d\mu$ with $z\le1/2$ gives $\lambda\ge\min(2H_0,1/4)\ge2J$ by that proof.

For $z>1/2$ put $\eta=1-z$. If $\eta\ge1/15$, BinaryWidth gives $\lambda\ge1/6$. Use $J\le1/8$ to obtain both bounds. Otherwise $l=\lceil\log_2(1+1/\eta)\rceil\ge5$, and $u=\lambda+\eta\ge\max(2H_0,1/l)$ in that note. Thus
$$
  \omega-d_1\ge \frac{u^2}{1+u}-\eta
                >\frac1{l(l+1)}-\frac1{2^{l-1}-1} .
$$
This is positive from $l=7$ onwards. At $l=5,6$ it is greater than $-1/12$, and $\omega\ge u-\eta-u/(2+2u)>1/24$. This proves (2).

Choose the terminal order $k$, the normalized cost allowance $\varepsilon$ and a smaller margin $\tau$ as follows, in millionths where indicated. Write $g_*$ for the least of the first fast coefficients $g_i$ on the rotation orbits. The column $\gamma$ gives $g_*/b>\lambda-\gamma$.
$$
 \begin{array}{l|c|r|r|c|c}
   &k&10^6\varepsilon&10^6\tau&\omega\text{ at least}&\gamma\\\hline
  P\ge2^{21},\ d_1\le0.03&5&45&10&(2)&0.000005\\
  P\ge2^{21},\ d_1>0.03&6&130&25&(2)&0.000005\\
  2^{18}\le P<2^{21}&6&225&25&0.108&0.00056\\
  2^{14}\le P<2^{18}&6&1200&25&0.28&0.00056\\
  P<2^{14}&6&2050&25&0.396&0.020
 \end{array}                                                       \tag{3}
$$
The fast bounds and last width follow from [SlopeAverage](../comparison/SlopeAverage.md). For the two middle widths use (3) of CentralComparison with smoothing lengths $0.267$ and $0.095$, respectively, and $\Lambda\ge-1/8$.

## 2. What the two comparisons will give

Set
$$
 p=p_{k-1},\quad q=q_{k-1},\quad d=d_{k-1},\quad
 \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\quad
 \delta_+=\lceil b(p+\varepsilon)\rceil,\quad C=1-\delta_- .
$$
At cost $\delta$ the ordinary comparison is $x'=x+s_b(x)+1-\delta-s_b(i)$ with $x-i-\delta\equiv a_i\bmod D$. We will prove the common early exit of [WeightedBridge](WeightedBridge.md) at $C$ and the linear peak bound at $1-\delta_+$. For the exact finite-peak thresholds $c_i$ and $c=\min_i c_i$, this implies
$$
  2-\delta_+\le c_i\le C,\qquad C-c\le b(d+2\varepsilon)+1,\qquad
         g_*-c>b(\omega-\gamma-d-\varepsilon)-2 .                 \tag{4}
$$
At all choices in (3), $d<0.000822$ by the descent calculation in [CentralCosts](../comparison/CentralCosts.md), using initial width $0.03$ for $k=5$ and $13/72$ for $k=6$.

Here are details of the weight check for [WiderGap](WiderGap.md). Use $r=\exp(-u/b)$. On the first two rows subdivide the possible first width, starting at zero and using the following successive upper endpoints:
$$
 \begin{array}{c|l|c}
  k&\text{upper endpoints}&u\\\hline
  5&0.010,0.012,0.015,0.020,0.025,0.030&32.4/\omega_0\\
  6&0.090,0.130,0.140,0.153,0.166,13/72&34/\omega_0 .
 \end{array}
$$
Use the right side of (2) at the **left** endpoint for $\omega_0$ and run the width bound through index $k-1$ from the **right** endpoint. On the other three rows use $u=333,135,94$ respectively. Put $U=C-c+N+1$, $W=C-c+2$ with $N\le3\cdot56^2$ as in [CircularReturns](CircularReturns.md). The [certificate](verify_transport_comparison.py) gives
$$
 \begin{split}
 L_r\le 1+b/u &< r^{-(g_*-c)},\\
 U\log(1/r)&<0.475,\qquad
                 \exp(0.475)+0.001<1+\exp(-0.475) .
 \end{split}                                                       \tag{5}
$$
It uses $2^{56}$ in the first line and $2^{48}$ for the rounding terms. Thus $r^{-U}+r^b<1+r^W$ by $W\le U$ and $u\ge90$. Also $U+W+2\le b$, $C\le\lceil b/3\rceil$, $c+D-1\ge\lceil b/2\rceil+8$ and $\max_i g_i-c<0.68b$, using the upper bound $\lceil b/2\rceil+8$ on the fast coefficients and $-1/8\le\Lambda\le1/6$ as in CentralComparison. This verifies the fixed-base implication from the two claims.

## 3. Cost bounds at every preceding order

Use the signed rules of TransportCost with the effective cost $H$ of its (1). The period assertion we need is (4) of that note, with $|A|\le1.19+1.01(k-1-j)$ at $2\le j<k-1$. At $j=k-1$ use just
$$
                         p-0.003\le A\le p+1+0.003 .                \tag{6}
$$
We also require a lower displacement of at least $n-1.001$ on $n$ complete periods if $H\le-0.8$ there.

At index two use
$$
 \eta_2=\begin{cases}12/P+20000/b&P\ge2^{14},\\
                            0.00170&P<2^{14}.\end{cases}
$$
This follows from Section 4 of TransportCost with $V\le6.25$, or Section 2 of SlopeAverage since $|A|\le4.23$. For $3\le j<k$ put $V=3.2+1.01(k-1-j)$ and take the following entries $(K,10^8\theta)$:
$$
 \begin{array}{c|rrr}
   &j=3&j=4&j=5\\\hline
  k=5 &(90,152)&(550,284)&\\
  k=6 &(90,187)&(1270,567)&(3650,730).
 \end{array}
$$
Choose $h=3\theta$ and
$$
               \eta_j=\eta_{j-1}+6.02\theta+20/b .                 \tag{7}
$$
For the Lipschitz and oscillation estimates of TransportCost use its bound $\max(3.01,2.01+|A|)$. This is at most $V$ by the stated domains. They suffice because (6) has $|A|<1.17$, and each domain only needs to contain the preceding interval enlarged at both ends by $1+2\theta<1.01$.

For $j<k-1$ the required drop (7) of TransportCost at $\theta/16$ follows from the directed bounds of CentralCosts at radii $2^{-24}$ for $j=3$, $2^{-22}$ for $j=4$. For the last comparison put $i=k-3$. Its arguments at a time seam lie in $[p-1-0.004,p+1+0.004]$ by (6). Use the proof of Section 3 of CentralCosts at these arguments with the following replacements.
* For opposite signs the lower magnitude at $\theta/32$ from [VelocityBounds](../comparison/VelocityBounds.md) is at least $1/K$, using radius $2^{-24}$ at $k=5$ and $2^{-23}$ at $k=6$.
* For two positive velocities the difference is at least $\min(1,\omega-0.004)>1/250$.
* For two negative velocities the first argument is at most $q_i+d_i+0.004$. The integral test (2) of CentralCosts gives $-f_i(q_i+d_i+0.004)\le1/3$ at both choices of initial width above. At the larger argument use the same directed lower bound at $15/8$ as there, greater than $1/2$ at $i=2$ and $3/8$ at $i=3$.

Thus (6) only uses the stated drop at central costs. For the special lower assertion take $A=-0.55$ and $\theta=1/4096$ at $j=k-1$. The global drop $1/28000$ at radius $2^{-30}$ suffices, and the needed tolerance in (7) is below $0.25$. The line at $-1/2$ in [RotationStep](../comparison/RotationStep.md) gives $f_{k-2}(-0.55)\ge1$. This proves the additional assertion. The same preceding domains apply.

The checks verify (6)–(7) of TransportCost in every case. In the order of (3), the ordinary final shifts $\eta_*=\eta_{k-1}$ satisfy
$$
             10^6\eta_*\le32,96,136,822,1790,\qquad
             \eta_*+\tau<\varepsilon,\qquad
             \eta_*+0.08\varepsilon+\tau/4<\varepsilon .             \tag{8}
$$
The inequalities involving the margins use the unrounded shifts.

## 4. The cost of a single period

Take $B=b^k$, $M=B/b$, $\rho=\tau/32$. We use the ordered envelopes of [EffectiveTail, Section 1](EffectiveTail.md), with truncation at the target on the lower side. On $[-B,B)$ the signed digit sum is between $-1$ and $kD$, so the selected arguments differ by at most $kD+1$. In a period of length $M$ with reduced cost of magnitude at most $2b$ the increment is at most $11b$ in magnitude. Indeed the optimized value of $w+S_k(w)-x$ lies between $-1$ and $kD$ by using $w=x$ as one option. The shorter clocks during the initial climb satisfy the same bounds. Translation in (2) of TransportCost preserves both bounds at all the intermediate orders.

For each $3\le j\le k$ take $v_j$ to be the reciprocal of the rounded-up reciprocal speed at index $j-2$ of VelocityBounds, using the dyadic radius $2^{-20}$ at $k=5$ and $2^{-19}$ at $k=6$. These radii are at most $\tau/8$. By [PeriodBarrier, Section 1](../comparison/PeriodBarrier.md),
$$
     f_{j-2}(p_{j-2}-\tau/8)\ge v_j,\qquad
          f_{j-2,-}(q_{j-2}+\tau/8)\le-v_j .
$$
Use $v_j\ge 1/L_0$ with $L_0=2600$ for $k=5$, $13000$ for $k=6$. Write
$$
 G_j=v_j\tau/32,\qquad G=\tau/(32L_0),\qquad
 E_j=\frac{1.001(d_{j-2}+0.001)/(\tau/4-3/b)+150}{b}.
$$
At every row of (3) the width bounds and the checks give
$$
              E_j<G_j/2,\qquad E_j<\tau/512,\qquad 150/b<G/16.     \tag{9}
$$
These errors use the actual lengths of the intervals of nonzero velocity. In Section 5 of TransportCost we can use $h=\tau/4$ for any nondecreasing reference argument of Lipschitz constant at most three contained in
$$
             [p_{j-1}-0.001,p_{j-1}+1]
        \quad\text{or}\quad [p_{j-1},p_{j-1}+1+0.001].
$$
Indeed the length outside the open zero interval is at most $d_{j-2}+0.001$ by the nesting of the thresholds. For a constant argument the corresponding error bound is $150/b$. At $j=k$ all displayed arguments fit (6).

In particular consider an ordinary lower period with effective cost
$$
                   H\le q-1-\varepsilon+\tau/8
                        \le p_{j-1}-\eta_* -7\tau/8 .               \tag{10}
$$
Take a starting scaled height $x_0\ge0$ and use the concave inverse-time reference $Y_0$ from zero at cost $p_{j-1}-r$, with input $f_{j-2}$. Start with $r=\tau/4$. Once $x_0\ge0.001$ we may instead take $r=0.001$. The argument $z=p_{j-1}-r+t-Y_0(t)$ is nondecreasing and $3$-Lipschitz. Indeed $f_{j-2,-}(p_{j-1}-r)\le1-\omega+r<1$ by GeometricThreshold. Until reaching the target, use $m=0$ in (2) of TransportCost. On the adverse strip $0\le x_0+Y_0-X\le\tau/64$ we have
$$
              H+t-X\le z-\eta_{j-1}-\tau/4,
$$
since $r-x_0\le\tau/4$. The integral bound just proved therefore gives
$$
              X(t)\ge x_0+Y_0(t)-E_j-u                             \tag{11}
$$
if starting at time $u\le G/16$ of the period with height $x_0$. Apply it from the last contact or initial time, using $Y_0(u)\le u$ and (9). All estimates hold up to the first exit, including the last step.

The gain of the reference at time one satisfies
$$
             Y_0(1)\ge \frac{v_jr}{2+v_jr}.
$$
As in Section 3 of PeriodBarrier, the reciprocal-time integral on a unit interval at this cost is at least $1+v_jr/2$. Use the first half of the added interval at the left, where $f_{j-2}\ge v_j$, and the nonpositive velocities at the removed right interval. This proves the inequality by the initial-segment average. For $r=\tau/4$ the gain is greater than $3G_j$. Through time $\tau/16$ the reference speed is at least $v_j$, so by concavity $Y_0\ge2G_j$ from $\tau/16$ on. Each full period gives at least $G_j$ until height $0.001$ is attained at a period start. For $r=0.001$ the net gain is at least $v_j/4000$ by (9) and the same formula. An initial positive period thus leads through the entire unit within
$$
          L=10+0.001/G+4000L_0<b\tau/32                            \tag{12}
$$
periods, provided a negative output is excluded in the early part of the first period. In later periods either the gain already exceeds the error in (11), or the beginning height is at least $0.001$. The bound (12) keeps the prefix cost small enough in (10).

## 5. The initial passage

Use the proof of Section 2 of EffectiveTail with the following details. At $\delta_-$ start at any clock through $I=\lceil\log_2(2b)\rceil+4$ with nonnegative count in $x_i=i+\delta_-+a_i+D n_i$. Use intermediate targets $(1-\xi_j)b^j$, where
$$
       \xi_2=0.002\varepsilon,\qquad
       \xi_j=(0.065+0.005(j-3))\varepsilon\quad(3\le j\le k).
$$
At $j=k$ take target $B$ itself. The widths before that order allow the envelope adjustment at the inputs. Before reaching such a target $S_j$ agrees with the ordinary digit sum on the chosen nonnegative arguments. A translated period begins at clock zero with the digit weight of the removed prefix added to the cost. Up to $L$ periods this adds at most $L$ by (12). The $4/D$ difference in (1) of TransportCost therefore leaves (10) valid. The initial omission at every order is at most $70/b<G/16$ in scaled time.

At order two the first quarter is protected by the exact count calculation of EffectiveTail since $i+\delta_-<b/2$. Use (8) of TransportCost against the same positive reference at $p_1-\varepsilon/3$. The error $E_2$ and argument allowance $s$ can be taken as
$$
 (E_2,s)=\begin{cases}
 (1/(4P)+200/b,\ 3/P)&P\ge2^{14},\\
 (1020/\sqrt b+200/b,\ 1/2500+2/b)&P<2^{14}.
 \end{cases}                                                       \tag{13}
$$
In the first case the reference argument is $3$-Lipschitz by the geometric bound. In the second use Section 2 of SlopeAverage. For all rows $E_2<0.03\varepsilon$, $s<\varepsilon/4$. On the adverse strip from zero to $\varepsilon/16$ use that reference argument minus $s$ in (8) of TransportCost. It dominates the actual argument by the first inequality in (10), since $q-1\le p_1$ and the full $\varepsilon$ is available here. The unit shift of $f_0$ gives reciprocal-time integral at least $1+\varepsilon/6$ as in [ThirdMargin, Section 4](../comparison/ThirdMargin.md). The end gain exceeds $\varepsilon/7$, and by concavity the gain after the first quarter is at least $\varepsilon/28>E_2+70/b$. The first quarter and this bound exclude negative outputs. Subsequent periods gain at least $\varepsilon/32$ up to the target, within (12).

At $j\ge3$ use induction. The preceding target was reached by $\tau b^{j-1}/16$, or the starting height was already sufficient. By (11) a negative output at local times $\ge\tau/16$ of the first period is impossible. An earlier negative output would require a downward crossing in the preceding order from $1-\xi_{j-1}$ to $1-\xi_j$. On this strip the digit prefix costs at most $\tau b/16+1$. At preceding order two use the affine argument $\Lambda-1+t-\varepsilon/4-s$ in (8) of TransportCost, in local time. It dominates the actual argument since
$$
                \tau/16+0.08\varepsilon+s+6/b<3\varepsilon/4 .
$$
Its lower velocity is at least $\varepsilon/8$ by [LinearMargins, (3)](../comparison/LinearMargins.md). At each higher preceding order the right side of (2) of TransportCost is at most
$$
                 \Lambda-\varepsilon+\tau/16+0.08\varepsilon+6/b
                      <\Lambda-\eta_*-\tau/8
$$
with $m=0$, by (8). Apply a single group of its preceding order at constant cost $\Lambda-\tau/8$, using the integral comparison directly without the extra $h$ for a varying argument. The two partial end blocks and the one group cost at most $150/b$, and complete periods have positive gain by the velocity bounds in Section 4. Equivalently use (4) of TransportCost on the aligned part of each such period. All these constant costs lie in the unrestricted domains.

At preceding order two the two partial periods and the edge steps cost at most $2E_2+22/b<\xi_3-\xi_2$. At the higher orders the analogous cost is at most $322/b<\xi_j-\xi_{j-1}$. A full period in the strip has positive gain in either calculation. Thus the downward crossing is impossible. This proves the induction through $B$.

## 6. Return, reversal and arbitrary orders

At the last order use the periodic reference $Y$ and inverse argument $Z=p+t-Y$ of [PeriodBarrier, Section 2](../comparison/PeriodBarrier.md) for $f=f_{k-2}$. The condition $f_-(p)<1$ follows from $\omega>0$. We describe precisely the integral estimates needed for its two returns.

For the upper comparison at $\delta_+$ reduce the cost in each aligned block of $M$ clocks as in Section 4 of [PeriodicBarrier](PeriodicBarrier.md). This gives $H\ge p+\varepsilon-\tau/8$. For the reverse comparison with decreasing clock and coefficient at most $\delta_-+1$ use the complement at $B$ in that same section, with the same phase. This is a lower comparison with cost $b+c''$, $c''\in(\delta_-+1-D,\delta_-+1]$, so $H\le q-\varepsilon+\tau/8$. The rounding losses $6/b$ fit both margins. Use the upper barrier $\rho+Y$ and lower barrier $1-d-\rho+Y$.

While the distance to the relevant barrier is at most $2E_k$, (2) of TransportCost with $m=0$ permits the integral with argument $Z+\tau/4$ on the upper side and $Z-\tau/4$ on the lower. Indeed $\eta_*+\tau<\varepsilon$ and
$$
                \tau/8+\rho+2E_k+\tau/4+\tau/4<\tau .
$$
One $\tau/4$ is the argument shift and the other is the group allowance $h$. Thus Section 4 above gives error $E_k$. The arguments have just the required ranges and satisfy (6). Apply the proof of (4) of PeriodBarrier with $\tau$ for its $\varepsilon$. Stop provisionally at an adverse distance of $2E_k$. The last-contact comparison confines the path within $E_k$ of its barrier on the adverse side, so the provisional stop is unnecessary. If the separation of $2E_k$ in the favorable direction is never attained during a full period, the integrated surplus is at least $\tau v_k/24>E_k$ by the two edges of $[p,p+1]$. These facts give return to the same floor at every period end. Fresh entries of size at most $\rho B/4$ are allowed at any time. In particular the upper process stays below $B$ and returns to at most $\rho B$. On reversal the deficit variable $w$ stays below $B$, with
$$
                        w+1\le(d+\rho)B                            \tag{14}
$$
at every aligned end, also for repeated blocks.

We give one change in the large-entry argument of Section 3 of EffectiveTail, to cover $k=5$ with the present tolerances. For coefficient at most $\delta_-$, a reverse entry up to $b^v$, $v\ge k$, has
$$
                              w<2b^{v+1}.
$$
Use the same induction with pivot $b^{v+1}$. For $v\le100k$ its fresh excess is at most $(100k+5)b<\rho B/4$ and stays below $B$ by the reverse comparison. Otherwise use $l=\lfloor v/2\rfloor$ and $v'=\max(k,\lceil\log_b((v+5)b)\rceil)$. Thus $v'<v$ and $l\ge2(v'+2)+6$, since $\log_{10}(2(v+5))\le v/100$ for $v\ge500$. The weaker consequence $w<b^{v'+2}$ of the induction hypothesis still bounds the inherited excess in every block before the final one, as in EffectiveTail. A nonzero prefix pays for the extra digit at the pivot. In the first $b^{v'+2}$ inputs of the next descending block the digit cost exceeds the possible gain until the excess falls back below its floor or ends. In the final block use
$$
                    b^{v'+2}+b^l(v+5)b<b^{v+1}
$$
for the total allowable excess. This proves the stronger assertion by first crossing.

For a watched power of order $a\ge k$ in that argument the possible reverse entry is $H_0=Da+\delta_-$. If $H_0\le\rho B/4$ use (14). Otherwise $a>b^{k-2}$ and the larger bound with $v=\max(k,\lceil\log_b H_0\rceil)$ gives
$$
              w+1\le2b^{v+1}\le8\rho^{-1}b^2 H_0<b^7 a<b^a .
$$
At the matched clock any positive deficit $r$ decreases by at least $H_0/2$ per step during recovery. Indeed the inequality there is $r'\le r+s_b(r-1)+\delta_--Da+s_b(i)$ with local time $i$, and the digit bounds $D(8+\log_2 a)$ and $5D$ apply up to $16\rho^{-1}b^2+1<b^5$ steps. Thus we reach a nonnegative height in at most
$$
                         16\rho^{-1}b^2+1<(G/16)M
$$
steps. This is the only place where the improved power of $b$ in the reverse bound is needed.

In the small case the signed start has height at least $-d-\rho$ by (14). In the large case start nonnegative after the stated omission. Use the signed lower rule of EffectiveTail, with the additional nonnegative digit contribution $D(a-k)$ after a borrow. At (10) follow first the line $t-d-\rho$ up to time $d+\rho$, then the reference $Y_0(t-d-\rho)$ from Section 4 with $r=\tau/4$. On a gap from $\zeta=12b/B$ to $\tau/64$ during the first part, all adjusted inputs are negative. Use $m=-1$ in (2) of TransportCost. The new cost satisfies
$$
     H+t-X-1\le q-1-\varepsilon+\tau/8+d+\rho+\tau/64-1
                            \le p-1<-0.8 .
$$
The extra assertion of Section 3 thus gives speed one with error at most $150/b$ on any such subinterval, using one group. In the second part use $m=0$. The shift $d+\rho$ is paid for by $q-1+d=p$ and the remaining slack in (10). Specifically $\tau/8+\rho+\tau/64+\tau/4+h<\tau$. This gives the comparison of Section 4 with error $E_k$. Splitting at the junction, the adverse gap is at most $\zeta+G/16+150/b+E_k<\tau/64$. The initial omission fits inside the first segment since $G/16<\rho$. The final reference height is at least $(1-d-\rho)3G_k$ by concavity. Hence the actual height exceeds $G_k$. Further ordinary periods give the hit within (12), which restores the strict lead in blocks of size $B$.

The continuation over all higher carries of EffectiveTail now gives passage of every sufficiently high power by its clock. For a negative initial count at clock zero or one the one-digit alternative through $I-1$ is unchanged. This proves common early exit. On the upper side use the arbitrary-floor induction and last pivot in Section 4 of EffectiveTail. They need just the fresh entry bound, return at period ends and the ceiling $B$ above. Their large-order inequalities use the same logarithmic bound from $v=500$ onwards. This proves the linear peak bound.

Equations (4)–(5) and WiderGap prove sufficiency at the chosen nonzero label. For zero use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Necessity follows by reduction of $T_e(x)+e$ modulo $m$, completing (1). $\square$

The [certificate](verify_transport_comparison.py) checks the scalar subdivisions, period tolerances, speed bounds and the two stages of the climb. Its input contains no phase list and no table of integer bases.
