# The meeting criterion on periods up to ten from base $2048$

**Status.** Hand proof candidate with [rational checks](verify_short_period_band.py). The calculation treats 224 rational cycles and intervals of the radix and a real parameter. A single argument handles all the bases in each interval. No Lean verification of this argument is claimed.

**Theorem.** Let $b\ge2048$ be an integer and let $m_0$ be the odd part of $D=b-1$. For a fixed integer $e\ge0$ use $T_e(x)=x+s_b(x)+e$. For nonnegative integers $x,y$ with $x+e,y+e>0$, suppose the doubling cycle of $x+e$ modulo $m_0$ has length at most ten. Then
$$
  \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
   \quad\Longleftrightarrow\quad
    x+e\equiv2^l(y+e)\pmod {m_0}\quad\text{for some }l\ge0 .
$$

Necessity follows by reducing $T_e(x)+e$ modulo $m_0$. For sufficiency use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label and [SignedEntrance](SignedEntrance.md) at $b\ge2^{26}$. On a remaining nonzero label take the **negative stable lift** modulo $D$, with period $2\le\ell\le10$. Its phase fractions satisfy $\alpha_i=d_i/D$ and $\alpha_{i+1}=\{2\alpha_i\}$.

Two estimates go into the result. [LatticeJump](../comparison/LatticeJump.md) retains the integral jump in bounding the first coefficient of speed $b$. [DiscreteReturn](../comparison/DiscreteReturn.md) supplies a returning path at each starting rotation through $b^2$ clocks. For an upper comparison we may use each path at its own phase. On the lower side we use a single one of largest parameter and delay it by at most $\ell-1$ clocks to match the actual phases. This charges phase alignment once in the width between coefficients. The signed start is accelerated before the first positive crossing.

## 1. Parameters

Keep $p,q,d,\lambda,\omega_+,\omega_-,\omega_0$ and $f$ of DiscreteReturn and put $M=b^2$, $B=b^3$. For each starting rotation take one return of DiscreteReturn, (2)–(4). Choose one of largest parameter $a$ among these $\ell$ paths and call it $Y$. It uses spatial units $M$ and time units $b$. Thus $Y_0=Y_M=0$, $\min Y\ge-0.7$, and $h=\max Y/b<0.05$. Define
$$
        x=p-a,\qquad H=\lceil bh\rceil,\qquad
        K=\max(8,H+1),\qquad
        \chi=\mathbf1_{\{a<0.005\}} .
$$

Use the following trajectory tests, all from zero in the periodic one-digit equation with input $f$ except for clipping in the second test.

* At $p+0.025-1$ a path attains height at least an integer $k'$ at the end of $j'$ periods, with $V=k'/j'\ge1$. Use
$$
                       h_0=\max(8,\lceil(K+1.01)/V\rceil).
$$
* Choose $0<s_0\le0.1$ such that at $p-s_0$ a path with field $\min(f,1)$ has reached the next integer by $n-1$ periods. Choose an integer $k\ge1$ with
$$
                         k\ge\omega_0+0.1+D(s_0-x).
$$
The [verification](verify_short_period_band.py) chooses among several such pairs to bound $n+k$. Set
$$
       J=\max(H+2+\chi,h_0+n+k),\qquad
 d_-=\lfloor Da\rfloor-(\ell-1)-J,\qquad
 d_+=\lceil Da\rceil+2.                                           \tag{1}
$$
Throughout $J+\ell<0.09 b$, $-0.065\le a\le0.18$, and $|d_\pm|<b/3$.

Write $F(z)=z+s_b(z)$ on nonnegative integers. In the exact comparison with cost $\delta$ use $z'=F(z)+1-\delta-s_b(i)$ and $z-i-\delta\equiv d_i\bmod D$. We need the common early exit at coefficient $C=1-d_-$ of [WeightedBridge, Section 1](WeightedBridge.md), and a linear peak bound at $1-d_+$. We next prove these two integer assertions.

## 2. Translation and the upper comparison

While $-B\le z<B$ define $S_3(z)=s_b(z\bmod B)+\lfloor z/B\rfloor$. For $0\le i<M$, consider
$$
   z'\ \gtreqless\ z+S_3(z)+1-\delta-s_b(i),\qquad
                           z-i-\delta\equiv d_i\bmod D .
$$
Use $\ge$ on the lower side, $\le$ on the upper. With $X=z/M$ and $t=i/b$, the lower bound on the increment in $z$ is
$$
      1+D\left(F_i\left(\frac{\delta+b(t-X)}D-\lfloor t\rfloor\right)
                         -\lfloor X\rfloor-\lfloor X/b\rfloor\right)
                                                                    \tag{2}
$$
with $F_i$ from DiscreteReturn. The upper inequality reverses. Indeed
$S_3(z)=z-D\sum_{j=1}^3\lfloor z/b^j\rfloor$ and
$$
 \lfloor z/b\rfloor=\frac{z-i-\delta-d_i}D+
                  \left\lfloor\frac{i+\delta+d_i-z/b}D\right\rfloor .
$$
In nonnegative comparisons the last floor $\lfloor X/b\rfloor$ vanishes. In signed lower comparisons the extra contribution is nonnegative and can be dropped.

Here is the precise alignment. Compare inputs at clocks $i+lb+s$ to a return at clock $i$, translated upwards by $mM$, with the same phase. Use integer $l\ge0$, $0\le s<\ell$ while both clocks remain in $[0,M)$. If the return has parameter $\bar a$, then at matching heights the combined argument in (2), including $\lfloor X\rfloor$ inside the floor, changes by
$$
         \frac{\delta-D\bar a+l+s-m}D
                         -\left\lfloor\frac{(i\bmod b)+s}b\right\rfloor .
                                                                    \tag{3}
$$
For a lower comparison, if $\delta-D\bar a+l+s-m\le -j$ with $j\ge1$, an initial deficit at most $jD$ in integer height remains at most $jD$. In fact a positive deficit within that bound adds at most $j/b<j/D$ in the unwrapped argument and orders the spatial floors favorably, even with both endpoint choices in the graph. For an initial advantage $v\ge0$, the spatial floor difference is at most $1+v/M$ and the unwrapped argument can only improve. Thus the new deficit is at most $D$. For the upper comparison at $l=s=0$ use the reverse inequality $\delta-D\bar a-m\ge j$ and the same conclusion for an excess. These statements apply through the last output. They include closed-graph returns whose heights are not integers.

At $\delta\ge d_+$ on any period take the return with the actual rotation and use $m=1$, $l=s=0$, $j=1$. Its translated minimum is at least $0.3M$. Thus any fresh height at most $M/4$ is admitted and the peak stays below $B$ by (4) of DiscreteReturn. At the end the height is at most $M+D$, so the same comparison starts in the next period with its own rotation. A nonnegative extra clock prefix can only increase the cost. This proves the upper estimate on arbitrarily many successive periods, including entries at arbitrary clocks.

## 3. Reverse comparison

Take the decreasing nonnegative clock $u$ and use
$$
       w'\le F(w)+c'-s_b(u),\qquad
          w-u+c'+1\equiv-d_i\bmod D,\qquad c'\le d_- .
$$
Subtract the clock prefix from $c'$ on each descending $M$-clock block, giving $c''\le d_-$. At $i=M-1-(u\bmod M)$ and $z=B-1-w$ the lower comparison has $\delta=b+c''$ and the same prescribed phase as in (2), by the digit totals $3D,2D$ of the two complements.

Set $m=b-H-1$. Use the chosen return $Y$ with upward translation $mM$ and the unique delay $s\in[0,\ell-1]$ aligning the rotation within this period. In (3) take $l=0$. Then
$$
              \delta-Da+s-m\le -J+H+1\le -1-\chi .
$$
The translated reference is at most $B-M$ and has minimum at least $(m-0.7)M$. We claim on any nonnegative reverse portion entered at most at $M/4$ that $w<B$ throughout, and at every aligned end
$$
                      z\ge mM-(1+\chi)D,\qquad
                      w+1\le KM+2D .                              \tag{4}
$$

Indeed a fresh entry on the aligned part is above the reference. From any period-start entry as on the left of (4), the first $s$ unmatched steps maintain this inequality. If $s>0$ they leave deficit at most $(1+\chi-0.65)D$ below $mM$. To see this, above $mM$ we have $s_b(z)\ge m$ and any fall below the level enters with deficit at most $0.2D$ since $\delta+s-m\le Da$. From a deficit at most $2D$ below $mM$ we have $s_b(z)\ge m-1+D$ by complementation, so the increase is at least $0.7D$. This also covers a fresh entry during the initial steps. All bounds only use inputs while the reverse portion is present.

For $s=0$ the aligned comparison preserves the allowed deficit and has reference endpoint $mM$. For $s>0$ it preserves the larger of $D$ and the improved deficit allowance. By (7) of DiscreteReturn the reference ends above $mM-0.65D$ if $\chi=1$, and at least at $mM$ if $\chi=0$. This proves (4) by induction, including the strict ceiling by first crossing.

## 4. Signed passage in the first period

Use the lower rule in (2) at $\delta=d_-$. We allow initial height $z\ge-KM-2D$ at clock zero or a nonnegative height after omitting at most $8b$ clocks. Stop at the first attainment of $B$. We will show that by the end of the first period of $M$ clocks the height is at least $M$ and that the signed chart $z\ge-B$ is valid throughout the inputs. A claim about the end is always conditional on no earlier attainment of $B$.

**Recovery from a negative height.** By clock $h_0 b$ we have $z\ge-1.2D$. In fact after any nonnegative input a fall below zero through this clock leaves at most that deficit, since $d_-+h_0\le Da$. For deficits at most $1.2D$ the signed digit sum is at least $2D-1$, so this bound persists.

It suffices to consider a start already negative at clock zero and up to its first nonnegative value. By clock three the height is at least $-KM$ if still negative. On $[-KM-2D,-KM)$ the signed sum is at least $2D-K-1$ by complementation, and on $[-KM,0)$ it is at least $b-K-1$. These give the assertion since $K/b<0.09$.

While $X=z/M<0$, (2) uses the lower rule of DiscreteReturn with cost
$$
                       u_i=\frac{d_-+t_i-X_i}D-1 .
$$
Take a one-digit path $Z$ from zero at $v=p+0.024-1$. By the test for $V$ and strict separation in the cost, $Z(h_0)\ge Vh_0-1\ge K+0.01$. Also $Z(t)\ge t$ since $v<p_0-1$ and the line of slope one is a lower comparison even at a slightly higher cost. Start at clock three with the reference $-K+Z(t-3/b)$ in row 5 of (5) of DiscreteReturn. This gives
$$
              X_i\ge-K+Z(t_i-3/b)-5.8/b
$$
through the first nonnegative output. To check the cost condition up to a proposed first failure, the same estimate gives $t_i-X_i\le K+8.8/b$. As $J\ge K$ and $\ell\ge2$, $u_i\le a-1$. From (3) of DiscreteReturn, $(\omega_++1+20)/b<0.024$, so $u_i\le v-20/b$ as required. This also keeps the path inside the signed chart. At $h_0 b$ the lower bound is positive because $|Z'|\le2.9$ and $(3\cdot2.9+5.8)/b<0.01$. This proves the recovery, also allowing a nonnegative start at an omitted clock.

**The first positive strip.** From clock $h_0 b$ up to $(h_0+n)b$ the lower rule holds with
$$
                       u_i=\frac{d_-+t_i-X_i}D ,
$$
dropping the favorable extra term of (2) on negative inputs. While $X_i\ge-0.01$, we have
$$
             u_i\le a+(0.01-k)/D\le p-s_0-\omega_0/b .
$$
Apply row 3 to the clipped path of Section 1. Its height remains nonnegative, and one, once reached, cannot be lost since $p-s_0<p_0$. Thus $X_i\ge-4.6/b$ throughout the comparison, justifying the starting bound by first crossing. At $(h_0+n-1)b$ we have $X_i\ge1-4.6/b$.

We record a short estimate on any run of inputs just below height $M$. For $1-0.01\le X_i<1$ through clock $(h_0+n)b+\ell-1$, the argument in (2) is at most $0.2$ since $d_-+h_0+n\le Da$ and $a<0.18$. In the list $F_i(0.2)$ every negative term occurs at $\alpha_i\ge0.8$. Its magnitude is $1-\alpha_i$ and these magnitudes double within each negative run. A full run costs less than $0.4$ and the following nonnegative term is at least $0.6$. Thus every consecutive sum is greater than $-0.4$, and each full cycle contributes at least one by (1) of DiscreteReturn and its binary observation. From height at least $M$, any new descent into this strip leaves deficit below $1.2D$ by the digit bound and the same inequality on $d_-+h_0+n$.

In particular $M$ must be attained by $(h_0+n)b$. Otherwise from $1-4.6/b$ in the scaled units, the short loss estimate keeps the last $b$ inputs in the strip and the full cycles give more than the remaining deficit. Every later input through the extra $\ell-1$ clocks is at least $M-2D$ by the same estimate.

**Matching the return.** Choose $0\le s<\ell$ so the phase at $(h_0+n)b+s$ agrees with the start of $Y$. Translate $Y$ by $M$ in space and place its initial time at this clock. In (3) the numerator $d_--Da+h_0+n+s-1$ is at most $-k-1\le-2$. Hence the possible deficit of $2D$ is preserved, and the actual height stays positive since $\min Y\ge-0.7$. At clock $M$ the last assertion of (7) of DiscreteReturn applies to $l=(h_0+n)b+s$ and supplies more than $2D$ of extra height. This gives the required height $M$.

**Later periods.** Number them $j=1,\ldots,b-1$. The clock prefix adds $j$ to the cost. Subtract $jM$ from the position, starting at nonnegative relative height. Before the target $B$ the resulting rule is exactly the unwrapped lower rule of DiscreteReturn with cost $(d_-+t_i-X_i)/D$ in the relative spatial coordinate $X_i=(z_i-jM)/M$. Indeed the term $j$ in the combined floor and the extra cost cancel as in (3). Use the positive-strip proof starting immediately, with $h_0$ replaced by zero. A possible initial fall in the relative chart is included in row 3, and on a new descent from above relative height $M$ the digit sum before subtracting the prefix is at least $j+1$. Thus the original path stays positive and reaches $(j+1)M$ by the period end. In the last period the first positive strip already reaches $B$ by local clock $nb<M$, so the lead at $B$ is strict.

## 5. Higher orders

The upper induction of [EffectiveTail, Section 4](EffectiveTail.md) works at order three. We include the changes in estimates. For each $j\ge3$ the peak from floor $b^j$ at any clock is below $b^{3j}$, with return to the floor by clock $b^n$ for $n\ge6j+4$ whenever present. Use the pivot $b^v$ with $v=3j-1$. A first crossing injects excess at most $(v+4)b$. When $v\le300$ the pivot cannot be reached on the first $M$ inputs since $b^j+(v+4)b^3<b^v$. On the subsequent periods the nonzero prefix pays for the added spatial digit. The excess from any crossing stays below $B$ since $(v+4)b<M/4$. For $v>300$ the same larger-floor induction uses
$$
        m=\max(3,\lceil\log_b((v+4)b)\rceil),\qquad
        j'=v-\lceil\log_b(2(v+4)b)\rceil .
$$
Here $m<j$, $j'\ge6m+4$ and $b^j+(v+4)b^{j'+1}<b^v$, by $m\le5+v/100$ and $j'\ge v-2-v/100$ from $v>300$. Thus use the induction hypothesis on the excess in subsequent blocks of $b^{j'}$ inputs. The terminal decrease on the last $b^{3j}$ clocks gives the claimed return since at these inputs the clock digit sum is at least $D(n-3j)$ and the state digit sum at most $3Dj$. The last pivot argument of EffectiveTail now gives a linear peak bound from arbitrary floors. Explicitly, use the first power above $H_1+(1+\log H_1)^{16}$ for a growing floor $H_1$. Its first crossing is delayed past a whole block of $b^{6m+4}$ inputs with $m$ chosen as above at that power. The excess remains $O_b((1+\log H_1)^3)$. Bounded floors are included by monotonicity.

For the signed lower comparison use the waiting construction of [EffectiveTail, Section 3](EffectiveTail.md). We detail the recovery when the immediate bound (4) cannot be used. At coefficient $c'\le d_--1$ on the reverse clock, any entry below a power $b^v$, $v\ge3$, has peak less than $2b^v$. Use the pivot $b^v$ itself. For $3\le v\le300$ the fresh excess is at most $(v+5)b<M/4$ and its coefficient is at most $d_-$. Its peak is below $B$. For $v>300$ take $l=\lfloor v/2\rfloor$, $v'=\max(3,\lceil\log_b((v+5)b+1)\rceil)$. Then $v'<v$ and $l\ge2(v'+2)+6$. In each descending block of $b^l$ clocks with nonzero prefix, that prefix pays for the digit at the pivot. Every fresh excess fits strictly below $b^{v'}$. The induction bound $2b^{v'}$ also suffices for a continuing excess at the next block since it decreases until below the floor or ends, during the initial $b^{v'+2}$ clocks of high costs. Indeed the lower digit sum on these clocks is at least $D(l-v'-2)$. On the last block the crude step estimate suffices by $2b^{v'}+b^l(v+5)b<b^v$. These comparisons can all be stopped at a proposed first excess of the stated size, so all prefix removals hold on their ranges.

At a watched carry of order $k\ge3$, the fresh reverse entry is at most $H_0=Dk+d_-$ and the coefficient is $d_--1$. If $H_0\le M/4$ apply (4). Otherwise $k>b/5$, and the first power $b^v>H_0$ is at most $bH_0$. For $v\ge3$ use the preceding bound. If $v=2$, a crossing of $M$ has fresh excess at most $7b<M/4$ with coefficient at most $d_-$. This gives $w<M+B$. In all cases
$$
                  w+1\le5bH_0<b^k .
$$
At the matched clock a remaining deficit $s>0$ decreases under the estimate $s'\le s+s_b(s-1)+d_- - Dk+s_b(i)$ with new local clock $i$. Until $i=8b$, the two digit sums cost at most $D(8+\log_2 k)$ while $|d_-|<b/3$. Since $k>b/5$ the decrease is at least $3H_0/4$. Thus the recovery finishes within $8b$ clocks, as allowed in Section 4.

The signed launch therefore restores the strict lead at every such higher carry, using the nonnegative extra digit contribution $D(k-3)$ after a borrow. The comparisons start and stop as in EffectiveTail, with strict lead in distinct $B$-blocks. The common initial condition follows as in [SignedEntrance, Section 2](SignedEntrance.md), with $I=M+1$. A first negative output through $M$ is allowed from clocks zero or one. Otherwise the first signed launch applies on the actual inputs. All larger starts at least $B$ at clocks through $I$ already have strict lead or have attained the proposed target. This proves the two integer conclusions of Section 1.

## 6. Entrance inequalities

Let $c_i$ be the exact finite-peak threshold and $g_i$ the first coefficient of speed $b$ on a minimal rotation orbit, as in [RadixBand](RadixBand.md). Sections 2–5 give
$$
           c_-=-\lceil Da\rceil=2-d_+\le c_i\le C=1-d_- .
$$
For the upper bound on the fast coefficients use $g_i\le D\max_{\alpha<1/2}\alpha+3$ by [AdjacentFast, Section 1](../comparison/AdjacentFast.md) and [FastLines](../comparison/FastLines.md). The checks include
$$
         \max_{\alpha<1/2}\alpha+p+(\omega_++5)/b<0.60 .
$$
Thus $g_i-c_-\le0.60b$. Also $C\le\lceil b/3\rceil$, $c_-+D-1\ge\lceil b/2\rceil+8$ by the bounds on $a,J$. Use the run length of [CircularReturns, (2)](CircularReturns.md), at most $\ell$.

Use a radix interval $b_-\le b\le b_+$ and a cell $x_0\le x=p-a\le x_1$. With a bound $h\le w$ from (9) of DiscreteReturn, take $a_0=p-x_1$. The checks use the following upper bounds on $K/b,h_0/b,J/b$ respectively.
$$
 \begin{split}
 K_0&=\max(8/b_-,w+2/b_-),\\
 H_0'&=\max(8/b_-,(K_0+1.01/b_-)/V+1/b_-),\\
 J_0&=\max(w+(3+\mathbf1_{\{a_0<0.005\}})/b_-,H_0'+(n+k)/b_-).
 \end{split}                                                       \tag{5}
$$
Take $k$ of Section 1 using the larger of $(s_0-x_0)(b_--1)$ and $(s_0-x_0)(b_+-1)$ in its condition. In particular $J_0+\ell/b_-<0.09$, as used above. With $g_0$ from (2) or (2a) of LatticeJump at $b_-$, the bounds used in the two entrance tests are
$$
 \begin{split}
   (\min_i g_i-C)/b &> g_0+a_0-J_0-(\ell+1.2)/b_-=:G_0,\\
   (C-c_-+\ell+1)/b &\le J_0+(2\ell+2)/b_-=:W_0 .
 \end{split}                                                       \tag{6}
$$
Indeed $C=\ell+J-\lfloor Da\rfloor$ and $C-c_-\le\ell+J+1$.

Take $r=\exp(-u/b)$ with $u$ a positive multiple of $1/10$. Throughout we check
$$
                   G_0>\log(1+b_+/u)/u,                            \tag{7}
$$
so $L_r r^{\min_i g_i-C}\le1$ by $L_r\le1+b/u$. When $b_-<2^{17}$ use $9\le u\le100$ and either
$$
     uW_0<0.676,\ \ u/b_-\le1/60,\qquad\text{or}\qquad
     uW_0<0.66,\ \ u/b_-\le0.03 .
$$
Indeed $e^{0.676}(1+e^{-9})<1+e^{-1/30}$ and $e^{0.66}(1+e^{-9})<1+e^{-0.06}$. These verify (3) of RadixBand, whose general criterion applies from $128$ onwards. Its other size bound follows from $W_0<0.076$. Consequently a failure to meet would give the forbidden run of CircularReturns.

For the remaining ranges use [HarmonicEntrance](HarmonicEntrance.md) with $20\le u\le150$ and
$$
          u(W_0+2/b_-)<\sigma,\qquad Qu\le b_-,\qquad
                   u\ge\log Q+4 .
$$
The table lists lower bounds on $\sigma(Q,j)$ in that note. Use the last applicable row.
$$
 \begin{array}{c|r|r|r}
 b_-\text{ at least}&Q&j&\sigma\\\hline
 2^{17}&1000&22&0.82\\
 2^{22}&30000&301&0.90\\
 2^{24}&100000&833&0.919\\
 2^{25}&200000&1500&0.922
 \end{array}
$$
This gives the theorem subject to the finite checks.

## 7. Reproduction and numerical ranges

Run the [verification](verify_short_period_band.py) with Python 3.10 or later and assertions enabled. The optional argument `--jobs 12` distributes the rational cycles among twelve processes. It enumerates the primitive doubling cycles by their least representatives among fractions of denominator $2^\ell-1$. The numbers from length two through length ten are $1,2,3,6,9,18,30,56,99$. This covers all possibilities since $(2^\ell-1)\alpha$ is an integer. At denominator $m$ in lowest terms only radices $b\ge1+m\lceil2047/m\rceil$ are needed because $m\mid b-1$.

For (1) of LatticeJump the search over $c\in\{0.75,0.76,\ldots,1.60\}$ uses floating point only to propose a pair. Each exponential comparison at that pair is then proved by the Taylor polynomial of odd degree 27, a lower bound for all real arguments by the Taylor remainder. For logarithms the program takes out powers of two and uses $2\operatorname{arctanh}((z-1)/(z+1))$ through degree 21, with a geometric tail for upper bounds. Bounds on $\log 2$ use the same exponential test.

The trajectory checks use the linear motions of DiscreteReturn, Section 4. For periods two, three and four through ten take respectively $N=512,256,96$ equal parts of $[0,d]$. The upper rate checks run through 60 periods for $\ell\le3$ and 28 otherwise. A cap at a larger radius applies also at smaller radii by comparison. The lower rate $V$ in Section 1 uses up to 48 periods and the exclusion (10) of DiscreteReturn uses up to 40. The positive launch takes the best certified $n+k$ among the radii in the program.

In each line of (9) of DiscreteReturn, minimize over partitions of the grid with arbitrary last mesh point and intermediate cuts where the rate changes. Round each slope contribution per mesh increment and each additive correction upwards in units of $10^{-10}$. Extend the grid below zero to the left endpoint $-(\omega_++1)/b_-$ and use one last cell from $d$ to $d+(\omega_-+2)/b_-$. This covers the full parameter interval (3) there after the change to $x=p-a$. Each cell uses the smaller applicable bound at its required outer endpoint, with $b_-$ in the losses. The bound $h<0.05$ is checked before excluding any cells. For each retained cell choose the largest tenth satisfying the upper tests on $u$ under either applicable criterion. Check the lower conditions and round $G_0$ down and the right side of (7) up in the same precision.

The 33 radix intervals have endpoints spaced by 128 from 2048 to 4096, by 1024 to 8192 and then by successive powers of two to $2^{26}$. After using the denominator lower bound and omitting any interval whose left endpoint then reaches its right endpoint, the checks cover 6752 pairs of a cycle and a radix interval. Radix intervals are left-closed and right-open. Of the real parameter cells, 195163 are excluded by (10) of DiscreteReturn and 507114 pass the entrance tests. The smallest certified margin in (7) is $0.000334745$ on $[3072,3200)$ for the cycle of $511/1023$. On the last interval the smallest margin is $0.0018403080$ for the cycle of $1/3$. $\square$
