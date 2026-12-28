# A single drift with meeting intervals of linear width from base eleven

**Status.** Hand proof candidate with a uniform integer certificate at the short end of the base range. The finite computations concern weights and the low digits of comparisons. They do not enumerate instances of the generalized river conjecture.

Write $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. A label is a doubling cycle of $x+d\bmod m$.

**Theorem.** For each $b\ge11$ with $m>1$ there is one integer $A$ with
$$
           \lfloor b/2\rfloor+3\le A\le D
$$
and a constant $\epsilon_b>0$ with the following property. For every sufficiently large $P=b^h$ take
$$
               Q=P/b,\qquad d=P-Dh-A,\qquad N=Q+1 .
$$
Simultaneously for all nonnegative integer pairs $(i,x)$ with
$$
                   0\le i\le\epsilon_b P,\qquad
                  |x-iP|\le\epsilon_b P,\qquad x+d\ne0\bmod m ,
$$
we have
$$
     \boxed{\quad T_d^{N-i}(x)=T_d^{N-i'}(x')
              \quad\Longleftrightarrow\quad
         2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .\quad}               \tag{1}
$$
There is one drift, independent even of the nonzero label. The equality test allows different numbers of steps and both sides of each row. The corresponding statement within a physical river $T_e$ at any fixed $e\ge0$ follows by choosing a prefix of digit sum $d-e$ with sufficiently many trailing zero places. All the local steps then fit in that prefix block.

For $b\ge128$ take the first case of [BandRows](../rivers/BandRows.md). Below we treat $11\le b\le127$. There are no nonzero labels at $m=1$. We first prove the following three statements for the ordinary exact comparison on any stable nonzero cycle:
$$
        x(t+1)=F(x(t))+A-s(t),\qquad
             x(t)-t+A-1\equiv d_t\bmod D,\qquad d_{t+1}=2d_t\bmod D .
                                                                    \tag{2}
$$
For $S=b^n$, use position target $bS$.

1. For a fixed $0<\theta<1$, every nonnegative portion entering with height at most $\theta b S$ at any clock in $[0,S]$ stays below $(1+\theta)bS$ through $S$. The conclusion holds also inside the matched cells specified below.
2. From every nonnegative start at clock zero, one or two the first hit of $bS$ occurs strictly before $S$, without a negative output. The corresponding assertion holds for every simple multiple target $Y=j b^k$, $1\le j\le b$, with deadline $Y/b$ for large $k$. An initial height already at the target counts as a hit.
3. When the starting height in 2 is at most $n^{12}$ there is exactly one bounded pair of lead and overshoot per deadline tag $d_S$, fixed for all large $n$.

The proof of 1 uses a subdivision in the cumulative digit measure. The proof of 2 uses the last two digits of the ordinary clock. The signed comparison needed for (1) is handled in Section 5.

## 1. Admissible weights

Use
$$
   G=\begin{cases}3,&b\le16,\\2,&b>16,\end{cases}
   \qquad P_-=G+\lceil3b/8\rceil-1,\qquad P_+=b^2-2D-G .
$$
Let $0<r<1$, $L=\sum_{j=0}^D r^j$ and denote by $V_r$ the cumulative mass (2) of [BernoulliLines](BernoulliLines.md) with $\lambda=-\log r$. Whenever
$$
                         Lr^{P_-}\ge1,\qquad Lr^{P_+}\le1 ,         \tag{3}
$$
every record limit of the exact rule at coefficient $a$ on the full stable nonzero set satisfies
$$
 V_r(f(t_2)/b)-V_r(f(t_1)/b)
               \le r^{G-a}\big(V_r(t_2)-V_r(t_1)\big).             \tag{4}
$$
Indeed for slopes $b^v$ with $v\le0$ the line coefficient is at least $1-\lceil3b/8\rceil$ by [UpperDigit](UpperDigit.md). At $v=1$ use [BlockCosts](BlockCosts.md) or [UniformSpeedGap](UniformSpeedGap.md), giving at least $G$. For $v\ge2$ use [SharpLines](SharpLines.md), giving at least $b^v-vD$. As $\log L/\lambda\in[P_-,P_+]$, these are precisely the bounds required to apply (4) of BernoulliLines.

## 2. A certificate for the cell bound

In spatial units $bS$ and time units $S$ let $z$ be the running maximum, with the initial allowance $\theta$ included. The bound (4) on the increment of $V_r(z)$ holds up to the first time $z$ reaches two. This follows also when the comparison is translated to a cell with time pivot $uS$ and position pivot $ubS$ for a fixed nonnegative integer $u$. In these coordinates take the nonnegative excess over the position pivot, and allow restarts of size $O_b(n)$ after falls below it.

Here is the endpoint detail for translation. Until reaching one, a nonnegative excess is exact at $A$. On excesses above one and before two its coefficient after removing the **next** spatial pivot is $A+s(u+1)-s(u)\le A+1$. In the portion of the output in $[1,2]$, its weight acquires a factor $r$ because
$$
                          V_r(1+y)=1+rV_r(y)\quad(0\le y\le1).
$$
Thus it again costs at most $r^{G-A}$ times the clock mass. On a full interval of increase below one it suffices to use the last nonnegative portion producing the new maximum. Its entry at the left endpoint is below the old record or it has a fresh crossing of scaled height zero. The same argument works above one with the new pivot. If both portions are needed they use disjoint clock interiors, separated by the first attainment of one inside the interval. Formally take the subsequence of the last portion ending at the indicated new maximum, passing to a limit of its start and end times. For a crossing interval first do this through the first hit and then for the increase above it. The $O_b(n)$ overshoots vanish after division by $bS$. Each translated comparison has the correct phase since both prefixes have been subtracted with their actual digit sums. This proves (4) for the two ranges without an assumption of monotonicity of the integer map. Equivalently one may apply (4) directly to the whole exact record limit on $[u,u+1]$ at scale $S$ and split the two consecutive output cells, retaining the factor $r^{s(u+1)-s(u)}\ge r$ on the second one.

Use $l=1$ or $2$ and two rationals $r$ satisfying (3). Set $M=b^6$ and $Z_0=\lfloor j M/10\rfloor/M$ with $j=1$ or $2$. Take $\theta=Z_0$. At successive time points $i/b^l$ form $Z_{i+1}$ as the smaller of two upper roundings to the grid $1/M$, one for each weight, of
$$
     V_r^{-1}\big(V_r(Z_i)+r^{G-A+s(i)}L^{-l}\big) .               \tag{5}
$$
Cap the result at two. We require
$$
                           Z_{b^l}<1+\theta .                      \tag{6}
$$
By induction (5) bounds the limiting record even at its first possible attainment of two. Since the sequence is nondecreasing, (6) precludes such an attainment. The strict inequality and compactness thus give conclusion 1 for all sufficiently high orders. In particular positive changes of spatial prefix during a cell cannot invalidate the cap.

The [certificate](verify_short_band.py) checks (3) by integer powers after proposing the two rational weights. It computes (5) by the digit recursion. For $r=X/Y$ put $H_k=X^kY^{D-k}$ and $Z=\sum_k H_k$. On the unit interval the first digit $d$ contributes $\sum_{k<d}H_k/Z$ plus $H_d/Z$ times the mass of the remaining fraction. Thus the grid masses on $[0,2]$ are integral in units $1/(Y Z^6)$. The clock contribution in (5) is rounded **up** in these units. During inversion the remaining required mass is also rounded up whenever a division is made. Smaller numbers are never accepted because of a floating point approximation. For $108$ bases one digit of time suffices, for six bases two digits suffice, and the other three bases have $m=1$. The verified margins in (6) exceed $1/1000$.

## 3. The lower comparison and the possible large carries

We use the count
$$
  x(t)=bt+b-a+d_t+D m_t,\qquad
  k_t=\lfloor(b-a+d_t-m_t)/b\rfloor,\quad
              \lfloor x(t)/b\rfloor=t+m_t+k_t .
$$
The two coefficients needed are $a=A$ and $a=A-1$. Allow also nonnegative multiples of $D$ added to the update. We claim $m_t\ge-3$ at $a=A$ and $m_t\ge-2$ at $a=A-1$ from any nonnegative entry satisfying the respective bound, except during the following explicitly bounded recoveries. Indeed at $x(t)<bt$ the count cannot decrease since $k_t\le\lfloor2d_t/D\rfloor$ by $A\ge\lfloor b/2\rfloor+3$ and the quotient is at most $t$. Use [TwoStates, (5)](TwoStates.md). From $x(t)\ge bt$ with quotient $t$ the next output is at least $bt+a$, restoring even the bound $-2$ since $2a>d_{t+1}+2$.

For any higher quotient use the watched level $V$ in [FastBand, Section 4](FastBand.md) with order $k$, $K=Dk$. On a fall below $V$ the deficit begins at most at $K-D-a-2$. Until $V/b$ its recurrence has upper coefficient $-D-a$ on a decreasing clock. On a remaining deficit $z$ at $V/b$ the output above the level is at least
$$
                       u_1=K+a-2-F(z).
$$
If still negative, the following output above the level is at least $K+a-3-F(-1-u)$ with $u$ the actual preceding negative excess.

Here are the bounds at all orders. Write $a_0=\lfloor b/2\rfloor+2\le a$ and $G_0(x)=\max_{0\le y\le x}F(y)$.

* For $2\le k<64$, if $K-D-a_0-2\ge0$, the checker finds a ceiling $M$ at least that large, with $G_0(M)\le M+D+a_0$ and $M+1<b^k$. Put $z_1=K+a_0-2-G_0(M)$. If this is negative we verify $-z_1<b^k$ and $K+a_0-3-G_0(-1-z_1)\ge2b$. The formula for $G_0(x)$ compares $x$ and the rightmost point before each nonzero digit of $x$ is decreased, keeping higher digits and filling lower ones with maximal digits. These dominate every candidate at the respective highest differing digits.
* For $64\le k<160b$, group consecutive orders $k,\ldots,k+\lfloor k/8\rfloor$. The same ceiling iteration from $D(k+\lfloor k/8\rfloor)$ bounds all the deficits by $1.65 Dk$ in the group.
* For $k\ge160b$ put $j=\lceil\log_b K\rceil$, $W=b^{j-1}$. Use a pivot $Z$ in $[K,1.5K]$ with $s(Z)\le D-1$. If $K\le1.4W$ take $\lceil1.4 b\rceil W/b$, and for $1.4W<K\le2W$ take $2W$. Otherwise round up to a multiple of $W$ if its multiplier is at most $b-2$, using $bW$ if larger. These choices meet both bounds since $b\ge11$. On any nonnegative excess the upper coefficient is at most $-1-a_0\le-\lceil D/2\rceil-3$ and the crossing size is at most $D(j+1)$. [SpeedB, Section 1](SpeedB.md) gives peak at most $3bD(j+1)\le0.15K$ there. For $j\le7$ use $k\ge160b$, and for $j\ge8$ use $k>b^{j-2}$. This proves the same $1.65K$ bound.

For $k\ge64$, $1.65Dk+1<b^{\lfloor0.08k\rfloor}$, since $2bk<b^{0.06k}$ for $b\ge11$ and $k\ge64$. Thus the two recoveries in FastBand, Section 4, work unchanged. The state returns to the line by $V/b$, to nonnegative excess at $V/b+1$, or to excess at least $2b$ at $V/b+2$. A nonnegative excess at $V/b+1$ restores $m\ge-2$ since $d_{t+1}-a+3<b$. These bounds remain valid on a partial interval and throughout give $x(t)\ge bt-O_b(1+\log Y)$ before the target $Y$. In (2) from clock zero, one or two the bound $m\ge-3$ holds initially. Positivity through the first few clocks follows from $a>4$ and thereafter from the count or the bounds in a recovery.

## 4. The final digit test and the table

Take $69\le b<128$ first. Set $A=\lfloor3D/4\rfloor+4$. The last one-digit argument of FastBand, Section 4, applies since $4(2\lceil\log_2 b\rceil+2)\le b-5$.

For $11\le b<69$ choose the least $A$ in $[\lfloor b/2\rfloor+3,D]$ passing the following test on two digits. Suppose there is no hit before clock $T=Y/b$, a large multiple of $b^2$. Through the end of its last $b^2$ inputs write $t=T-b^2+i$. At $i=4$ we have $m_t\ge-3$. For a carry of order $k\ge3$ all recoveries finish by $T-b^2+2$ since $Y-V\ge b^k$. A fall of order two has deficit at most $D-a-2$ until its clock, so it respects $m_t\ge-3$ even before recovery. The next output above that level is positive since $s(z)\le D$ on the initial deficit range.

On $4\le i<b^2$, compute from $m=-3$ for each possible initial stable nonzero $d$. Before each step require a hit as soon as
$$
                 b(i+1-b^2)-A+d+D m\ge0 .
$$
Otherwise put $k=\lfloor(b-A+d-m)/b\rfloor$, $q=i+m+k$ and apply
$$
           m'=m+\lfloor 2d/D\rfloor-k-\lfloor q/b\rfloor+
                                  \lfloor i/b\rfloor,\qquad
                        d'=2d\bmod D .                            \tag{7}
$$
The test checks $0\le q<b^2$ at all nonterminal inputs and requires the hit by $i=b^2-1$. The formula follows from TwoStates, (5), since the two high quotients agree. It is nondecreasing in $m$: on increasing $m$ by one, $k$ stays unchanged or decreases by one and $q$ increases by at most one. Thus any actual state at least the tested lower value still below $Y$ has its quotient in the same two-digit range, and the comparison continues. Each test passes for the selected coefficient. This proves conclusion 2.

Conclusion 3 now follows exactly by matched cells. Use $\theta$ of (6) in the cell argument of FastBand, Section 3, on $b^3$ cells of length $S/b^3$. The only use there of the early exclusion within a cell is to prove its cap. Here the translated cap itself is conclusion 1. The last interval before each coarse pivot has upper coefficient on its excess at most $A+1-2D\le-\lceil D/2\rceil-3$. The linear bound at this coefficient gives $O_b(n)$ excess at a coarse cut. The lower assertion at every simple multiple and the reverse bound after a hit give a new entry at clock zero, one or two exactly as in FastBand, Section 5. The inclusion and permutation of the finite lists there apply, as do the positive-lead collisions, proving conclusion 3.

## 5. The signed starts in the actual river

Apply [BandRows, Sections 2 and 4](../rivers/BandRows.md) just to its **first** cell. The ordinary input coefficient in the positive chart is $A$ and conclusion 3 gives the table. The clock shift argument uses a large fixed exponent $l$ in the boost and otherwise only two kinds of lower estimates.

1. Initial recovery from below a negative pivot uses a coefficient $A+D(h-\log_b V)-1$ in the notation of BandRows, Section 2. It exceeds $\lceil b/2\rceil+8$ by increasing the chosen $l$, so SpeedB, part 1, applies there. The coefficient $A+Dl-2$ for the change of shift also meets the fixed [FastStride](FastStride.md) bound by increasing $l$.
2. On the shifted line the coefficient is $A-1$ with nonnegative multiples of $D$ added. The phase order is unchanged since the shift is a power congruent to one modulo $D$. The line estimate needed there follows from Section 3 above. At each start of a shifted line or change of shift the height is at least the line, or it has recovered by one or two steps after the specified cut. In the one-step case it is at least the line minus $b$, giving $m\ge-2$. In the two-step case it is above the line for sufficiently large orders. Indeed the incoming deficit is at most $Dk+o_b(k)$ for the order $k$ at that cut, each recovery step gains $Dk-O_b(\log k)$ while needed and the excess at the second step is at least $Dk-o_b(k)$. This includes the last fixed clock shift at the earlier coarse cut of BandRows. All new exponents in the repeated reductions tend to infinity with $h$.

For the last application of that argument, a recovery in progress at the penultimate cut has bounded deficit if its watched level has bounded order. This follows from the finite ceiling at that order in Section 3. Thus the signed start gives the canonical pair as in BandRows. The physical time and phase calculation there proves (1), using $l=1$ for the number of physical cells. $\square$

The [integer certificate](verify_short_band.py) also checks its rounded inverse routine against exact masses on a smaller mesh. This application does not prescribe the drift modulo $D$, nor does it identify orbits with unequal corrected phases at the indicated times. Those two restrictions matter in using the intervals for the full meeting problem.
