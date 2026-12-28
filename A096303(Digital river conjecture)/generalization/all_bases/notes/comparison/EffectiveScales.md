# Explicit transfer through successive digit scales

**Status.** Hand argument with rational checks on constants. The radix is an arbitrary integer $b\ge2^{256}$. The proof reevaluates the finite comparisons of [PowerMargin](PowerMargin.md) with absolute bounds. It does not use its asymptotic error terms or a cutoff from compactness in the radix.

Write $D=b-1$, $R=\lceil\log_2 D\rceil$, and assume the cycle modulo $D$ is nonzero and stable. Take its probability measure on the fractions $d_i/D$ and write $\lambda=\Lambda(\mu_b)$ for the limiting cost in [RotationIteration](RotationIteration.md). The estimates hold uniformly in the initial rotation.

## 1. Choice of parameters

Use integer parameters
$$
 \begin{gathered}
 p=\max(9,\lceil\log_2 R\rceil),\qquad S=2^{p-1},\qquad b\ge2^S,\\
 h=2p-8,\quad l=\lceil\log_2 h\rceil,\quad A=2p+7,\quad t=A+l+5,\\
 \varepsilon=2^{-A},\qquad \tau=2^{-t},\qquad
     G=2^{-h-22}\varepsilon^2,\qquad G_s=2^{-h-16}\varepsilon .
 \end{gathered}                                                     \tag{1}
$$
For $p=9$ use $b\ge2^{256}$, and otherwise $R>2^{p-1}$ gives $b\ge2^S$. In particular
$$
        1/b\le\varepsilon\le1/(100R^2),\quad
        32h\tau\le\varepsilon,\quad
        G_s\varepsilon=64G,\quad b^{-1/3}\le G/8 .                 \tag{2}
$$
By [EightRotations](EightRotations.md) and $h-2=8+2(p-9)$ we have
$$
                \lambda\le p_{h-2}\le\lambda+\varepsilon/2,
          \qquad \lambda+1-\varepsilon/2\le q_{h-2}\le\lambda+1.     \tag{3}
$$
For $0\le j\le h-2$ the magnitudes of the speeds in [LinearMargins, (2)](LinearMargins.md) at distance at least $\varepsilon/64$ in the respective directions are at least $G_s$. This follows also for distances above one by monotonicity.

Set the numbers of periods by
$$
  N_{h-1}=64/G,\qquad N_{j-1}=(16/\tau)N_j\quad(7\le j\le h-1),
                      \qquad N_2=\cdots=N_6 .                      \tag{4}
$$
All are integers. Put $N_h=N_{h-1}$ for the domain bound only. We need local inequalities at scale $h$ but no comparison over $N_h$ periods there. The largest length has
$$
 \begin{split}
    M:=\log_2 N_6 &=6p+34+(2p-15)(t+4),\\
                 hN_6/b&\le 2^{-14}\tau,\qquad h\le b^{1/64}.
 \end{split}                                                       \tag{5}
$$
Indeed $l\le p-5$, $t\le3p+7$, and
$$
      M+t+l+14\le6p^2-13p-115\le2^{p-1},\qquad
                   18p+93\le2^{p-1}.
$$
Both hold at nine and their left sides grow by a factor less than two at each subsequent step. The second proves the last inequality in (2). Also $p-5\le S/64$ gives the remaining claim in (5).

## 2. What is transferred

Use exactly the signed rules and the domain (4) of PowerMargin with $N_j$ at level $j$. Thus, in scaled time $v=i/b^{j-1}$ and height $X=x_i/b^j$, the cost is $a=\delta/b$ and
$$
 |a|\le10+3(h-j),\quad 0\le v\le N_j,\quad
 |X|\le100h(N_j+1),\qquad |w_i-x_i|+|x_{i+1}-x_i|\le40hb.
$$
The path need only be given on its interval of use. Write
$$
 e_j=5j\tau,\qquad \eta_j=e_j+4\tau,\qquad
              Z(v)=\{v\}+a-X(v),\qquad m_i=\lfloor w_i/b^j\rfloor ,
$$
using $x_i$ for $w_i$ in $m_i$ at level two. Use linear interpolation. The signed digit sum is $S_j(x)=s_b(x\bmod b^j)+\lfloor x/b^j\rfloor$. The lower inequality is
$$
 x_{i+1}\ge w_i+S_j(w_i)+1-\delta-S_{j-1}(i),\qquad
        w_i\ge x_i,\qquad x_i\equiv w_i\equiv i+\delta+d_i\pmod D
$$
and the upper one reverses both inequalities.

**Proposition.** On cells $I$ in one time period, use the local inequalities
$$
 \begin{split}
 \Delta_I X&\ge |I| f_{j-2}(\sup_I Z+\max_I m_i+e_j)-e(I),\\
 \Delta_I X&\le |I| f_{j-2,-}(\inf_I Z+\min_I m_i-e_j)+e(I)
 \end{split}                                                       \tag{6}
$$
respectively. For each subinterval of the period, the sum of the errors on the cells specified below, including the cost of any omitted pieces, is at most
$$
     E_2=2^{20} h b^{-27/64}/\tau,\qquad
                  E_j=8/N_{j-1}\quad (3\le j\le h).                \tag{7}
$$
For $2\le j<h$ and any integer $1\le n\le N_j$ we have the respective complete-period estimates
$$
       X(n)-X(0)\ge n f_{j-1}(a+\eta_j)-2,\qquad
       X(n)-X(0)\le n f_{j-1,-}(a-\eta_j)+2 .                        \tag{8}
$$
Useful error margins are
$$
       E_2<\min(\tau/(32V),\,2^{-h-12}\varepsilon),\quad V=24h,
                     \qquad E_j\le G/8\quad(j\ge3).                 \tag{9}
$$
For $E_2$ it suffices to check $8p+34<27 S/64$, using $h\le2^{p-5}$ and $t\le3p+7$. It holds at nine and improves by doubling. The second assertion follows from (4).

## 3. A complete bound at level two

We detail the constant in [RotationMargins, (3)](RotationMargins.md). Let $m$ be the reduced odd denominator of the phase fractions, $\alpha_i=d_i/D$. For any real $z$ the sum of
$$
            \lfloor2\alpha_i\rfloor-\lfloor z+\alpha_i\rfloor-f_0(z)
$$
on any consecutive interval has magnitude at most
$$
                1+\sqrt m(1+\log b)^2\sum_{d\mid m}d^{-1/2}
                           \le 2^8 b^{37/64}.                       \tag{10}
$$
Here $\log$ denotes the natural logarithm. To verify the first inequality, replace $\lfloor2\alpha_i\rfloor$ by $\alpha_i$ at telescoping cost at most one. Subtract full periods. The translated fractional part on the grid of denominator $m$ has cyclic variation at most two, so its normalized coefficients at $0<k<m$ have magnitude at most $1/(2\min(k,m-k))$. The normalized coefficients of the interval indicator on the period of length $\ell$ obey the same bounds with $\ell$ in place of $m$. The two constant terms disappear after centering. Apply the elementary complete sum bound $\sqrt{m\gcd(m,k)}$ in [MovingArgument, (3)](MovingArgument.md), and bound the harmonic sums by $1+\log b$, grouping the spatial terms by divisors as in (5) there.

For the last inequality in (10), $1+\log b\le b^{1/32}$ from $b=2^{256}$ onwards, and
$$
                    \sum_{d\mid m}d^{-1/2}\le2^7m^{1/64}.
$$
For any prime $q\ge256$ we have $-\log(1-1/\sqrt q)\le1/(\sqrt q-1)<(\log q)/64$. On odd primes below 256 put $u_q=\lfloor2^{16}\sqrt q\rfloor$. The [integer check](verify_effective_scales.py) verifies
$$
     \prod_{3\le q<256,\ q\ {\rm prime}}
         \max\left(1,\frac1q
              \left(\frac{u_q}{u_q-2^{16}}\right)^{64}\right)
                                  <2^{448}.
$$
This proves the divisor bound by the geometric series at each prime.

Use cells of $\lfloor b\tau/(256h)\rfloor$ inputs, shortening them for the given subinterval. There are at most $2^{10}h/\tau$ such cells. In the notation of [PowerMargin, Section 2](PowerMargin.md), $i=qb+u$, $x_i=u+\delta+q+d_i+D n_i$. The exact count increment on the unmodified step is
$$
      \lfloor2\alpha_i\rfloor-
          \lfloor (u+\delta+q-n_i+d_i)/b\rfloor-m_i .
$$
The replacement of $w_i$ by $x_i$ is allowed by monotonicity on progressions of step $D$. In the floor the difference from $Z(v_i)+\alpha_i$ is at most $260hN_6/b<\tau/32$. Indeed
$$
        n_i/b-X(v_i)=X(v_i)/D-(u+\delta+q+d_i)/(bD).
$$
Round towards the required extremum in (6). Estimate the count by (10). To convert it to a change in $X$ the multiplier is $D/b^2$ and the discrepancy from the endpoints of the cell, with the old period coordinates, is at most $2/b$. Replacing the multiplier by $1/b$ in the main term costs at most $10h/b$ since the combined argument has magnitude below $8h$. Thus the error per cell is less than $2^9 b^{-27/64}$. Two partial steps at the endpoints cost at most $300h/b$ including integrals bounded by $100h$. This proves (6)–(7) at level two.

## 4. Cells at the higher scales

Assume (8) at the previous scale. At level $j\ge3$ on any requested interval in a period group the complete aligned blocks of $b^{j-2}$ steps into groups of $N_{j-1}$, allowing a final shorter group. Apply (8) at $j-1$ on each such group with the actual number of complete blocks. The exact translation of [PowerMargin, Section 2](PowerMargin.md) changes the cost to
$$
             \delta-J+Q+D(m_i-\lfloor v\rfloor)
$$
where $J$ is the integer part of the initial height in units $b^{j-1}$ and $Q$ the starting clock in units $b^{j-2}$. Use the maximum or the minimum of $m_i$ on the group according to the comparison. Each change preserves the ordered phase at the translated coefficient. On division by $b$, the error from $Z(v_{\rm start})$ plus that chosen integer is at most $260hN_6/b<\tau/32$ by rounding $J$ and using the bounds on $X,m_i,v$. The new normalized cost is within three of $a$. The new height starts in $[0,1)$ and the increment bound gives absolute scaled height at most $1+40hN_{j-1}$, within the preceding domain.

Thus (6) holds since $\eta_{j-1}+\tau=e_j$. There are at most $b/N_{j-1}+1$ groups with error $2/b$ each, and at most two omitted end blocks of scaled length $1/b$. With the same bound $100h$ on integrands, $2/N_{j-1}+2/b+280h/b< E_j$ by (5). This proves the local estimates at scale $j$.

## 5. Two ways to compare through many periods

We deduce (8) from the local bound at $j$. With input $f_{j-2}$ solve the rotation rule at parameter $a+\eta_j$ on the lower side and $a-\eta_j$ on the upper side, starting at $Y(0)=X(0)$. Its speed has magnitude at most $V$ by GeometricThreshold. All the arguments in [FourPeriods](FourPeriods.md) lie in $[-20h,20h]$.

On each retained cell the oscillation of $Z$ is below $\tau/5$ and that of $Y$ is below $\tau/8$, by the cell lengths and (5). The height adjustment $|w_i-x_i|/b^j$ is at most $\tau/32$. Thus on the comparison strip from $\tau$ to $2\tau$, the argument inequalities in [PowerMargin, Section 3](PowerMargin.md) hold, with the same slack $\eta_j-e_j=4\tau$. We obtain (4) of FourPeriods on every subinterval of a period contained in this strip.

For $7\le j<h$ use only nonnegativity of the surplus. During the strip excursion that would be required to reach a gap of $2\tau$, the sum of all errors is at most $N_j E_j=\tau/2$ by (4). This rules out such a gap.

For $j=2$ use the exact drop $f_0(s)-f_{0,-}(s+1+\tau/2)\ge1$, so $c=2/\tau$ in FourPeriods. The required inequalities (5) there follow from (9).

For $3\le j\le6$ we use the following refinement of the constant in [UnitDrop](UnitDrop.md). Use $J=4$, $H=20h$, $\eta=\tau/2$, $L=9+t\le5h$, $H+4J+10\le V$. In the step from $i-1$ to $i$ in that note one may take $\rho=c_i r/2$ in its equation (3), where $c_i$ is the **speed bound** in (9) of LinearMargins. Indeed $r/2\le1/2\le R_i$ there. For $1\le i\le4$ these $c_i$ exceed respectively $2^{-6},2^{-9},2^{-10},2^{-12}$, directly by the rational recursion. Hence the new lower constant at step $i$ can be taken to be the preceding one times
$$
                       c_i/(2(16VL+1)).
$$
This follows from (6) of UnitDrop before its final rounding. Since $2(16VL+1)\le2^{12}h^2$, the common constant through step four is at least $c=2^{-85}h^{-8}$. Now
$$
            2^9 V c^{-1}\tau^{-2}<N_6 .
$$
At $p=9$ this is $2^{162}\cdot240\cdot10^8<2^{202}$. At $p\ge10$ the binary logarithm on the left is at most $15p+68$, smaller than $6p+34+(2p-15)(2p+16)\le M$. Thus $4E_j<c\tau^2/(16V)$ and $5E_j<\tau$. FourPeriods gives the same comparison through the whole time interval.

In all cases we have the one-sided comparison with allowance $2\tau$. The finite displacement inequalities of [UnitDrop, Section 1](UnitDrop.md) give (8) since $1+2\tau<2$. This proves the proposition by induction. $\square$

The [checks](verify_effective_scales.py) use rational arithmetic for the endpoint bounds, the small prime product and the four speed constants. The use of these explicit bounds for arbitrarily high powers and for physical meeting is in [EffectiveTail](../rivers/EffectiveTail.md).
