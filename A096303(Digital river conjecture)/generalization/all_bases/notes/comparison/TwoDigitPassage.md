# A two-digit passage test for every base at least 64

**Status.** Hand proof candidate. The estimates use no limiting phase distribution. They concern the ordinary comparison and a recovery after a large carry. The physical meeting criterion also needs control of the entrances.

Fix any integer $b\ge64$. Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and
$$
        C=\lfloor7b/16\rfloor,\qquad r=\lceil b/4+1\rceil,
          \qquad r'=\lceil b/3+1\rceil,\qquad I=C-1-r .             \tag{1}
$$
This $C$ is a sufficient coefficient for the following test. We make no identification with the raised coefficient in the asymptotic proof.

**Theorem.** Use integer states and steps with arbitrary nonnegative additions,
$$
                x(t+1)\ge F(x(t))+C-s(t) .
$$
From every $0\le t_0\le I$ and $x(t_0)\ge0$, the path stays nonnegative and attains each $E=j b^h$, $1\le j<b$, $h\ge1$, by clock $E$. A target already attained at entry counts. No residue restriction is imposed.

At **any** coefficient $a\le C$, a first hit of $P=b^h$ at exactly clock $P$ in the **exact** rule, from a polynomial floor in $h$ at any starting clock, is impossible at large enough $h$ on a nonzero label. In particular the coefficient in (1) simultaneously gives passage and excludes zero lead, with room for all smaller coefficients in the exclusion.

A consequence for the exact critical comparison of [ExactAttainment](ExactAttainment.md) is that in every such base $a_*\le C$ and its top speed $V$ satisfies $V\le b$. If $V\le1$ the uniqueness and density-one conclusions there and in [CriticalLaunches](CriticalLaunches.md) apply without any further lower cutoff on $b$.

The proof combines two counts on a single digit of time. To lose a count near the end of the digit one must pay for an intervening step without loss. At the beginning, the first passages through groups of negative integers force a gain. The same counts apply in the forward and reflected charts.

## 1. The two counts

Write the local clock as $u$ in $0,\ldots,b-1$ and use the representation
$$
                X=u-c+d+D m,\qquad 0\le d<D,\quad z=u-c-m .
$$
The integer $c$ is constant during the digit. With $S_2(X)=s(X\bmod b^2)+\lfloor X/b^2\rfloor$, consider
$$
            X'=X+S_2(X)+1+c-u+e,\qquad e\ge0 .
$$
Keep $u+1$ in the output representation, even at $u=b-1$. On $-b^2\le X<b^2$ the identity of [DigitScales, Section 2](DigitScales.md) gives
$$
 \begin{split}
 d'&=2d+e-D\alpha,\qquad \alpha=\lfloor(2d+e)/D\rfloor,\\
 m'&=m+\alpha-\lfloor(z+d)/b\rfloor-\lfloor X/b^2\rfloor .
 \end{split}                                                       \tag{2}
$$
We only need the lower bound omitting the last term. The two properties used are that $\alpha\ge0$, and $\alpha=0$ requires $d<D/2$ and $d'\ge2d$. In particular $e$ need not be divisible by $D$. Throughout the proof an estimate on one digit applies up to the first exit of its chart.

Put $d_{\rm lo}=\lfloor(D-1)/2\rfloor\le b/2-1$. Whenever $z<3b/4$, a loss of $m$ is at most one and requires $\alpha=0$ and $d\ge b-z>b/4$. The next digit $d'$ is then high, meaning at least $D/2$. In particular losses cannot be consecutive as long as $z<3b/4$. No loss at all is possible at $z<b-d_{\rm lo}$.

**Partial digit.** If $c+m_0\ge C-5$ at entry at any $u_0$, then through the end of the digit
$$
                 m\ge m_0-b/32-3,\qquad c+m\ge r .                 \tag{3}
$$
Indeed the first loss cannot occur before $u=b-d_{\rm lo}+C-5$. At most $L=\max(0,d_{\rm lo}-C+5)\le b/16+79/16$ inputs remain including this one. While the restriction on $z$ holds, there are at most $\lceil L/2\rceil\le b/32+3$ losses. At a first attempted violation,
$$
              z\le b-1-C+5+b/32+3<3b/4 .
$$
Thus the restriction holds at all inputs. Finally $C-5-b/32-3\ge13b/32-143/16\ge b/4+1$ for $b\ge64$, proving (3) by integrality.

**Complete digit.** If $c+m_0-u_0\ge r$ and the remaining length $b-u_0$ is at least $b-\sqrt b$, then $m$ never goes below $m_0$, and the gain by the end is at least one. With $r'$ in place of $r$, the gain is at least $b/7$.

To see this, keep the sequence $d,\alpha$ fixed, use equality in the lower bound from (2), and reduce $c$ to start with $z_0=-R$, where $R=r$ or $r'$. This gives a lower bound on all actual $m$ by monotonicity in $m,c$ in that formula. We use just the two properties after (2) of the retained sequence.

While $z<0$, each step increases $z$ by at most one. A unit increase requires $\alpha=0$ and $d\ge-z$. If $z$ reaches zero, consider the first unit rises out of the successive levels $-R,\ldots,-1$. Set $q_j=\lceil D/2^{j+1}\rceil$ for $j=1,2,3$. Starting at $z\le-q_j$, there cannot be $j+1$ consecutive unit rises on this negative segment. Indeed after $j$ such rises the residue is at least $2^j q_j\ge D/2$. Hence the time to zero is at least $R+G$, with
$$
 G=R-q_1+1+\lfloor(q_1-q_2)/2\rfloor+
                       \lfloor(q_2-q_3)/3\rfloor
                \ \ge\ R-D/6-7/6 .                               \tag{4}
$$
For precision, group the levels with magnitudes in $[q_1,R]$, $[q_2,q_1)$, $[q_3,q_2)$ into consecutive groups of one, two, three respectively, discarding remainders. After the first rise of each group and before the next group's first rise, at least one step does not rise. The last such step still precedes the first visit to zero since $q_3\ge4$. This counts disjoint steps. The estimate on the floors follows by expanding the coefficients of $q_1,q_2,q_3$ as $-1/2,-1/6,-1/3$. If zero is never reached, the final gain exceeds $b-\sqrt b-R>b/7$ directly.

The gain by the first zero is at least $G$. Until the first loss it cannot decrease. For $R=r'$ there is no time for a loss since $R+G+b-d_{\rm lo}\ge b$. Here $G\ge b/7$. For $R=r$, $G\ge b/12$ and at most
$$
                         \max(0,d_{\rm lo}-R-G)\le b/6-2
$$
inputs remain for losses. At most $b/12-1/2$ losses can occur by the nonconsecutive rule. The bound on $z$ is again automatic by first violation since $z\le b-1-R-G+b/12-1/2<3b/4$. Thus the final gain and the gain at every step after zero are at least $1/2$, hence at least one. This proves both assertions. The bound $m\ge m_0$ and the partial digit bounds apply also to truncated runs. In the comparison with decreased $c$, the residual bound is on $m$ and need not describe a path in the original chart.

## 2. A descending clock during a fall

Consider a nonnegative portion
$$
                      v'\le F(v)-A-s(t)                            \tag{5}
$$
on consecutive decreasing clocks $t\ge0$. We use these peak bounds, valid at arbitrary entry clocks:
$$
 \begin{array}{c|c|c}
 A\text{ at least}&\text{entry at most}&\text{peak at most}\\ \hline
 C-2 &2D & 0.15 b^2\\
 C   &3D & 0.15 b^2\\
 C-1 &b^2& 1.15 b^2\\
 C   &H,\ H\ge3D& 2bH .
 \end{array}                                                       \tag{6}
$$
In the first two lines take $\hat c=C-2,C$ respectively. Work within each descending unit block at $u=D-(t\bmod b)$. For $X=b^2-1-v$, using $s(X)=2D-s(v)$, (5) gives
$$
           X'\ge X+s(X)+\hat c-D-u .
$$
Use (2) with $c=\hat c-b$ and write $m_{\rm full}=m+b$, so that
$$
                 -1-v=u-\hat c+d+Dm,\qquad z=u-\hat c-m .
$$
Thus the two counts apply with $\hat c,m$ on this last representation. The initial $m$ is at least $-3,-4$ respectively since $u\le D$, $d<D$ and $\hat c>0$. In either case $\hat c+m\ge C-5$. By (3) we have throughout the first partial block
$$
     m\ge -b/32-7,\qquad v\le C+D(b/32+7)<0.15 b^2 .
$$
At a block change $u=b$ is rewritten as $u=0$, so $m$ increases by at least one. The new $\hat c+m$ is at least $r$. Apply the complete digit bound on every subsequent block, retaining the same peak inequality. In particular $X$ cannot exit through zero downwards. A negative $v$ simply ends the portion.

For the third line, on any nonnegative excess above $b^2$ use subadditivity in the state. The coefficient in (5) loses at most one, and the excess enters at most at $2D$. The first line applies.

For the last line use strong induction on $H$. The third line suffices through $b^2$. Otherwise let $Y=b^l$ be the first power **strictly** above $H$, so $Y\le bH$. Each fresh crossing above it enters at height at most $Dl$. For $l\le b$ the third line on this excess bounds it by $1.15 b^2<bH$, proving the required peak.

For $l>b$ use $j=\lfloor l/2\rfloor$, $V=2bDl$ and split the decreasing clock into aligned blocks of $b^j$ clocks. In a block with nonzero prefix, on the excess above $Y$ the spatial unit is paid for by the prefix, so induction at floor $Dl<H$ bounds the excess by $V$. For transfer at a block change let $m_*=\lceil\log_b(V+2)\rceil$. We have $2m_*+2\le j$, since $m_*\le 4+\log_b l$ for $l>b\ge64$. The first $V+1$ clocks of the new block have cost at least $D(j-m_*)$, so any inherited excess at most $V$ decreases by at least one per step until it ends or falls below the allowed floor. For the final block with prefix zero allow the full $b^j$ steps at a gain of $D(l+1)$ each before a first violation. This is legitimate up to $b^{l+1}$ and
$$
              V+b^jD(l+1)<b^{l-1}\le H,\qquad Y+H<b^{l+1}.
$$
Initial and final truncated blocks are covered by the same argument. This proves (6).

## 3. Starting and recovering on the forward clock

In the signed comparison with digit sum $S_2$ until hitting $b^2$, write the local clock as $bq+u$ with $0\le q<b$. Use (2) with $c=C-1-q$, so
$$
                        X=u-c+d+Dm .
$$
At a unit block change $m$ increases by one and $c$ decreases by one, hence $c+m$ is unchanged. If $c+m\ge r$ at the beginning of a complete digit, the bound in Section 1 propagates and increases $c+m$ by at least one per complete digit. After at most $r'-r\le\lceil b/12\rceil$ such digits, the stronger bound gives gains at least $b/7$. Starting with $m\ge-b/32-7$, ten more complete digits suffice to force $X\ge b^2$, since then $m>b+3$. Throughout, the lower bound on $m$ keeps $X>-b^2$ since $c\le C$. This proves a signed restart from such an aligned input. It also works from any nonnegative local input at clocks through $3b$. Indeed $m\ge-1$, $c+m\ge C-5$, so the partial digit (3) brings it to the same situation. In every case the bound of
$$
                     (4+\lceil b/12\rceil+10)b<b^2                \tag{7}
$$
on the final local clock has room for the delay and the first partial digit.

At the original start $t_0\le I$ the same representation with $q=0$ has $m\ge0$ and $c+m-t_0\ge r$. For $t_0>\sqrt b$ the same proof needs just $b-t_0-r\ge1$ for the unit gain in the case where zero is not reached. This holds since $t_0+r\le C-1$. Hence the initial count never falls below zero and gains at least one through the first digit. There is no negative output. Up to $u=c$ this follows also from the increment bound $1+c-u$, and for later inputs from $m\ge0$. In every later digit the initial count is already at least two and the same nonnegativity follows.

Thus $b^2$ is attained by (7). The targets $jb$ are reached by their own clocks. Indeed unless already stopped the count at clock $jb$ in the new coordinates is at least $2j$, so $X\ge 2Dj-C+1+j\ge jb$. This last argument need only run up to the first hit of $b^2$.

## 4. Passing every higher carry

Take a remaining target $E=j b^h$, $h\ge2$. We use the matched-block construction of [AllDepthThreshold, Section 4](AllDepthThreshold.md) with mesh $b^2$. After the preceding ascent, or at the start if already above the mesh, the state is in a higher mesh block than its clock. Suppose the target has not yet been reached. Take the highest differing digit $k\ge2$ of state and clock, and the next multiple $Y$ of $b^k$ after the clock. Thus $\nu_b(Y)=k$, the state is at least $Y$, and $Y+b^k\le E$ by the form of $E$.

Advance until clock $Y$ or an earlier exit through the top of the common parent of length $b^{k+1}$. The latter either finishes or restores the higher mesh block condition. Until clock $Y$, on each fall below $Y$ the deficit $v=Y-1-x$ starts at most at $Dk-C-2$ since the state digit sum above the pivot is at least $s(Y)$. While the deficit is nonnegative it satisfies (5) with $A=C$, on the decreasing clock $Y-1-t$. By (6) the following bounds hold
$$
 \begin{array}{ll}
        0.15b^2 & (k=2,3),\\
        1.15b^2 &(4\le k\le b),\\
        2bDk &(k>b).
 \end{array}
$$
Each is strictly smaller than $b^k-1$. This validates the complementary calculation up to every input, including before a possible earlier return, and excludes a negative state.

At clock $Y$, set $X=x-Y$, using local clock $t-Y$. If $X<0$ and $k=2,3$, retain the count from the second line of (6). On the final block its $\hat c=C$ and the last output uses $u=b$. As $X=-1-v=b-C+d+Dm$, the signed restart at local time zero with $c=C-1$ has count $m+1$. By the proof of (6) it is at least $-b/32-7$ and the new $c$ plus this count is at least $r$. If the fall itself occurs on the last step, then $v\le3D-C-2$ directly gives the same bounds. This verifies the signed restart for the two small carry orders.

For $k\ge4$, until recovery at local clock $u\ge0$ a nonnegative deficit satisfies
$$
                      v'\le F(v)+1-Dk-C+s(u).
$$
For $4\le k\le b$, $s(v)\le2D+1$ on the stated floor, so through the first $b$ steps each decrease is at least $D+C-2$. This recovers within those steps. For $k>b$, $s(v)\le Dk/10$ since $1+\log_b(2bDk)\le k/10$. Also $s(u)\le D+2$ through the first $3b$ inputs. Each decrease is at least $0.8Dk$, giving recovery by clock $3b$.

For $-b^2\le X<b^2$ and local clocks $0\le u<b^2$ the actual updates satisfy
$$
                      X'\ge X+S_2(X)+C-s(u).
$$
The high prefixes cancel on nonnegative inputs, and on negative ones the extra digit weight is $D(k-2)$. By Section 3 we reach $Y+b^2$ strictly before clock $Y+b^2$. Unless finished the state is again in a higher mesh block. This iteration progresses in the clock and proves the passage assertion. No step uses a prescribed phase.

## 5. Excluding exact hits of lead zero

Use the exact rule with coefficient $a\le C$. The cases $a\le1$ are immediate on a nonzero label by [PhaseBridgeEntry, Section 2](../rivers/PhaseBridgeEntry.md). For $2\le a\le C$ let $r_0$ be least with $2^{r_0}>2a-2$. Then $2a+2r_0\le b+5$. For $64\le b<72$ use $r_0\le6$, and above this range use $2\lceil\log_2 b\rceil\le b/8+5$, by doubling the range from $72$ through $128$ or checking the subsequent jumps at powers of two.

If a first hit at $P$ has height $P+z$ with $0\le z\le a-1$, let $v_j=P-1-x(P-j)$, so $v_0=-1-z$. The last $r_0$ inputs exist at large $h$ by the polynomial floor. They satisfy
$$
 F(v_j)=v_{j-1}+a+j-1,\qquad
              v_j=j+a-2-(a-1+z)/2^j .                             \tag{8}
$$
Indeed for $j=1$ the right side of the first equality is at most $a-1$, and for $j\ge2$ the preceding formula gives $v_{j-1}\le j+a-4$ by integrality. Thus $F(v_j)\le2j+2a-5\le b$ and $v_j<b$. This proves the formula by induction. At $r_0$ integrality fails, as desired.

## 6. Scope at the critical coefficient

The exact rule from a bounded input at clock zero on each prescribed phase has growth at $C$, by the passage assertion. Thus $a_*\le C$. There is no speed $b^2$ or higher at this first coefficient. For clarity apply the good-level proof of [LinearComparison, Section 1](LinearComparison.md) with $\lambda=1/(3b)$, $K=2$ and $L=\sum_{d=0}^D e^{-\lambda d}\ge0.7b$. For the target $b^2 P$ the excluded weight fraction is at most
$$
                \sum_{k\ge3}2Dk/L^k\le 20/b^2 .
$$
Each update covers at most $e^{\lambda(2D+C)}\cdot 2/\lambda<14b$ times the clock weight in good levels. Any $P$ consecutive clocks have total weight at most $L^h$ and the starting weight from $o(P)$ is $o(L^h)$ at fixed $b$. Since $(1-20/b^2)L^2>14b$, an attainment of $b^2P-o(P)$ in those clocks is impossible. By the power and attainment assertions of [CriticalSpeed](CriticalSpeed.md) this gives $V\le b$.

If $V=b^v\le1$, every stabilized hit has strictly positive lead. For $v=0$ use Section 5, and for $v<0$ the last possible output from below $b^{h+v}$ at clock $b^h$ is at most $b^{h+v}-1+a_*+Dv<b^{h+v}$. In [ExactAttainment, Section 5](ExactAttainment.md) the only use of a large base after the speed bound is to remove zero lead. The two collisions there, the protection of a transferred positive input and the density argument of [CriticalLaunches](CriticalLaunches.md) now apply. Thus there is one record per tag and successful inputs at every fixed clock have density one in each phase progression. This last implication assumes $V\le1$. It does not settle the alternative $V=b$ or force all sufficiently large inputs to be successful.

The [checks](verify_two_digit_passage.py) test the count transitions, both time directions, the numerical margins and sample ordinary passages. The estimates above apply to unbounded orders and bases without checking a separate list of labels.
