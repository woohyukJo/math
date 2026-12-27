# Tracking one finite near hit with two additional units

Use [FiniteUnitBracket](FiniteUnitBracket.md) with $b$ sufficiently large, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and a minimal rotation orbit $\mathcal P_r$ in a nonzero stable cycle. Suppose at coefficient $d$ in $c_-<d\le C$ **one** ordered upper witness on this orbit passes (2) there, at height $k\le n\le 2k$. Here $k=\lfloor b/\lceil\log_2 b\rceil^8\rfloor$. In what follows put
$$
 l=n-1,\quad j=l-4,\quad S=b^l,\quad Z=b^j,\quad
 W=Z+b^2,\quad K=Dl,\quad a=d+2 .
$$
Thus $K=o(b^2)$, $W=o(S)$ as $b\to\infty$, and the original target is $bS$ with error $\Gamma_n(d)<W$.

**Theorem.** Write $P=b^h$ and $H=Dh$, with $h$ sufficiently large after fixing $b$. On the signed rule
$$
 \begin{split}
 x'&=x+\sigma_h(x)+a-s(t)+D\lambda_t,\qquad \lambda_t\in\mathbb Z_{\ge0},\\
 \sigma_h(x)&=s(x\bmod P)+\lfloor x/P\rfloor,\qquad
                    x-t+a-1\equiv2^t p\bmod D,\quad p\in\mathcal P_r ,
 \end{split}                                                       \tag{1}
$$
start at clock zero, one or two with $-2H\le x<P$. For every $E=iP/b$, $1\le i\le b$, the path reaches $E$ by clock $E$ or has
$$
                              x(E)\ge E-O_b(1).                      \tag{2}
$$
It never exits below $-P$ before stopping. The same assertion holds at every larger coefficient through $C$, using the phase with the actual coefficient.

We prove this via the matched levels of [TwoUnitTransfer](TwoUnitTransfer.md). There are two differences of importance. The upper witness need not attain its target exactly. Also the length exponent $l$ is $o(b)$, whereas that note uses an exponent of order $b^{b+2}$. A short recovery by the speed-$b$ estimate replaces a bound by a fixed number of steps at the smaller matched orders.

## 1. A witness for each incoming phase

Let $\xi$ be the original witness's phase at the deadline $bS$, extended by doubling if the witness ends earlier. For any $p'\in\mathcal P_r$ choose $1\le t\le|\mathcal P_r|\le b-2$ with $2^{tS}p'=\xi$ modulo $D$. There is an ordered upper witness $U$ at coefficient $d$, phase parameter $p'$ on the local clock, reaching
$$
                        tS-\Gamma_n(d)\quad\text{by }tS             \tag{3}
$$
from height at most $D(l+1)+2b$ at a clock $i_0<V_0S/b$, where $V_0=C-c_-+6$.

Here are the details of extraction. Divide the original witness into $b$ cells of length $S$. Apply [FiniteUnitBracket, (5)](FiniteUnitBracket.md) on nonnegative portions above the corresponding matched pivot. In the first cell the original $H_n$ fits. Each inherited excess is at most $2b$, and every new crossing enters at most at $D(l+1)+2b$. Spatial subadditivity suffices for the upper inequality when continuing past a cell. These bounds show that the near hit must be in the last cell. On the final nonnegative portion above $(b-t)S$ remove this prefix in both time and position, restricting to inputs at or after its time. The result has the required entry bound and phase.

The proof of [FiniteMesh, Section 3](FiniteMesh.md) that $i_0<V_0 S/b$ uses only upper comparisons and also rules out this near hit. Indeed after this delay in the first cell subtract the time prefix $V_0 S/b$ to get coefficient $d-V_0<c_-$ and a peak at most $b^{3q}$ by FasterMargin, with $q=\max(h_0,\lceil\log_b(D(l+1)+2b)\rceil)$. In every later cell numbered $i=1,\ldots,t-1$ subtract $iS$ in time and $(i-1)S$ in position on nonnegative portions. The coefficient is at most $d-1$. The first inherited height $b^{3q}$ fits the entry allowance of (5) there, and (5) gives height at most $S+2b$ at the end and peak $S+S^{1/4}$ in that cell's coordinates. If $d-1=c_-$, use the arbitrary-floor estimate directly from exponent at most $3q+1$ for this first cell, and the same or a smaller floor thereafter. The original peak is thus below $tS-\Gamma_n(d)$. This also treats a late start after the first cell, proving the assertion.

## 2. A tracking margin and a reverse estimate

The margin satisfies
$$
        F(g)\le W+2\qquad(0\le g\le W,\quad g\equiv2\bmod D).        \tag{4}
$$
Below $Z$ this follows even from $F(g)\le Z-1+Dj$ and $Dj<b^2$. Above or at $Z$ remove that digit and use the one-unit bound on $[0,b^2]$ of [ExactLiftMargins](ExactLiftMargins.md).

For a matched positive level $B$ which is a multiple of $S$, let $q=\nu_b(B)$, $K_B=Dq$. At zero use $q=h$. Set
$$
                         R_B=10W+4bK_B<b^q/2 .
$$
We claim that the decreasing-clock upper comparison at coefficient $-a$ on the negative stable cycle, with entry and restart floor
$$
                           M_B=\max(2W,K_B+|a|+2),
$$
has peak at most $R_B$. Its phase at a clock $u$ is the reversed expression $r-u-a+1\bmod D$, doubled at each step.

For $K_B\le4W$ use the pivot $Y=6Z>M_B$. An excess at or above $Y$ enters at a floor $D(j+1)+|a|+2$, and uses coefficient at most $-a+6$ with the phase preserved. The proof of [ExactLiftMargins, (8)](ExactLiftMargins.md), starting with $d_0=1-C$, bounds the peak of that excess by
$$
       b^{\max(h_0,\lceil\log_b(D(j+1)+|a|+2)\rceil)
                        +2+3(-a+6-d_0)_+}=o(Z).
$$
Here $h_0$ is the exponent of FasterMargin enlarged to at least 20, and both $h_0$ and $C-c_-$ are $o(k)$. The height of a crossing follows by bounding digits below $6Z$. This proves the first case.

For $K_B>4W$ use the least power $Y=b^m\ge 2K_B$. The same proof with entry floor $Dm+|a|+2$ and coefficient $-a+1$ gives $o(Y)$ uniformly since $m\ge j$ and $\log_b(Dm+|a|+2)=o(m)$. Thus the peak is at most $2Y\le4bK_B$. This proves the reverse estimate.

When a matched level $B$ is attained between $B-b^q$ and its own clock, wait for its deadline unless the final target is hit. A return below it may require watching a higher level $B'$ instead. As in [TwoUnitTransfer, Section 2](TwoUnitTransfer.md), at a fall from $x\ge B$ at time $t<B$ take the highest differing position $q'$ between $x$ and $t$, and the next multiple $B'$ of $b^{q'}$ after $t$. Then $q'\ge q$, $B\le B'\le x$ and $q'=\nu_b(B')$. The new deficit from $B'$ is at most $K_{B'}+|a|+2$. While below $B'$ the deficit $r=B'-1-x$ satisfies
$$
                           r'\le F(r)-a-s(B'-1-t).                  \tag{5}
$$
The two equal-length complements give exactly the required phase. The reverse estimate proves its own chart bounds. At a return resume waiting. A position within $2W$ **below** $B$ in the stated time interval also suffices to begin this procedure by (5). Hence one reaches a matched start at this or a higher level with deficit at most $R_B$ for the level used. During a wait at a positive level the true position stays positive.

## 3. Recovery inside the first cell

From a matched start at clock $B$ with $x(B)\ge B-1-R_B$ take the excess $z=x-B$, local clock $i$. At the origin allow the stated initial clocks and heights. Stop this part whenever $B+S$ is attained, in which case use the preceding wait. Until then, for $z<0$ and $r=-1-z$ the local inequality is
$$
                        r'\le F(r)+1-K_B-a+s(i).                    \tag{6}
$$
We claim return to $z\ge0$ by $i=16Z/b$ if needed.

If $q\le10l$, the initial deficit is below $11Z$, since $W=Z+b^2$. Add $12Z$ to $z$ during its initial negative run. For $0\le y=z+12Z<12Z$, complementation at the one-digit level $12Z$ gives
$$
                    y'\ge F(y)+a+D(q-j)-12-s(i) .
$$
This also holds at the origin. The coefficient exceeds $\lceil b/2\rceil+8$ because $q-j\ge4$. Thus [SpeedB, part 1](SpeedB.md) forces the return by $12Z/b+1$ without an intervening negative $y$. The explicit proof there works uniformly for the target $12b^j$ here. As in ExactLiftMargins, Section 4, the final step after the line barrier uses only $Dj-s(r)+\lceil b/2\rceil+7>8b$ for $r<8b$, true for large $b$ since $j\to\infty$. Internal carries of order $m$ below the target have room at least $b^m$ as in the proof for a one-digit multiple.

For $q>10l$ the sum of $s(r),s(i),1+|a|$ for $r\le R_B$, $i\le16Z/b$ is below $K_B/2$. Indeed the two digit lengths are at most $j+O(1+\log_b q)$ and $j+1$, respectively. A deficit therefore decreases by at least $K_B/2$ per step. Even including the two possible clocks of delay, the required time is at most
$$
                         3+20W/K_B+8b<16Z/b
$$
since $q\ge l\to\infty$. These arguments keep the chart valid by first crossing.

For a new fall before local time $V_0 S/b$ the deficit enters at most at $K+O(b)$ and $s(i)\le D(l-1)+V_0$. Thus in (6) the coefficient added to $F(r)$ is at most $-D-a+V_0+1\le-\lceil D/2\rceil-3$. The invariant ceiling in [SpeedB, Section 1](SpeedB.md) gives a bound $O(b(K+b))=o(W)$ throughout each such negative run. The proof uses the unrestricted ceiling, since the digit cost was dropped. We have proved
$$
                        z(i)\ge-o(W)\quad
                   (16Z/b\le i\le V_0 S/b)                         \tag{7}
$$
until the stated stop, uniformly in the matched order. Here $o(W)$ refers to large $b$.

## 4. Tracking the witness

Take a matched start at $B<E-bS$ and the upper witness (3) for the phase at $B$. Start tracking it at
$$
                          i_*=\max(i_0,16Z/b).
$$
If $i_*=i_0$, its initial height is $O(K+b)$. Otherwise use the finite-height estimate of [FiniteMesh](FiniteMesh.md) at the **smaller** order $j$ and clock $16 Z/b$. The initial height fits $H_j$, $V_0>16$ and $j\ge(\log b)^{35}$. Thus $U(i_*)<Z/2$ and the witness cannot have finished before this clock. By (7) one has $U(i_*)-z(i_*)\le W$ unless already waiting.

At any input of the group stop for the next matched level when that level is reached by its own clock. Otherwise write $i=q_0 S+w$, $0\le w<S$, so $z<(q_0+1)S$. On $z\ge0$, writing $z=q_1S+y$, $0\le y<S$, gives $q_1\le q_0<b$ and
$$
              s(B+z)-s(B+i)\ge s(z)-s(i)
$$
by subadditivity on $B/S+q_1$ and $q_0-q_1$. On $-W\le z<0$ the lower digit used in the tracking comparison is $K-1-s(-1-z)$, by complementation at $B$ and time subadditivity. This covers $B=0$ with (1).

The difference $U-z$ is $2\bmod D$. If $z\le U$, subadditivity and (4) give $U'-z'\le F(U-z)-2\le W$. For $z<0$ this uses
$$
          1+s(U)=s(S+U)\le K-s(-1-z)+s(U-z)
$$
when $U<(b-1)S$, true up to the witness's final input since $t\le b-2$. If $z>U$, the new difference is at most $D(l+1)-2<W$ by the digits of $U$. Thus the bound holds through attainment in (3), or one has stopped earlier to wait. These inequalities use only the upper rule for $U$. They permit all the boosts in (1).

At the witness's final output the true position is at least $B+tS-W-\Gamma_n(d)>B+tS-2W$. If not already waiting, this is in the last cell before its matched deadline since $2W<S$. The waiting argument after (5) applies, also when this is only a near hit. Thus every group moves to a higher matched level by its clock or reaches the final target. A matched level within $bS$ of $E$, strictly below it, has order at most $l+1$ for $h>l+3$. Its deficit allowance is therefore bounded at fixed base. We obtain attainment of $E-O_b(1)$ by $E$. If $E$ is missed, complementation below $E$ and the [reverse bound](AnyStride.md) from a fixed floor give (2), as in LowerTerminal. The remaining inputs are positive, since the floor stays bounded.

To raise the coefficient use the position translation in [LowerTerminal, Section 1](LowerTerminal.md). Adding the increase in coefficient to the position restores (1) at $a$ with a nonnegative extra multiple of $D$. A near hit suffices and the reverse argument at the actual coefficient handles any final gap. This proves the theorem. $\square$

## 5. Ordinary starts and terminal records

Take any coefficient $a'=a+\delta\le C$ with $\delta\ge0$, and any ordinary start at clock $t_0$ with
$$
                         x(t_0)\ge t_0+S .
$$
Use $y=x+\delta$, which follows the lower rule at $a$ with nonnegative boosts for as long as $x$ is nonnegative. This follows from $s(x+\delta)\le s(x)+\delta$ and the phase congruence. The first positive multiple $B$ of $S$ strictly after $t_0$ is already attained by $y$ and the start is inside $[B-S,B]$. Begin with the wait in Section 2. Use the same waits and groups indefinitely, with every pivot positive. There is no need to stop at a last target. Every finite step uses the same initial strip of the comparison, or one may first work up to arbitrarily high targets.

Throughout a wait before a watched level $B'$, the lag of $y$ relative to the clock is at most $R_{B'}+1=O_b(1+\log B')$. The true position is positive since the lower bound on $y$ is $B'-1-R_{B'}$, with $R_{B'}<b^{\nu_b(B')}/2$ and $\delta=O(b)\ll S$. If the watched level changes the same bound holds for the new one. Each watched level has been attained or approached within $2W$ at the start of its wait. By [LinearComparison](LinearComparison.md) on the ordinary path from a fixed initial input, every such level is $O_b(1+t)$ at later times $t$. During recovery at $B$ the lag is at most $O_b(1+\log B)$, including the allowed initial deficit. During tracking it is at most $bS+W$ since $U\ge0$. Thus all inputs remain positive and
$$
                             x(t)\ge t-O_b(1+\log(2+t)).
$$
This implies $a'\ge a_0$ since coefficients below the whole-cycle upper threshold have bounded peaks from a fixed floor. The upper bound $x(t)\le t+O_b(1+\log(2+t))$ now follows for $a'\le C$ from [FirstUnitCoefficient, Section 1](FirstUnitCoefficient.md) and [LogarithmicError](LogarithmicError.md). This gives actual unit speed.

Consequently, if the range $[a,C]$ is nonempty, [LowerTerminal, Section 2](LowerTerminal.md) gives the common stabilized table with one record per tag for the unboosted and physical signed rules throughout this range. Its proof uses (2) as the lower input and the upper estimates just cited. The activity assumption in LowerTerminal was used to supply the lower input, which has been proved here from a finite near hit.

See the [checks](verify_finite_unit_bracket.py) for the margin, translated recovery, reversed waits and the near-hit extraction. They do not perform the test at unbounded bases.
