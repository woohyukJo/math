# The short initial window needed for a second-layer exception

Use [SimultaneousCoverage](SimultaneousCoverage.md). In a failed run take an index $S+4\le j\le N$ with one repetition, and use its orbit $r$ after the repetition. Write
$$
 \begin{gathered}
   c=c_r,\quad v=C-c,\quad q=j+v,\quad P=b^h,\quad Q=P/b,\quad
      R=Q/b,\quad H=Dh,\quad D=b-1,\\
   J=\lfloor b\omega/100\rfloor,\qquad
                       J_0=\lfloor b\sigma\omega\rfloor .
 \end{gathered}
$$
The following argument also applies at any index $3\le j\le N$ satisfying (3)–(4) of SimultaneousCoverage in a failed run. Let $t$ be the held input clock, and $t_*$ the entry clock of the last uninterrupted nonnegative portion **after** the repetition ending at $P$. Thus $t\le t_*$. At the reset the new depth is taken on the same clock as the input. Its height and all fresh entry heights are $O_b(h)$. Write $y(i)$ for the depth at clock $i$, with the input value understood at the held clock. Let $Z_{1,h-1}(r)$ be the loss at the first layer of the record count in SimultaneousCoverage.

**Theorem.** We have the unconditional restriction
$$
                        t\le t_*<(q-1)Q+2R .                       \tag{1}
$$
In addition at least one of the following holds.

1. The first layer alone pays for the failure on this orbit, in the sense that
$$
                              Z_{1,h-1}(r)\gg J_0 .                \tag{2}
$$
2. We have $v\ge2$ and
$$
     \boxed{\quad (q-2)Q+2<t\le t_*<(q-2)Q+3R,\qquad
                           y((q-1)Q)>JR .\quad}                   \tag{3}
$$

In particular when $v=1$, (2) is compulsory and $jQ<t<jQ+2R$. When $v\ge2$ it is important to keep alternative (2). We have not confined all repetitions to the union of two short windows.

## 1. Removing one extra prefix digit

On a clock interval starting at $aQ+kR$ and ending at $(a+1)Q$, subtract $aQ+kR$ from the clock. On the inputs of a nonnegative portion the coefficient becomes $C+j-a-k$, since both clock prefixes add exactly. The new normalized phase is in the same rotation orbit for large $h$, as both shifts are multiples of $R$.

For $a=q-1$, $k=2$, or for $a=q-2$, $k=3$, the new coefficient is exactly $c-1$. A portion from height $O_b(h)$ after this prefix has peak on this interval at most
$$
                            (2+3\Delta)R+O_b(h)<JR .                \tag{4}
$$
Indeed if $c=a_0$ this is the subcritical upper bound. Otherwise use [FirstUnitCoefficient, (6)](../comparison/FirstUnitCoefficient.md) at coefficient $c-1$ on the indicated orbit, with cell length $R$ and total duration at most $bR$. There is no continuing table at $c-1$ by minimality. The entry can have any clock in the interval. Here $\Delta=o(J)$.

Suppose $t_*\ge(q-1)Q+2R$. If before $qQ$, (4) gives height at most $JR$ there. If at or after $qQ$, use the fresh entry directly. Subtract $qQ$ in time and apply the dichotomy at $c$ from [LinearClasses, Section 1](LinearClasses.md), with horizon $(b-q)Q$. Either the depth is at most $(3+3\Delta)Q+O_b(h)$ or it is $(b-q)Q+O_b(h)$. Both are excluded by $J_0 Q\le w_j<0.8P$ and $\Delta=o(J_0)$. As in SimultaneousCoverage, a hit followed by a macroscopic fall is impossible. This proves (1).

If $t_*\ge(q-1)Q$, we have precisely a first-layer comparison at $c+1$ with polynomial entry and end $w_j$. If $t_*<(q-1)Q$ but $y((q-1)Q)\le JR$, the same first-layer comparison has the larger entry allowance. Both give (2) by Section 2 of SimultaneousCoverage using cut three for the latter case. This includes $v=1$ by the strict lower bound on $t$. Otherwise $v\ge2$ and (4) at $a=q-2,k=3$ now forces $t_*<(q-2)Q+3R$.

Finally let $T=(q-2)Q$. At a reset with $T<t\le T+2$, the post-reset comparison is a signed launch at $c+2$ with initial clock one or two after removing $T$. It would reach $(b-q+2)Q-O_b(1)$ by that deadline by [LowerTerminal, Section 1](../comparison/LowerTerminal.md). This contradicts the endpoint bound. This proves (3). $\square$

## 2. The position at the short window

On alternative (3) we have, for large bases and then large heights,
$$
              5H-o_h(H)\ \le\ P-y(T)\ \le\ (3+o(1))Q .             \tag{5}
$$
Here the first error is at the given base, and in the second we take the limsup in height before the limit in the base.

For the upper bound, before the hit $y$ is nonnegative. Indeed a fresh entry before the hit cannot reach $P$ through the exceptional time range by [ExponentialGrid](ExponentialGrid.md). Use the clock from $T$ with coefficient $c+2$, and the next spatial pivot above $y(T)$ on the grid of spacing $R$. The cost of reaching this pivot is at most $R$ in the increase. On the excess a fixed fraction of $Q$ cannot be gained in less than that fraction of $R$ in time, up to a vanishing normalized error. Here is the detail for the three periods needed. Split each of the next three periods of length $R$ into $\lceil\sqrt b\rceil$ groups of length at most $\lceil b/\lceil\sqrt b\rceil\rceil R/b$. Round the lengths in units of $R/b$ and keep all grid endpoints. At each group use the next pivot on the $R$ grid above the running maximum, up to the first hit of $P$. Charging $R$ for that pivot and removing the clock prefix at the group start gives the bound of [SpeedBCeiling, (2)](../comparison/SpeedBCeiling.md) at the smaller scale. In fact a spatial pivot up to $P$ in units of $R$ has digit sum at most $2D$ and the removed clock prefix in units of $R/b$ has digit sum at most $D+2$. The changed coefficient is within $4b$ in absolute value. Subadditivity supplies the upper rule in space, and each fresh entry is $O_b(h)$. Thus each period costs at most $(1+O(b^{-1/12})+o_h(1))Q$, including the $O(\sqrt b R)$ total rounding charge. The extra tentative output at the held clock costs $O_b(h)$. This proves the upper bound.

For the lower bound suppose $P-y(T)\le(5-\delta)H$ for some fixed $\delta>0$. Before the repetition set $z=y-P$ and use assigned clock $i-1$. Thus $(i+1)P-1-y=iP-1-z$. At original input $i=T$ the following actual step has signed depth
$$
                          z'=z+H+c+2-s(-1-z)
$$
at assigned local clock zero. The two inputs thereafter have the same negative rule with the further costs $s(1),s(2)$ while still negative. This is the physical signed convention of [GapRows](GapRows.md), since $s(T+l)=q-2+s(l)$ for the clocks in use. At a first nonnegative value we have exactly the post-reset depth on its usual clock, and the subsequent signed rule is unaltered. The normalized phase in these coordinates is the post-repetition phase, rotated by the clock origin. Thus by clock two the signed depth is at least $-(2-\delta)H-O_b(\log h)$, or the reset has occurred by then. Either way the signed launch of LowerTerminal applies. This is impossible as in Section 1, proving the lower bound of (5).

## 3. The preceding period

If $\int\|x\|\,d\mu_b(x)$ is bounded below by a positive constant on the negative stable cycles, let $\beta=\Xi+\Lambda$. At the clock one period before (3),
$$
                       y(T-Q)/P=\beta+o(1).
$$
Indeed the coefficient in that period is $c+3$, with $(c+3)/b=-\Lambda+o(1)$. From a depth at least $(\beta+\delta)P$ the spatial pivot argument of [PassageExponent, Section 2](../comparison/PassageExponent.md) forces the hit strictly within that period. The removed spatial pivot is at least $\delta P/2$ in size, so there is slack in the deadline. From at most $(\beta-\delta)P$, the upper exclusion in that note precludes the depth in (5). Both contradictions work for every sufficiently small fixed $\delta>0$.

In fact on $0\le i\le Q$,
$$
          \frac{y(T-Q+i)}P
              =\min\!\left(1,\ \beta+\frac iQ\right)+o(1).
$$
Use the first transition of [PulseProfile, Section 4](PulseProfile.md) on any subsequence where $\beta$ converges, with starting spatial fraction $1-\beta+o(1)$. There is no hold in this cell and the endpoint has depth $P-o(P)$ by (5), forcing the stopping time there to be $1-\lim\beta$. This gives the formula by subsequences.

## 4. A density consequence

For any fixed orbit $r$ the upper density of the orders where (2) holds is $O(u/J_0)$ by (5) of SimultaneousCoverage. This bound does not depend on which index in the failed run was used. For example if $g\le N/2$ and $u=o(J_0)$, choose any one orbit. For all but a set of heights of upper density $o(1)$ as $b$ grows, any failed run must have (3) at **every occurrence** of that orbit in the range considered. No frequency assumption on the starting depths is used.

The [checks](verify_coverage.py) include the held-clock reindexing, the two removed prefixes and the density charges.
