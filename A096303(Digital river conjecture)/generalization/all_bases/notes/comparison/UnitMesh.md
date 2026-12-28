# Four consecutive coefficient steps for unit passage at a fixed base

**Status.** Conditional finite comparison theorem for $b\ge128$. It uses explicit inequalities on coefficients instead of a limiting phase distribution. The orders of the finite tests are very large. This is a bound on the number of unresolved coefficients and a way to obtain lower passages. It does not decide the first coefficient or ensure positive leads at it.

Use $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, one minimal rotation orbit $\mathcal P$ on a stable nonzero cycle, its exact finite-peak threshold $c$ and first fast line coefficient $g$. In the upper, lower or exact comparison include the actual coefficient $a$ in the phase condition
$$
                      x(t)-t+a-1\equiv2^t p\bmod D,\quad p\in\mathcal P .
$$
Take an integer $c\le A\le\lfloor b/2\rfloor+1$. Write $m=A-c$, $L_r=\sum_{j=0}^D r^j$. Assume $U=m+6<b$ and that there is a weight $1/2\le r\le b^{-1.15/b^2}$ with
$$
 \begin{gathered}
       L_r r^{g-5-A}<1-b^{-3},\qquad
       L_r r^{m+4}>1+b^{-3},\\
     (1+b^{-3})r^{-m-4}(1-r^{U})<(1-b^{-3})(1-r^b).               \tag{1}
 \end{gathered}
$$
In particular $L_r r^{g-c-1}\le1$. All coefficients here refer to the orbit under consideration. As an example, $m=1$, $g-c\ge28$ admits $r=0.90$ since $10(0.90)^{22}<0.99$ and $(0.90)^{-5}-(0.90)^2<0.89$.

## 1. The finite interval

Put
$$
  L_0=b^5,\qquad R_*=b^{20\cdot20^b},\qquad H_0=2R_*^{10}.
$$
Test the **ordered upper** comparison $x'\le F(x)+a-s(t)$, at each integer $-b\le a\le A$. Use any entry clock through $S=b^h$ with starting height at most $B_h=b^{10R_*}(h+2)^{20}$, and require a nonnegative portion. Test at each $H_0\le h\le2H_0$ for attainment by $S$ of
$$
             S-\Gamma_h(a),\qquad
         \Gamma_h(a)=b^{h-L_0-2}+(a+b)b(h+2)^2 .                    \tag{2}
$$
If there is a success write $d$ for its least coefficient. The set of heights, times and starts in this test is finite at a given base. As in [FiniteUnitBracket, Section 1](FiniteUnitBracket.md) only one maximum per phase and clock is required.

**Theorem.** If there is an exact unit line through coefficient $A$ on the orbit, and $a_1$ is the first such coefficient, then the finite test has a success and
$$
                              d\le a_1\le d+4 .                     \tag{3}
$$
More precisely the following two statements hold without the hypothesis of a unit line.

* If there is no success through some $a\le A$, no ordered comparison from the same floor $B_h$ at a coefficient through $a$ passes (2) at any $h\ge H_0$.
* If the test succeeds at $a$, the signed lower conclusion of [FractionalTracking](FractionalTracking.md) holds at $a+4$ and every fixed higher coefficient, with $v=0$. In particular the path hits any simple target $j b^n$, $1\le j\le b$, by its own clock or has a deficit bounded independently of $n$ there, for all sufficiently large $n$.

If the test succeeds on all minimal orbits with the same $A$ satisfying (1) on each, then $d_{i-1}\le d_i+1$ for orbits numbered in doubling order. Indeed delay an upper witness by one step without changing the states and add one to its coefficient, using $s(t+1)\le s(t)+1$. This moves the parameter to the preceding orbit. If the last step would fall outside the interval, discard it. Its gain is at most $Dh+b$ below the target, covered by the increase in (2). At $d_i=A$ the assertion is immediate. In particular $a_{1,i-1}\le a_{1,i}+5$ whenever (3) applies throughout.

## 2. A cell estimate

Use the unit row of [FastTrialGap, (3)–(5)](FastTrialGap.md) at $h\ge H_0-1$. Such heights exceed $b^{b^{25}}$, and $2H_0<b^{b^{b-3}}$ since $200\cdot20^b+2<b^{b-3}$ from $b=128$ onwards. The condition $c-4\le a$ can always be imposed here. At $a\le c-5$ the bounded test used in FastTrialGap gives peak at most $2b^{6s_1}$ from floor $B_{h+1}$, with $s_1=\lceil\log_b B_{h+1}\rceil<h/1000$. This uses [FourUnitSurvival, Sections 1 and 5](FourUnitSurvival.md). All smaller coefficients, including those below $-b$, are excluded as well.

Take any upper portion from height at most $B_{h+1}$ through $S$. A first hit of $S$ by $U S/b$ would require, in units of the full mass,
$$
           1-b^{-3}\le(1+b^{-3})r^{-m-4}
                                  \frac{1-r^U}{1-r^b}.
$$
Indeed sum the bounds on the first $U$ clock children, using the running maximum through the first hit and the negligible initial mass $B_{h+1}/L_r^h<b^{-3}$. This contradicts (1).

Consequently every nonnegative excess above $S$, after removing $U S/b$ in time, has upper coefficient at most $a+1-U\le c-5$. Its crossing size is at most $Dh+b$. The same bounded test gives peak at most $2b^{6s_1}$ in the excess. On the last $b^{7s_1}$ steps a continuing excess decreases by at least one from the high clock costs. Thus we have
$$
            \text{peak}< S+2b^{6s_1}+1,\qquad x(S)\le S+Dh+b         \tag{4}
$$
if present. The order and the actual floor are important here. Merely knowing the eventual cap would not suffice to project to the specified mesh.

## 3. A success gives a lower passage

Apply (4) to the children of a successful test at $h$, with mesh $P=T=b^{h-1}$. In each child remove the matched prefixes. Any inherited excess fits $D(h-1)+b$ and any fresh crossing fits $Dh+b$. Spatial subadditivity preserves the upper inequality and the adjusted phase. The target in (2) is attained first in the last child since $\Gamma_h(a)<b^{h-L_0-1}$ and (4) holds on every preceding one. As in [MeshPassage, Section 3](MeshPassage.md), take the final $l$ children with $1\le l\le|\mathcal P|<b$ chosen for a given incoming parameter. The original floor is below the removed positive pivot, so every resulting witness starts at most at $Dh+b$ and reaches $lP-\Gamma_h(a)$. It reaches even the slightly lower target $lP-b^{h-1-L_0}$ first in the last child by the same bound. Thus the hypotheses of FractionalTracking hold. This proves the second statement of Section 1.

## 4. Failure persists

Assume there is no success through $a$ but that a path at $a'\le a$ passes (2) at some later height. Choose the least such $h>2H_0$. Section 2 permits $a'\ge c-4$. Use the unit arguments in Sections 2–4 of FastTrialGap with the following changes. At the root the mass ratio exceeds $1-b^{-5}$ since both the original allowance and the gap in (2) have mass fraction less than $b^{-6}$. Extract a tree with all descendant ratios at least
$$
                                \beta=1-b^{-4}.
$$
The tree depth, the counts proving (6) there, and the marker construction are unchanged. The floor may be $B_h$ because only the first recorded value is affected by the original entry bound.

For clarity, at a spatial marker $y$ with time prefix $u$ in that proof, put $C=a'+s(y)-s(i)-s(u)$. We have $C\ge c-4$. Select $d'$ as the next spatial digit position with the clock digit **before** it also zero. This is possible in the same groups of $L_0+70$ positions, retaining $L_0+60$ subsequent zeros and leaving at least one position for the preceding digit. Denote the local clock scale $R/b^{d'}$ by $T$.

The next marker cannot be at or beyond $u+b^{1-d'}$. Otherwise the mass test over this length, omitting a relative prefix of order at most $L_r^{-L_0}$, gives
$$
          \beta L_r(1-L_r^{-L_0})
                          \le r^{C-a'}(1+L_r^{-L_0}),
$$
contrary to $L_r r^{m+4}>1+b^{-3}$. The leading zero digits prevent any carry. As in FastTrialGap, if the next time prefix gains at most one unit of digit sum, it must use a single added power. Its duration from $u$ in units of $T$ lies between $b^{-j}$ and $b^{-j}+b^{-L_0-40}$ for $0\le j\le10$. This gives
$$
           \beta(1-L_r^{-L_0})\le L_r^j r^{C-a'}(1+L_r^{-L_0}).     \tag{5}
$$
For $j\ge2$ the short-clock estimate of DeepPassage gives $C>0.91 b^j$. Thus the right side is too small by (1), using $C\ge a'+j(g-5-A)$. For $j=1$ inequality (5) requires $C\le g-6$ by the first inequality of (1). The shift by one spatial power and the proved fast exclusion of FastTrialGap therefore give the same contradiction as in its Section 4.

The remaining case $j=0$ requires $C\le a'$ since $r\le b^{-1.15/b^2}$. This time use the trial at the **smaller unit order** $h'=\log_b T$, where $H_0<h'<h$. At the time marker or a later crossing the last portion above $y$ enters at most at $b^{7s_0}$ with $s_0=\max(R_*,\lceil\log_b(3b(h+2))\rceil)$ as in FastTrialGap. This fits $B_{h'}$ since $h'>h/2$. Thus a gap of at least $b^{h'-L_0-2}$ remains below the new target by the end of the local period. Here $C\ge c-4>-b$, so it is one of the coefficients covered by induction. The time extension of at most $T b^{-L_0-40}$ cannot close this gap. As in Section 4 there, use a pivot $T b^{-L_0-3}$ below the target and the crude estimate on the excess in the extra time. The upper coefficient is at most $2b^6$ and $b[100(b+2b^6)]^2<b^{37}$, which suffices.

We have excluded every case in which the time prefix gains at most one. The decrease of $C$ at each further marker is now impossible by the same finite descent. This proves persistence of failure.

## 5. The first unit line

A unit line at a coefficient $a'\le A$ supplies a trajectory from a fixed height of speed one when it is the first such coefficient and has strict support. We explain why the support is available. In [BernoulliLines, (4)](BernoulliLines.md) at coefficient $a'\le A$, a nonpositive exponent other than zero contributes at most $r^{c-a'}/L_r<1$. At positive exponents use $g$ at exponent one and $b^j-jD$ at $j\ge2$ as in HalfRows. All contributions are strictly below one, by (1). At the first unit coefficient the line itself therefore has strict support, also on a neighborhood of the weight. Apply [SupportedRecords](SupportedRecords.md). A fixed trajectory of speed one eventually passes (2), since the relative error allowance is fixed at this base. Persistence gives $d\le a_1$.

If $d+4\ge A$ the other bound in (3) follows already. Otherwise the ordinary lower passage at $d+4$ gives an exact comparison from a fixed floor reaching $S-O_b(1)$ by $S$. A unit coefficient through $d+4$ must exist. If not, all unit terms in BernoulliLines are also strictly below one, while the passage requires a limiting gain of at least one in the mass coordinate. This proves (3). $\square$

The [arithmetic checks](verify_fractional_tracking.py) include (1) for example parameters and verify the one-step allowance, rotations, and mesh inequalities. In particular (3) is a finite-width conclusion for each orbit. Neither equality of all these thresholds nor early hits for the bounded misses is claimed.
