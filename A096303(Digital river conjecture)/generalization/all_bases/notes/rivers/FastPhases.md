# Long strings of unsuccessful phases at the first fast coefficient

Use [FastReduction](FastReduction.md) for $b$ sufficiently large on a label of period $\ell\ge b^{3/4}$. We keep $D=b-1$, $P=b^r$, $Q=P/b$, $R=Q/b$, $\ell=Gu$, $\gcd(u,b)=1$, $G\mid b^\infty$. Write $s=s_b$, $F(x)=x+s(x)$, and $\sigma$ for doubling on the negative stable cycle. Let $g_i$ be the [first exact speed-$b$ coefficient](../comparison/FastRecords.md) on $\mathcal P_i$, an orbit of size $u$ under $\sigma^G$.

Call a phase $p\in\mathcal P_i$ **good** here if every sufficiently large $x(0)$ with $x(0)+g_i-1\equiv p\bmod D$ gives an infinite nonnegative path of speed $b$ in
$$
              x(t+1)=F(x(t))+g_i-s(t).
$$
This includes every tag having a miss at $g_i$, by FastRecords, Section 4. The property is at speed $b$, unlike the test in [PhaseRectangles](PhaseRectangles.md).

**Theorem (hand proof candidate).** If the physical meeting criterion fails on the label for some drift, then there is a string of $\gg\min(K,G)$ consecutive orbit indices on **each** of which no phase is good. Moreover,
$$
                      G\le 0.02 K
       \quad\Longrightarrow\quad \text{no phase is good on the entire label}.
                                                                    \tag{1}
$$
In particular (1) applies on a label of period comparable with $b$ even when one minimal orbit has close to $b/2$ phases. It uses no restriction on the prime factors of $b-1$. At every phase forced by the theorem there are unsuccessful inputs in
$$
        Q-(1+O(\log b/b))R\le x(0)< Q-2D(r-1)                       \tag{2}
$$
for arbitrarily large $r$, where the choice of order may depend on the requirements of the theorem. All such phases must have only hits in their stabilized tables at their respective coefficients.

## 1. An initial segment of the fast test

Use any failure in the intervals and at the retained indices of [NestedHolds](NestedHolds.md). In the two rows of (3) of FastReduction the time measured from $U$ has horizon $(b-s_0)R$, where $s_0=0$ or $1$. Write $X(t)$ for the depth with this clock origin, $a$ for its coefficient, $p$ for its normalized parameter and $g$ for the fast coefficient on its orbit. Put $J=g-a$. We have
$$
      0\le X(t)<P,\qquad P-m_0Q\le X((b-s_0)R)<P,\qquad m_0=o_b(b).
$$
Here $J/b=\Xi+\Lambda+o_b(1)$, with $1/2<\Xi+\Lambda<0.584$ eventually. For the last bound, [RotationIteration, (3)](../comparison/RotationIteration.md) gives $\Lambda\le p_1$. At the uniform limit the upper endpoint is $p_1=1/(\exp(1)-1)-1/2<0.583-0.5$ by [HalfCell, Section 1](HalfCell.md). Equivalently use continuity of $\Lambda$ at the uniform measure and its upper bound there. The cycle measures approach this limit by [GroupSpeed](../comparison/GroupSpeed.md), and $\Xi\le1/2$.

Take
$$
           W=\lfloor0.405 b\rfloor,\qquad
                 v_i=X(iR)-(J+i)Q,\quad 0\le i\le W .
$$
For **every** such $i$ the ordinary launch at $g$ from $v_i$ has parameter $\sigma^{iR}p$ and fails to be successful. In fact
$$
               Q/20<v_i<Q-2D(r-1) .                               \tag{3}
$$

To prove this, remove $iR$ in time and $(J+i)Q$ in space on the last nonnegative portion above that spatial pivot. The rule has coefficient $g$ since all leading digits add on the required inputs. The available horizon is $(b-s_0-i)R$. The required endpoint in these coordinates is in
$$
                 [\,b-J-i-m_0,\ b-J-i\,)\,Q .
$$
Its lower endpoint is greater than $0.005bQ$ for large bases and its upper endpoint falls short of the matched position $(b-s_0-i)Q$ by a fixed fraction of $P$. From an entry at most $Q/20$, including a fresh crossing, the alternatives of [FastPulse, (4)](FastPulse.md) contradict both bounds. Thus the portion starts at the indicated origin and stays nonnegative, with $v_i>Q/20$. Its phase formula follows from $R\equiv Q\equiv1\bmod D$.

If the ordinary launch at $g$ were successful, continue it to time $Q$ in its own coordinates. The remaining $(s_0+i)R$ steps have gain at most $(s_0+i+o_b(b))Q$ by [TightSpeed, (1)](../comparison/TightSpeed.md), stopping at a proposed first attainment of $P$. Thus even $P-Q$ cannot be reached at the end, contrary to FastRecords. No such tag has a miss, so [FastOneUnit](../comparison/FastOneUnit.md) is available. If $v_i\ge Q-2D(r-1)$, remove one more $Q$ from position. The signed order below this new pivot is $r-1$ and the adjusted coefficient is $g+1$. The target $(b-J-i-1)Q$ is reached by $(b-J-i-1)R+1$, using one step to repair a bounded miss. This time fits and gives the forbidden first hit of $P$. This proves (3).

## 2. The inputs are just below one cell

Fix $i<W$. On the first $R$ clocks of the launch from $v_i$ let $z=x-Q$. Its endpoint is $v_{i+1}>Q/20$, and its first nonnegative entry has clock $T$ and height $O_b(r)$. We claim
$$
                           T<R/b+O_b(r).                           \tag{4}
$$
Indeed while $z\ge0$ it has coefficient $g+1$ up to first attainment of $Q$. On the portion beginning with its first entry, or any new nonnegative run, remove $R/b$ from time if $T$ is at least $R/b+C_b r$. The coefficient becomes $g$ with a delay at least $C_b r$ and with the same orbit. Apply the first property of [FastRecords, Section 1](../comparison/FastRecords.md) at time scale $R/b$, position scale $R$, with $C_b$ sufficiently large. Its proof at the first nonempty list uses this property at $g$. Each peak through the remaining clocks is $o_b(Q)$, precluding attainment of $Q$ and contradicting $v_{i+1}>Q/20$. This proves (4).

TightSpeed from $v_i$ to $Q$ with subdivision depth two, position scale $Q$ and time scale $R$, now gives
$$
             Q-v_i\le(1+O(\log b/b))R+3R/b+o_r(R).
$$
Together with (3) this proves (2) at every phase in the consecutive string
$$
                          \sigma^{iR}p,\qquad 0\le i<W .             \tag{5}
$$
The argument uses the next cut to obtain the narrow strip. The final available cut need only satisfy (3).

## 3. Covering a large orbit using either window

We give the arithmetic argument for $u>W$. Then $G\le2$ since $Gu\le b-1$. Also $u<b/2$ by HalfCell. For odd $b$ the odd modulus is at most $(b-1)/2$, while for even $b$ the order $u$ is odd and divides the even totient of the odd modulus.

Use just the consecutive indices of $I_1$ in NestedHolds. No indices are excluded here since the number of excluded orbits is $O(G/b)$. For a fixed pre-hold orbit take $N=\lfloor0.015 K\rfloor$ of these indices in decreasing order spaced by $G$. On this orbit use $\sigma^R$ as generator. In these coordinates the strings (5) have starting indices
$$
         t_0+j s_z+\epsilon_j b\bmod u,\qquad
             0\le j<N,\quad \epsilon_j\in\{0,1\},\qquad
                     s_z=G b(D+z),\quad z=Q^{-1}\bmod u .           \tag{6}
$$
Indeed the starting phase of the first window in FastReduction is $\sigma^{(q-3)Q-1}p_j$ in its physical indexing and the second window adds $Q$ doublings. A decrease of $G$ physical indices changes the first exponent, including the change of $p_j$, by $G(P+1-Q)$. Divide by $R$ modulo $u$ to obtain (6), using $G\mid R$ and $(G,u)=1$.

**Claim.** Some $z$ in the multiplicative subgroup generated by $b\bmod u$ makes the strings in (6) cover the entire orbit, for *all* $t_0$ and choices of the two windows.

Suppose to the contrary that at every such $z$ some residue can be omitted. The unshifted points $j s_z\bmod u$ must then lie in a union of two arcs of lengths at most $u-W<0.20u$, since missing a residue with a string of length $W$ allows only $u-W$ consecutive starts. Two of the first three points are on the same arc, hence a step $q s_z$ with $q=1$ or $2$ has a signed representative of absolute value at most $0.20u$. The largest complementary gap has length at least $0.30u$. The polygonal path using this signed step from zero through the points $jq s_z$, $0\le jq<N$, cannot cross that gap. Consequently the total absolute displacement is at most $u$. In particular
$$
                       \|2s_z/u\|\ll 1/N
$$
for every $z$, where $\|\cdot\|$ denotes distance to the nearest integer.

Thus all residues $2G b^a$ for integers $a\ge0$ have representatives $e_a=O(u/N)=O(\log b)$. To see this, $z=1$ supplies $2G b^2$ and $z=b$ supplies $2G(2b^2-b)$, which together give the assertion for $2G b$. Subtract the constant term $2G bD$ from the other residues $2s_z$. The identity residue is $e_0=2G$. Take the representatives of least absolute value. The congruences
$$
                    e_i e_j\equiv 2G e_{i+j}\pmod u
$$
are equalities of integers for large $b$, since both sides are $O((\log b)^2)=o(u)$. The numbers $e_i/(2G)$ therefore form a finite multiplicative group of rationals, so $e_1=\pm 2G$. This yields $u\mid2(b-1)$ or $u\mid2(b+1)$.

In fact $u\le(b-2)/2$. For even $b$ use the strict bound $u<b/2$, and for odd $b$ use that a nonzero period is less than the odd modulus. For either sign, $2(b\pm1)/u$ is strictly greater than four and strictly below five for sufficiently large $b$ since $u>W$. This contradiction proves the claim. The common progression step in this argument differs from the one for the unit clock in PhaseRectangles, and the bounded absolute number of allowed arcs removes the need for a large prime factor.

## 4. Physical consequence

Assume nonmeeting at some fixed drift. The intervals with the table merger in [FastReduction, Section 3](FastReduction.md) give failures at every height in each such interval. For $u>W$ choose inside these intervals the progression giving the $z$ just proved, which is possible since the intervals have length tending to infinity. By (5)–(6) every phase has unsuccessful starts in (2) at every selected order. This proves (1) in this case.

If $u\le W$, each single string (5) already covers its whole orbit. Use the first interval of physical indices $I_1$, where there are $\ge0.039 K$ consecutive indices and the pre-hold orbit advances by one at each. For $G\le0.02K$ we can ensure at most $O(G/b)=O(1/\log b)$ excluded orbits, hence none for sufficiently large bases. This proves (1). For larger $G$ there are only $O(1)$ omitted indices, so some string of $\gg K$ consecutive indices remains. Shrink to at most $G$ indices if needed and choose a recurring string along an unbounded subsequence, possible at fixed $b$. This proves the remaining assertion. $\square$

The [checks](verify_fast_phases.py) cover the shifted test, the small deficit launch at $g+1$, the two alternative rotation steps and the arithmetic of missing arcs. The theorem gives a sufficient test for coalescence. It does not prove the existence of a good phase.
