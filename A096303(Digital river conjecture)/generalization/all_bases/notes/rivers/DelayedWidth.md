# Reducing the height left by a delayed launch

**Status.** Conditional hand argument at a fixed base. The digit weights now control two different comparisons. One bounds the height after an entry at a late clock. The other bounds the time to cross a sequence of spatial cells. The latter uses the [crossing-time inequalities](../comparison/CrossingTimes.md).

Take the notation and hypotheses of [OrbitWidth](OrbitWidth.md) through the two size conditions on $g_i-c$ and $c+D-1$. Thus $C$ is a common early exit coefficient, $c=\min c_i$ is the minimum exact finite-peak threshold and $g_*=\min g_i$ is the minimum first coefficient for speed $b$. Use $N$ of [CircularReturns, (2)](CircularReturns.md) and
$$
             \Delta=C-c,\qquad U=\Delta+N+3,\qquad
             L_z=\sum_{i=0}^{b-1}z^i .
$$

**Theorem.** Let $r=e^{-\lambda}$ with $b\lambda\ge18$. In place of the two digit-weight requirements (1) of OrbitWidth assume
$$
           \boxed{\quad L_r r^{g_*-C}\le1,\qquad
                    \lambda\le1/q,\qquad \lambda U\le\sigma\quad}    \tag{1}
$$
for one of the following pairs:
$$
\begin{array}{c|rrrr}
 q&10000&100000&1000000&4000000\\\hline
 \sigma&0.82&0.86&0.89&0.90 .
\end{array}
$$
Then at every fixed drift the prescribed nonzero label has one meeting class. The allowed $\lambda U$ in OrbitWidth was bounded above by $\log 2$.

## 1. Unit lines and weights

We have $U\le0.05b$ and $g_*-C>2U$. For the latter use
$$
             L_r>L_{r^2}\ge (1-10^{-6})/(2\lambda)>e^{3.6}.
$$
In particular $p_z=\log L_z/(-\log z)$ at $z=r^2$ satisfies $\Delta<p_z$ and $2p_z<p_r\le g_*-C$. These are the two support inequalities (5) of [UnitWeights](../comparison/UnitWeights.md). They were the only use of its preliminary width condition in Section 2 there. For clarity, at $C$ every nonunit line contributes a strict contraction at $z$ by $z^{c-C}/L_z<1$ and $2p_z<g_*-c$. The common exit gives a record limit from zero reaching one by clock one. Thus a first unit coefficient $a_i\in[c_i,C]$ exists on each orbit. Its support is strict on an open interval of weights. Apply [SupportedRecords](../comparison/SupportedRecords.md) as in UnitWeights to obtain the stabilized list, the ordinary unit-speed launches, and the implications of a miss. Zero lead is excluded at these coefficients by ThirdPassage.

Fix one orbit and put $m_i=a_i-c_i$. At any weight $y$ satisfying $m_i\le p_y\le g_i-a_i$, every record limit on this orbit at any coefficient $a$ has increment bound
$$
                  \Delta V_y(f)\le y^{a_i-a}\Delta V_y(t).         \tag{2}
$$
Indeed a line of slope $b^j$ has coefficient at least $a_i+jp_y$. Use $c_i$ for $j<0$, the unit coefficient for $j=0$, $g_i$ for $j=1$ and the bound $b^j/2$ for $j\ge2$ since $p_y\le0.68b$. Thus [BernoulliLines, (4)](../comparison/BernoulliLines.md) gives (2). The weight $r$ satisfies these conditions.

## 2. The delayed height on a single orbit

Take $W_i$ from [CrossingTimes, (3)](../comparison/CrossingTimes.md) at $m=m_i$ and choose an index $j$ realizing its minimum. Write
$$
         s=s_j,\quad y=e^{-s},\quad w=\lceil1.12/s\rceil,\quad
              k=\lceil0.41/s\rceil,\qquad W_i=w+2k .
$$
We have $s\ge\lambda$ because $\lambda\max(m_i,n_j)\le j$ on the chosen row. Also $s\le1/160$, and
$$
             L_y\ge(1-10^{-6})/s>e^j\ge y^{-m_i}.
$$
These scalar checks and $\lambda(W_i+1)<0.32$ are in the [certificate](../comparison/verify_crossing_times.py). Since $p_y\le p_r$, (2) holds at $y$ too.

Write $S=b^n$. At $a_i$ we claim that every nonnegative portion with entry at any time in $[S,bS]$ and height at most $W_i S/b$ has
$$
                       \text{peak through }bS\le (W_i-2)S          \tag{3}
$$
for all sufficiently large orders. This implies the same conclusion for entries at clock $t_0\le bS$ with $t_0\ge K_0(1+x(t_0))$, for a sufficiently large constant $K_0$ at the fixed base. Use the power at or below $t_0$ and then consecutive powers. Each bound on the previous output fits the next input allowance.

**First-cell bound.** At every coefficient $a_i-l$, $0\le l\le k$, an input of height at most $W_iS/b$ at any clock through $S$ gives peak at most $S+O_b(n)$ through $S$. For a hit by clock $(m_i+2)S/b$, (2) at $r$ would require
$$
                 1\le V_r(W_i/b)+V_r((m_i+2)/b).
$$
This is impossible since $r^{W_i}+r^{m_i+2}>1+r^b$, using $\lambda W_i<0.32$, $\lambda(m_i+2)\le0.90$ and $b\lambda\ge18$. After any later hit subtract $S$ in space and $(m_i+2)S/b$ in time. The excess until another full unit of height has coefficient at most $a_i+1-m_i-2=c_i-1$. Each crossing starts with $O_b(n)$ height, so the linear bound of ExactFloor applies. This proves the claim, including at matching time and height pivots in consecutive cells as in UnitWeights, Section 4.

**Induction.** For $l=k,k-1,\ldots,1$ use coefficient $a_i-l$ and prove that any entry through time $bS$ with height at most $W_i S/b$ has peak at most
$$
                        (w+2(k-l))S .                              \tag{4}
$$
For $l=k$ take the weight $y$ in (2) in units of $bS$. The entry mass is at most $1/L_y$ since $W_i<b$. The increase is at most $y^k$, and
$$
                  1/L_y+y^k<1-y^w\le V_y(w/b).
$$
Use $1/L_y\le 1/(160(1-10^{-6}))$ and $e^{-0.41}+e^{-1.12}$ for the last two powers. Strict slack and compactness give (4).

For the induction step use the first-cell bound. On $[S,2S]$ subtract $S$ in both coordinates on the last nonnegative excess over the spatial pivot. It enters at height $O_b(n)$. The coefficient is still $a_i-l$, so (2) gives a uniform fractional gap below $2S$ through that cell, since $y^l<1$. This bound also covers a portion stopping in that cell. A later crossing of $2S$ therefore has delay at least a constant times $S/(n+1)$ after $2S$ in clock time, by the one-step digit bound. An original entry later than $2S$ also requires this much time to reach the pivot.

On every such excess remove $2S$ in both coordinates. Its entry height is $O_b(n)$. Take a power $T$ at or below the delayed entry time on this translated clock, with the time in $[T,bT)$. Then $T\to\infty$, $T\le S$ and the entry height fits $W_i T/b$. On $[T,bT)$ remove another $T$ from time, obtaining coefficient $a_i-l-1$. Apply (4) there for $l+1$ at scale $T$, repeating up through $S$ if needed. Since $w+2(k-l-1)<W_i$ this covers every inherited height. The two units removed in space give exactly (4) at $l$. All uses may stop at a proposed first attainment of $bS$, so the required prefix additions are exact. The same argument applies to delayed crossings after intermediate returns below the pivot. This is the two-cell induction of [FastDelay, Section 3](../comparison/FastDelay.md) at unit speed. Finally remove $S$ in time alone on $[S,bS)$ at coefficient $a_i$ and apply the case $l=1$. This proves (3).

## 3. Passage to the ordinary blocks

We list the changes to OrbitWidth to make explicit where the larger bound on $\lambda U$ is used.

* At $a_i$ the first-cell bound just proved gives the cap of UnitWeights, Section 4 with $W_i$. At the cut $Q=b^{h-1}$ from height at most $W_i Q/b^2$ apply it to cells of length $Q/b$. A hit by $Q$ or a miss within $h^4$ gives a stabilized record and the high alternative as in that proof. Otherwise subtract $Q$ in both coordinates on each later excess. From the delay of order at least $h^3$ and the entry of order $O_b(h)$, (3) bounds the excess by $(W_i-2)Q$ through time $bQ$ whenever used. Thus the low outcome is at most $W_i Q+O_b(h)$, and at a simple cut $dQ$, $2\le d<b$, the high outcome is at least $dQ-h^4$. For the applications from polynomial height the hypothesis on the initial entry holds automatically. The high bound for a successful launch uses the unchanged strict support and its fractional-gap argument.
* By (2) at $r$, CrossingTimes applies on orbit $i$ with its own $c_i,a_i$ and the common $U$. In particular every coefficient through $C+N+2\le c_i+U-1$ excludes a hit of $P=bQ$ by $UQ+o(P)$ from any entry of height at most $W_iQ+o(P)$. The threshold $c_i$ supplies the lower bound in the last-time digit calculation there by ExactFloor. The conclusion is uniform on the finitely many orbits and coefficients in use.
* The preceding exclusion at $C$ gives the finite early list by Section 2 of [WeightedBridge](WeightedBridge.md). Its projection only uses the exclusion through $(\Delta+2)Q+h^4$ from a height at most $Q+o(P)$, followed by the linear bound through $c-1$. The early list has positive lead since $C\le\lceil b/3\rceil$.
* In the physical blocks use the right entrance $W_i Q+O_b(h)$ for the pre-hold orbit $i$. The orbit at the previous unheld end is the same one by OrbitWidth, Section 3. The crossing exclusion now replaces (6) of OrbitWidth. From the right entrance it rules out an early hold through $(\Delta+j)Q+h^4$ in block $j\le N+1$. After any reset it applies on the new orbit from polynomial height. Thus the late cases, the left allowance $(\Delta+j+2)Q$ and the last two blocks use the same arguments as in OrbitWidth, Section 4. In particular the only large right entrance needed in the last two blocks is in block two. The low outcome above is accepted because it uses this same $W_i$. The bounds $\lambda W_i<0.32$, $\lambda U\le0.90$ and $b\lambda\ge18$ give $W_i+U+2<b$.
* Consequently a path missing the terminal list still gives the holds $jQ<t_*<(j+C-a_i)Q$ in $N$ consecutive blocks with successive post-hold orbits. The remaining proof in [VariableHeights](VariableHeights.md) and [WiderGap](WiderGap.md) uses $U<0.139b$, $g_*-C>2U$, the same left allowance, and the stipulated fast bounds. Its inner hold occurs after $0.15$ of the block, hence is late by $U\le0.05b$. No width test at the old weight is needed there. The resulting string of failed fast tests is excluded by CircularReturns, as in OrbitWidth.

This proves the theorem. $\square$
