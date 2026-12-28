# Matching the width of an entrance to its orbit

**Status.** Conditional hand argument at a fixed radix. We improve the digit-weight test of [WiderGap](WiderGap.md). The earlier bounds on the two comparison speeds are unchanged.

Let $b\ge10000$, $D=b-1$, and fix a nonzero label of doubling modulo the odd part of $D$. Use the stable negative lift and its rotation orbits $\mathcal P_i$, indexed in doubling order, as in [VariableHeights](VariableHeights.md). For each orbit use the exact finite-peak threshold $c_i$ of [ExactFloor](../comparison/ExactFloor.md) and first speed-$b$ coefficient $g_i$ of [FastLines](../comparison/FastLines.md). Let $c=\min_i c_i$, $g_*=\min_i g_i$ and take $N$ from [CircularReturns, (2)](CircularReturns.md), including the minimum with the number of orbits.

**Theorem.** Assume $\max_i c_i\le C\le\lceil b/3\rceil$, common early exit at $C$ in the sense of [WeightedBridge, Section 1](WeightedBridge.md), and
$$
        \max_i g_i-c\le0.68b,\qquad c+D-1\ge\lceil b/2\rceil+8 .
$$
Write $\Delta=C-c$, $U=\Delta+N+3$ and $L_z=\sum_{k=0}^D z^k$. Suppose some $0<r<1$ satisfies
$$
      \boxed{\qquad L_r r^{g_*-C}\le1,\qquad
                     r^{-U}+r^{b-\Delta-2}<2 .\qquad}               \tag{1}
$$
Then at every fixed integer drift $e\ge0$ all permitted starts on the chosen label meet, allowing unequal step counts.

For $r=\exp(-u/b)$ the new exponent difference in the first test is measured from $C$. In the second test, when the final power of $r$ is very small, the allowed upper exponent approaches $\log 2$. The earlier symmetric test, with comparable widths much larger than $N$, had limiting constant $\log((1+\sqrt5)/2)$. The improvement in that part comes from using the actual unit coefficient both before and after an entrance, on the **same** orbit.

## 1. Support at the first unit coefficient

The assumptions imply $U<0.139b$, $\log L_r/(-\log r)>2U$ and $g_*-C>2U$. Indeed $r<\exp(-5/b)$ since $L_{\exp(-5/b)}>b(1-\exp(-5))/5>\exp(5\cdot0.68)$ and $g_*-C\le0.68b$. Use $r^{-U}<2$, giving the upper bound on $U$ and $r>2^{-1/4}$ since $U\ge4$. The first eleven terms give $L_r>4>r^{-2U}$. In particular $U+\Delta+4<b$.

We have the preliminary inequality
$$
              r^{-\Delta-2}+r^b<1+r .
$$
Multiply (1)'s second inequality by $r$, using $U\ge\Delta+3$. Thus [UnitWeights, (2)](../comparison/UnitWeights.md) holds, since $c\le C$. The common early exit supplies the other hypothesis there at every orbit. Use its Sections 1–2 to obtain the first unit coefficient $a_i\in[c_i,C]$, strict support and one stabilized record per tag. Write
$$
            m_i=a_i-c_i,\qquad v_i=C-a_i,\qquad W_i=m_i+2 .
$$
Our further arguments **do not require** (3) of UnitWeights. Instead, on orbit $i$, at any coefficient $A$, the exact record limits have Lipschitz constant at most
$$
                         r^{a_i-A}                                  \tag{2}
$$
in the weight coordinate $V_r$ of [BernoulliLines](../comparison/BernoulliLines.md).

In fact $p=\log L_r/(-\log r)$ satisfies $m_i<p\le g_i-a_i$. For every line of speed $b^l$ and coefficient $a$, $a-lp\ge a_i$. At $l<0$ use $a\ge c_i$, at zero use the definition of $a_i$ and at one use $g_i$. For $l\ge2$ use $a>b^l/2$ and $p\le0.68b$, $a_i\le\lceil b/3\rceil$. Now (4) of BernoulliLines proves (2). The support for ordinary launches at $a_i$ is still strict by the different weight of UnitWeights, Section 2.

## 2. Two estimates on the same orbit

Recall $V_r(h/b)=(1-r^h)/(1-r^b)$ for integers $0\le h\le b$. First, at $m=m_i\ge1$,
$$
                V_r((m+1)/b)+r V_r(m/b)<1                           \tag{3}
$$
since this is $r^{-m}+r^{b-m-1}<2$, which follows from (1). By (2) at $A=a_i-1$ this is exactly the needed first-cell estimate of [UnitWeights, Section 3](../comparison/UnitWeights.md), with the new constant $r$ on the second term. The strict bound allows a fixed positive additional time by continuity. Removing $T$ in space and $T+mT/b$ in time still gives $c_i$ on the delayed excess. For the rest of the interval use the same weight $y$ with $L_y y^m=1$. Indeed $m<g_i-a_i$, so $V_y$ has Lipschitz constant one at $a_i$ by the same line argument. This proves (4) of UnitWeights for delayed starts. For $m=0$ use ExactFloor.

Second, at any $m=m_i\ge0$,
$$
                V_r(W_i/b)+V_r((m+1)/b)<1                           \tag{4}
$$
since (1) gives $r^{-m-2}+r^{b-m-2}<2<1+r^{-1}$. This proves the first-cell cap in UnitWeights, Section 4 at $W_0=W_i$, by (2) at $A=a_i$. All matched translations used there preserve $\mathcal P_i$, since the removed clock prefixes are multiples of sufficiently high powers of $b$. Thus its (8) gives the following dichotomy at $a_i$ on a clock through $dQ$, $2\le d<b$, for large powers $Q=b^{h-1}$. From polynomial entry or any of the small entries there, if present,
$$
      x(dQ)\le W_i Q+O_b(h)
                       \qquad\text{or}\qquad x(dQ)\ge dQ-h^4 .      \tag{5}
$$
The low bound uses $1+L_i\le W_i$ in its notation. We need only (5) and the high alternative for successful launches. The latter again follows from strict support as in that section. No assertion about the simultaneous widths of the phase rectangles is needed.

## 3. The next block uses that same width

Use the physical blocks of [LaunchRectangles, Section 3](LaunchRectangles.md) before the terminal placement for $C$, with $P=b^h=bQ$ and coefficients $C+j$. In block $j$ use the depth coordinate $w$ at input clock $t$ and normalized phase
$$
                   2^{-t}(w-t+C+j-1)\pmod D
$$
where the inverse is on the stable residues. On each unheld portion its orbit is constant. When a hold occurs the parameter advances by one doubling, since subtracting $P$ and holding the clock are equivalent in this formula to letting the phase double once. The signed rule agrees with the same phase condition by the digit congruence. **Across a block boundary without an extra hold** the change of representative is multiplication by $2^P$ on the stable lift, preserving the orbit. Indeed the final tentative clock $P$ becomes zero in block $j-1$, the boundary depth is unchanged and $C+j-1$ becomes $C+j-2$, while $P\equiv1\bmod D$. A negative input on the last clock that already gives a small arrival can be handled directly as in WeightedBridge.

For $1\le j\le N+1$ a right entrance with pre-hold orbit $i$ now permits depth up to $W_iQ+O_b(h)$. No ordinary portion on this orbit from that range, at any entry clock, can reach $P$ by $(\Delta+j)Q+h^3$. Indeed by (2) it suffices to have
$$
                  V_r(W_i/b)+r^{-v_i-j}V_r((\Delta+j)/b)<1 .       \tag{6}
$$
To check this multiply by $(1-r^b)r^{-W_i}$. The required bound becomes
$$
         r^{b-W_i}+r^{-(W_i+v_i+j)}(1-r^{\Delta+j})<1 .
$$
Here is the cancellation:
$$
          \boxed{\quad W_i+v_i+j=C-c_i+2+j\le U .\quad}
$$
Also $W_i\le\Delta+2$ and $\Delta+j\le U$. Therefore the left side is at most $r^{b-\Delta-2}+r^{-U}-1<1$. This proves (6). A fresh reset or sign change has only polynomial size and may use the bound for **its own** orbit.

## 4. Consequence for the exceptional holds

We specify the remaining dependencies in the fixed-base reduction.

* The finite early list at $C$ of WeightedBridge, Section 2, uses only the preliminary inequality of Section 1 and $L_r r^{g_*-c}\le1$. For entries of depth at most $Q+o(P)$ in blocks one and two it also excludes early holds through $(\Delta+2)Q+h^4$ there. For the possibly larger right entrance in block two use (6) with $j=2$. If necessary the same strict mass inequality permits $h^4$ in place of $h^3$.
* In blocks $2\le j\le N+1$ retain the left allowance $(\Delta+j+2)Q$ of LaunchRectangles. From such an entrance the early hold before $Q$ uses the same pivot with coefficient $c+D-1$. After that hold (6) excludes an early second one. From a right entrance (6) applies before the first hold, including after any sign change. A hold at or after $(\Delta+j)Q+h^3$ leaves only a polynomial depth or a small arrival by the delayed linear bound at $c$ of ExactFloor and the lower coefficients in later cells. The signed comparison with no hold after $jQ$ and the last two blocks use the original common exit at $C$. In particular block one receives just the original allowances of WeightedBridge whenever block two was accepted.
* In a failing block $j=N+2,\ldots,3$ let $i$ index the orbit **after** its last hold. If that hold occurs at or after $(j+v_i)Q$, remove this prefix of time on the final nonnegative portion. Its coefficient is $a_i$, with a polynomial entry. By (5) we get either the accepted left arrival or a right arrival of depth at most $W_iQ+O_b(h)$. The latter is accepted because the next block starts with this same orbit. A later sign change has the same consequence. As in VariableHeights, the case of no hold after $jQ$ already gives the left arrival. Thus a path missing the terminal list must have
$$
                           jQ<t_*<(j+C-a_i)Q .                       \tag{7}
$$
  There can be at most one hold in each of these blocks except the initial one, by (6) after any hold. The indices in (7) therefore advance by one between consecutive failing blocks.

The rest of [VariableHeights](VariableHeights.md) uses (7) and the original left allowance. In its Section 2, (3)–(5) here give exactly the cap and launch inputs of UnitWeights. Its Section 3 uses an inner hold after clock $0.15S>(\Delta+3)S/b+n^3$ for sufficiently large inner order $n$, since $\Delta+3<U<0.139b$ and $S=b^n$. It thus still supplies the required placement. In its Sections 4–6 the gap $g_*-C>2U$ suffices for the nonnegative word index and the translations. The modified fast tests of [WiderGap, Sections 1–3](WiderGap.md) use only this separation and the bound $g_i-c\le0.68b$. In particular the final contradiction after a successful fast test uses the **left** entrance in block $j-1$, unchanged here. Consequently any failure still gives the same string of $N$ failed tests, excluded by CircularReturns. This proves the theorem. $\square$

For an example of the numerical gain take $10^6\le b\le2\cdot10^6$, $5\mid b$, and formal coefficient data $g_*-c=0.4b$, $\Delta=\lfloor0.02b\rfloor$, $N\le3\cdot21^2$. Then $r=\exp(-30/b)$ satisfies (1). Indeed $L_r\le1+b/30$, $30(g_*-C)/b\ge11.4$, $30U/b<0.64$. In the previous test with $W=\Delta+2$ the weight must be below $\exp(-26/b)$ by its first inequality. But then $r^{-(\Delta+N+1)}-r^{\Delta+2}>\exp(0.519)-\exp(-0.519)>1$. This example compares the allowed parameter sets. It does not assert that these coefficient data occur on a cycle.

The [checks](verify_orbit_width.py) verify the weight implications, the orbit update with and without a hold, and an interval of example parameters where (1) applies while the old symmetric width test does not.
