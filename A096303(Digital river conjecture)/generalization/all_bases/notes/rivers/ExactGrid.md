# Every grid output comes from an endpoint

Let $b$ be sufficiently large, $D=b-1$, and fix a nonzero stable doubling cycle $\mathcal P$ of length $\ell$ modulo $D$. Write $\sigma$ for doubling. As in [UniformGrid](UniformGrid.md) take the full-cycle coefficients $a_0,C$, $\Delta=C-a_0$, $\beta=\Xi+\Lambda$ and $K=\beta b/\log b$. In particular $K\gg b/(\log b)^3$, $\Delta=o(K)$ and $K=o(b)$. We first let the order grow at each base. All asymptotic errors in $b$ are uniform in the cycle.

Fix $0<\eta<1/4$ and $M_0>1$. Put $B=b^n$, $V=B/b$ and $s=s_b$. At coefficient $C+L$ run
$$
 \begin{gathered}
    y(0)=z,\qquad y(t+1)=y(t)+S_n(y(t))+C+L-s(t),\\
    S_n(y)=s(y\bmod B)+\lfloor y/B\rfloor,\qquad
                         U_{n,L}(z)=y(B).
 \end{gathered}                                                    \tag{1}
$$
The initial phase is $z+C+L-1\bmod D\in\mathcal P$.

**Theorem (hand argument).** For all sufficiently large bases and then all sufficiently large $n$ consider any integers
$$
            6\le m\le M_0K,\qquad \eta K\le L-m\le(1-\eta)K.
$$
In the cell $[-mV,-(m-1)V]$, for each phase separately, the entire image of (1) is obtained by using just the least and the greatest allowed input of that phase. In particular the bound for consecutive $m$ from $a$ through $c$ in [GridDescent, (4)](GridDescent.md) becomes exactly
$$
               \#\{\text{different outputs}\}\le(c-a+2)\ell .        \tag{2}
$$
The two extreme inputs in a single cell can give the same value. No order cutoff is supplied.

The main point is a uniform estimate on how many **phases** can remain in the middle of a repeated comparison. It suffices to get the exact grid description at arbitrarily large orders on each rotation orbit separately. The quantitative estimate on the outputs in [CoefficientSweep](CoefficientSweep.md) still uses its finite-order argument.

## 1. A bound for strings of consecutive intermediate states

Use $B,V$ at the order of [RepeatedCells](RepeatedCells.md) for now and put $W=V/b$. On one minimal rotation orbit $\mathcal P_r$ take
$$
   \eta K\le j\le(1-\eta)K,\qquad G_j(z)=U_{n,j}(z)-B,\qquad
          I=(\eta K V/4,M K V)
$$
with $M$ as in that note. A new iteration starts the clock at zero, keeps $j$ and takes no hold. The phase $z+C+j-1$ advances by $\sigma^B$ at each iteration, since $y-t+C+j-1$ doubles at each step. At sufficiently large orders this is a cycle of length $u=|\mathcal P_r|$. Recall that $u<b/2$ by [HalfCell, Section 1](HalfCell.md). Clock shifts by $V$ or $W$ also preserve this orbit.

Let $S_{n,j}(r)$ be the set of initial phases admitting
$$
                         z,\ G_j(z),\ G_j^2(z)\in I .
$$
With upper mean in the order at fixed base we claim
$$
        \boxed{\quad
          \limsup_{T\to\infty}\frac1T
               \sum_{n\le T}\max_j\frac{|S_{n,j}(r)|}{u}=o_b(1).
                      \quad}                                      \tag{3}
$$
The maximum is taken **inside** the mean. In particular, fix $0<\delta<1$. Outside a set of orders of upper density $o_b(1)$, simultaneously at every such $j$, no string of $\lceil\delta u\rceil+2$ consecutive states stays in $I$. Otherwise the first $\lceil\delta u\rceil$ phases are all different and belong to $S_{n,j}(r)$. By the two invariant ends of RepeatedCells, Sections 1–2, every allowed input then reaches the lower or upper interval of size $O_b(n)$ about $0$ or $B$ in at most $\lceil\delta u\rceil+5$ iterations. The exceptional orders here may depend on the orbit.

## 2. The middle state determines a short interval of cut indices

Write $w=G_j(z)$ in such a triple. Put $c=c_r$ for the first exact unit coefficient on $\mathcal P_r$, $v=C-c$, $q=j+1+v$, $k=\min(2,v)$. By RepeatedCells, (6), with the extension to every cycle in UniformGrid, Section 1, the first hit of $B$ in each of the two comparisons occurs at a clock strictly between
$$
                             (q-k)V\quad\text{and}\quad qV .        \tag{4}
$$
In particular $v>0$ and both positions stay positive until the hit. The added one in $q$ comes from removing $B$ in space while advancing the clock.

Use (4) for the comparison **starting at $w$**. With $\Phi$ of [UniformHarmonic](../comparison/UniformHarmonic.md),
$$
                  \frac{w}{KV}=\Phi^{-1}(j/K)-j/K+o_b(1).          \tag{5}
$$
Indeed the normalized hitting time is $j/K+o_b(1)$, bounded away from both zero and one. The normalized input parameter $(\Delta+j+w/V)/K$ is bounded. The lower time inequality excludes every subsequential limit at most one. Thus the passage law on the strictly decreasing part gives (5), uniformly including the knots. Here and below these estimates apply for all sufficiently large orders at the fixed base.

We apply the two alternatives of [PeriodBound, Sections 1–2](PeriodBound.md) to the **preceding** comparison, from $z$ to $w$. We give the changes in the clock and coefficient. Take the internal allowance $J=\lfloor b\bar\omega/100\rfloor$ and chain length $\lfloor J/20\rfloor$ of UniformGrid, Section 1. Thus $J\asymp b\beta$, $K=o(J)$. Put $T_0=(q-2)V$.

* If the first hit is at or after $(q-1)V$, or it is earlier with $y((q-1)V)-B\le JW$, use the final nonnegative portion of $y-B$ from that cut onwards. This portion has entry at most $JW$, coefficient $c+1$ after removing $(q-1)V$ in time, and horizon $dV$ with $d=b-q+1$. Its end is $w$. Fresh entries of size $O_b(n)$ fit the allowance. No previous attainment of $dV$ in these coordinates is possible, since the reverse bound prevents a subsequent loss of a fixed fraction of $B$ at this base.
* Otherwise $k=2$ and the hit is strictly between $T_0$ and $T_0+3W$. Indeed a hit at or after the latter clock allows removal of $T_0+3W$ in time on the last nonnegative portion through $(q-1)V$. The coefficient is $C+j+1-(q-2)-3=c-1$. The small bound $(2+3\Delta)W+O_b(n)$ of [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md), or the subcritical bound, contradicts the strict excess over $JW$. On the preceding part after $T_0$ up to the hit the coefficient is $c+1$. The gain in at most $3W$ clocks is at most $(3+o_b(1))V$ by [TightSpeed, (1)](../comparison/TightSpeed.md), with subdivision depth two. Hence $B-4V\le y(T_0)<B$. The full period $[T_0-V,T_0]$ before the hit has coefficient $c+2$ after removing its clock prefix. This is [FastPulse](FastPulse.md) with $M=4$ on the **same** orbit $r$.

For the first alternative take the first low cut $a$ from cut three onwards, in units of $V$ on the shifted clock. Use high records at $c+1$ with threshold $JW$. We have
$$
                   w/V-2-3\Delta-o_n(1)\le a\le w/V+2+o_n(1).       \tag{6}
$$
Here are the details of the charge. Projection from the third cut is valid with this entry and threshold by UniformGrid, Section 1, and [LinearClasses](LinearClasses.md). A low cut exists since $w=o_b(B)$ and $d=b-o(b)$. The preceding high cut when $a>3$ gives height at least $(a-2)V$ up to $o_n(V)$ loss by the reverse estimate. The right inequality also holds at $a=3$ since $w/V\gg_\eta K$. There are consequently at least three cells left. Subtract $aV$ in time and $(a-1)V$ in space on the last nonnegative portion above this pivot, if the endpoint is above it. The coefficient is $c$ and the entry at most $JW$. Its continuing alternative would give $w=(d-1)V+O_b(n)$, impossible. The small alternative gives the left inequality, as in [DenseTables, (4)](DenseTables.md). An endpoint below the pivot already satisfies it.

In particular $a\gg_\eta K$. The preceding high record has no high successor and terminates a chain of length $\gg_\eta K$. The first-layer loss $Z_{1,n-1}(r)$ of UniformGrid counts at least a constant times $K$ for each such terminating component, since $K=o(J)$. Each component has one final record and therefore one final phase. This applies to the **union** over the horizons and $j$.

## 3. Counting phases

At a fixed $j$, (5)–(6) confine $a$ to an interval containing at most $\epsilon_b K$ integers, where $\epsilon_b\to0$ can be chosen independently of $j$ and the orbit. This uses $\Delta=o(K)$ and absorbs all integer rounding. For each final record and $a$ the initial phase is determined. Indeed the phase at the high cut is the initial phase advanced by
$$
                            (q-1+a-1)V
$$
doublings, without an extra step. A record taken slightly before its cut is tagged at the cut as in LinearClasses. Consequently the first alternative contributes at most $O_\eta(\epsilon_b Z_{1,n-1}(r))$ phases to the maximum in (3). Its upper mean is $o_b(u)$ by the first-layer mean bound $\langle Z_1\rangle\le u$.

For the second alternative, if $\ell\ge b^{3/4}$ then $\beta$ is bounded below by [GroupSpeed](../comparison/GroupSpeed.md) and HalfCell. The union of the possible integers $y(T_0)$ has upper mean $O(u/b)$ by FastPulse, (3), since the coefficient $c+2$ is fixed over all $j$. At a fixed $j$ each such position specifies the initial phase by inverting $\sigma^{T_0}$. If $\ell<b^{3/4}$ use FastPulse, (2), which requires a loss $\gg b$ of upper mean at most $4u$. The set of orders with even one such position has upper density $O(u/b)=o_b(1)$, and we bound the phase fraction by one on that set. This proves (3).

## 4. Recovering every grid output

Return to (1) and a single cell $m$. At the cut $V$ in [GridDescent, (8)–(9)](GridDescent.md) the translated input at the next order is
$$
                         -mW+w_{b-m},\qquad
         w_{i+1}=G_{L-m}(w_i),\quad 1\le i<b-m ,
$$
where the repeated computation now has order $n-2$. Its initial phase is on the same minimal orbit. Since $m=O(K)=o(b)$ and $u<b/2$, the number $b-m-1$ of steps exceeds $\lceil u/2\rceil+5$. By (3) there are arbitrarily large $n$ at which all inputs on this orbit give $w_{b-m}=O_b(n)$ or $W+O_b(n)$. UniformGrid, Section 2, gives agreement with an extreme allowed input at the smaller order of the appropriate phase. Each such smaller endpoint output is supplied by the corresponding endpoint at the larger order by GridDescent, Section 3. The endpoint phases rotate by $\sigma^V$, a permutation of the orbit.

At these orders there is therefore no output on this orbit missing from the image of the two endpoints per phase. The number missing is nonincreasing in $n$ by GridDescent, (10), on the individual orbit as well. It stays zero. Different initial phases cannot give the same output by the phase identity in (1). This gives the per-phase assertion for all sufficiently large orders, taking common cutoffs over the finitely many orbits and integer parameters at the fixed base. Neighboring cells share an endpoint output in each phase by near-endpoint agreement. Summation proves (2). $\square$

**Two-sided paths.** In [CenteredDigits, Section 4](../comparison/CenteredDigits.md), all the $R_L$ selected tails now have the two-sided representatives (6) there. The proof of [PowerCopies, Section 4](../comparison/PowerCopies.md) gives its interval (4) at **arbitrary** period for every fixed $0<\epsilon<1$, for sufficiently large bases in terms of $\epsilon$. Indeed use (3) with $\delta=1/2$ on the orbit of the copy. At all sufficiently large $n$ some $j$ in $((1-\epsilon/2)n,n]$ is good at order $j-2$. The descent stays on this orbit. At the next grid point the allowed perturbation is $O_b(j)$, so agreement holds before clock $-a_{j-2}$ there. All cutoffs can be taken over the finitely many orbits. These conclusions concern the unheld comparison. In a physical list the coefficient changes at each block and a hold changes the orbit.

The [integer checks](verify_exact_grid.py) test the two coefficient translations, phase recovery, the count on terminating components and descent of the endpoint image.
