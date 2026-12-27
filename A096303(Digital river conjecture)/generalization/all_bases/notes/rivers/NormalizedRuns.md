# A common coordinate across a run of exceptional blocks

Take a sufficiently large $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and a nonzero doubling label of period $\ell$. Use [RecordRuns](RecordRuns.md) with the simultaneous allowance of [ExponentialGrid](ExponentialGrid.md). Write $C$ for the raised coefficient, $a_0$ for the ordered upper threshold on the full negative stable cycle, $\Delta=C-a_0$, $U$ for the maximal translated mean fractional part on this cycle, and
$$
 L=\log b,\qquad \omega=1-U-a_0/b,\qquad
   J_*=\left\lfloor\frac{b\omega}{4000L}\right\rfloor,\qquad
                       P=b^h,\qquad Q=P/b.
$$
Thus $\omega\gg L^{-2}$, $\Delta=o(J_*)$ and $J_*=o(b)$. First fix the base and then take $h$ sufficiently large. We count all first offsets, even when some merge later.

Process blocks of width $P^2$ with local drift $P-Dh-C-j$, in decreasing order of $j$ from $j_*=J_*-\Delta-1$ through zero. Allow every stable entrance on this label into the first block with offset in $[0,P+Dh+O_b(1)]$, with any fixed constant in the last term. At each exit use the first offset at the next block. Let $\mathcal S_h$ be the set of resulting first offsets after block zero.

**Theorem.** With an absolute implied constant,
$$
         \boxed{\quad
         \limsup_{H\to\infty}\frac1H\sum_{h\le H}|\mathcal S_h|
                          \ll\ell/\omega^3 .\quad}                  \tag{1}
$$
One may omit the finitely many heights below any of the required cutoffs. The main device is to add $jQ$ to the depth after block $j$. A fixed value of this sum can occur at **at most three block indices**, including comparisons between different paths. The number of sums is controlled by the **union** of the relative deficits over many horizons.

## 1. The common coordinate

By the entrance reduction in RecordRuns and the early table of [RankIntervals](RankIntervals.md), paths reaching a listed point in block zero give at most $\ell$ first offsets. All others are exceptional in at least the blocks $j_*,\dots,3$, with unaccepted entrances down to block two. Here the reduction uses only the simultaneous upper exclusion of ExponentialGrid in place of the previous one. An accepted entrance down to block three gives an accepted entrance in the next block by RecordRuns, Section 2. From an accepted entrance at two, [RaisedCoefficient, Section 3](RaisedCoefficient.md) applies. Its upper exclusion from $J_*Q+o(P)$ through clock $(\Delta+5)Q$ is available by ExponentialGrid. The lower and delayed comparisons and the final small-input table are unchanged.

Write $w_j$ for the terminal depth in block $j$, so the first offset at the next block is $P-1-w_j$. Denote the minimal rotation orbit after the single repetition of block $j$ by $r_j$, and write $v_r=C-c_r$, $k_r=\min(2,v_r)$, using the first exact unit-speed coefficient $c_r$ of orbit $r$. The orbits in use are active and $v_r>0$. For $4\le j\le j_*$ we have
$$
       J_*Q\le w_j<0.8P,\qquad
       (j+v_{r_j}-k_{r_j})Q<t_j<(j+v_{r_j})Q ,                    \tag{2}
$$
where $t_j$ is the held input clock. The bounds on $w_j$ follow from the failed entrance in block $j-1$. The clock bound holds also at $j=3$ by [LowerTerminal, (5)](../comparison/LowerTerminal.md) with reference $C$. The depth remains nonnegative before the repetition, since after a fresh entry a nonnegative portion from $O_b(h)$ could not reach $P$ by clock $J_*Q$ at coefficient $C+j$ by ExponentialGrid.

**Claim.** Among all occurrences of a fixed value
$$
                              Z=w_j+jQ                              \tag{3}
$$
the indices $j$ have diameter at most two.

Take two occurrences at $j$ and $j+l$ with $l\ge3$. In the **following** blocks the initial depths are $w_j$ and $w_j-lQ$, and their coefficients are $a=C+j-1$ and $a+l$. Their normalized comparison phases agree since $Q\equiv1\bmod D$. Both undergo one repetition, so their normalized phases after the repetitions also agree. Indeed a held clock advances the normalized phase by one doubling regardless of its location. Denote the common new orbit by $r$ and put $q=j-1+v_r$.

By (2) the first path has attained $P$ tentatively by clock $qQ$, and the second cannot hit through clock $(q+1)Q$ because $k_r\le2$. Up to the tentative hit on the first path, the second depth is exactly $lQ$ lower. For inputs in $[0,P)$ at that distance, their digit sums differ by $l$, cancelling the coefficient change in the rules $F(y)+a-s(i)$ and $F(y)+a+l-s(i)$. At the first path's hit the second has therefore attained $P-lQ$. At clock $qQ$ the second depth is still above $(b-l-1)Q+2b$. Indeed any decrease on this part is $o_h(P)$ by [AnyStride, (2)](../comparison/AnyStride.md) on the complement below $P$ with decreasing clock $P-1-i$. This is less than $Q/2$ at the fixed base.

Now subtract $(b-l-1)Q$ from position and $qQ$ from time on the second path. Until the hit or the end of this clock cell the new coefficient is exactly
$$
                       a+l+b-l-1-q=c_r+D .
$$
The excess starts nonnegative. By [SpeedB, part 1](../comparison/SpeedB.md) it attains $(l+1)Q$ by local clock $(l+1)Q/b+1<Q$, with no prior negative excess. Indeed $c_r+D\ge\lceil b/2\rceil+8$ and $l\le J_*=o(b)$. This contradicts the clock bound, proving the claim.

## 2. The union of relative deficits

Fix $n=h-1$ and $r=r_j$. Use mesh $Q=b^n$, internal allowance $J=\lfloor b\omega/100\rfloor$, and $K=\lfloor J/20\rfloor$ in [LinearClasses](LinearClasses.md). Then $J_*=o(K)$. Write $Z_{1,n}(r),Z_{2,n}(r)$ for the losses of [LogarithmicCount, (3)](LogarithmicCount.md), assigning zero to unavailable layers. The letter $Z$ without subscripts denotes (3).

As in [AllRadixCount, Section 2](AllRadixCount.md), on the last nonnegative portion after the repetition remove $(j+v_r-k_r)Q$ from the clock. The portion starts at $O_b(h)$, has coefficient $c_r+k_r$ and ends with depth $w_j$ at clock $dQ$, where
$$
                           d=b-j-v_r+k_r .
$$
Here $b-J_*\le d\le b$ and (2) excludes any previous hit of $dQ$ by the same complementary reverse bound. The relative deficit $D'=dQ-1-w_j$ determines (3) at fixed $r$ by
$$
                         Z=(b-v_r+k_r)Q-1-D'.                       \tag{4}
$$
We claim that over all the indicated $d$,
$$
          \#\{D'\}\ll (b/K) Z_{2,n}(r)+(b/J_*)Z_{1,n}(r).            \tag{5}
$$

Recall the chain rule of [QuantitativeImages, Section 2](../comparison/QuantitativeImages.md). A high cut at $iQ$ means a hit of $iQ$ by its clock or height at least $(i-1)Q+JQ/b$ there. A high record immediately before a low cut has no high successor. Each terminating component of the regular transfer has a unique final record. If the longest chain in this component has $l$ vertices, its loss is at least $\min(l,K)$ on layer one and $\min(l-1,K)$ on layer two. The latter count omits the first vertex of a longest chain.

For a fixed last high record the remaining number of cells determines the relative deficit. In fact moving between any two realizations translates both position and clock by the same multiple of $Q$. The prefix changes cancel on the inputs. From the last high record all positions stay above the preceding pivot by the fixed-base reverse bound, since the starting margin $JQ/b$ is a positive fraction of $Q$. The prefixes are single digits and the upper target is not hit. This includes the bounded part of an early record before its own deadline. Hence the deterministic equations in the translated coordinates agree. See also QuantitativeImages, Section 3. This rule is used at each coefficient separately.

**One extra unit.** For $k_r=1$ test for the first low cut from index two. It exists by the final bound (2). It cannot occur by $J_*/2$. At such a low index $a$, removing $aQ$ from the clock and $(a-1)Q$ from position gives coefficient $c_r$ with entry at most $JQ/b$ on the last nonnegative portion. The dichotomy of LinearClasses, Section 1, gives an original endpoint at most $(a+2+3\Delta)Q+O_b(h)$ or at $(d-1)Q+O_b(h)$. Both contradict (2). The component thus costs $\gg J_*$ in $Z_{1,n}(r)$ and there are at most $b$ remaining lengths per component.

**Two extra units, first low cut late.** For $k_r=2$ again test from index two, and suppose the first low cut $a$ is at least $J_*/2$. The preceding chain belongs to a component with longest length $l\ge a-2\gg J_*$. For this component we have $2\le a\le l+2$ and $b-J_*\le d\le b$. Thus $d-a+1$ takes at most $\min(b,J_*+l+3)$ possible values, at most
$$
                          O\big((b/K)\min(l-1,K)\big).
$$
This proves the first contribution in (5) by summing over components. Counting $b$ choices for every component would lose a logarithm at short lengths.

**Two extra units, first low cut early.** For $a<J_*/2$ translate at that cut to $c_r+1$ as in the first case. The horizon is now $(d-a)Q$, the initial allowance $JQ/b$, the endpoint at least $J_*Q/2$ and the deficit at least $P/10$. Apply the one-unit argument from cut three as required by the larger initial allowance, with $J_*/2$ for the endpoint bound. The translated low cut cannot occur by $J_*/4$ since $\Delta=o(J_*)$. Each contributing component now costs $\gg J_*$ in $Z_{1,n}(r)$. At most $b$ remaining lengths suffice over all $d,a$ since the original deficit is always the translated deficit plus $Q$. This completes (5).

## 3. The whole run

Choose one path per distinct terminal first offset outside the ordinary table. At a fixed $j$ their $w_j$ must be pairwise distinct by determinism of the subsequent blocks. Each such path therefore contributes $j_*-3$ occurrences to (3), with multiplicity at most three in the resulting list of **all paths together** by Section 1. If $M_h$ counts these additional offsets, (4)–(5) imply
$$
          (j_*-3)M_h\ll
              \sum_r\left((b/K)Z_{2,n}(r)+(b/J_*)Z_{1,n}(r)\right).
$$
For an orbit of size $u$ these two losses have upper means $O(bu/(L\omega))$ and at most $u$, respectively, by LogarithmicCount. Since $j_*-3\asymp J_*\asymp b\omega/L$, $K\asymp b\omega$ and $\sum_r u=\ell$, we obtain
$$
             \langle M\rangle\ll \frac{\ell}{\omega^3}
                                +\frac{\ell L^2}{b\omega^2}
                                \ll \frac{\ell}{\omega^3}.
$$
Adding the at most $\ell$ ordinary offsets proves (1). $\square$

The [arithmetic checks](verify_normalized_runs.py) test the coordinate identity, recovery at the earlier clock and counts over changing horizons. The [resulting absolute bound](ConstantExcess.md) uses a further choice of length after this list has been formed.
