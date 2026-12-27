# Counting separating states by four earlier visits

Use the hypotheses of [HarmonicSteps](HarmonicSteps.md). Write $D=b-1$, $s=s_b$, $B=b^n$, $V=B/b$, $W=V/b$, $K=(\Xi+\Lambda)b/\log b$. All paths use the full prescribed negative stable cycle of period $\ell$. We take the upper limit in $n$ at the given base before letting $b$ tend to infinity. In particular a bound $o(K\ell)$ below is on the size itself at **all** sufficiently large orders, with the normalized error tending to zero with $b$.

Write $G_B$ for the comparison of HarmonicSteps in which every step advances time,
$$
       Y(0)=Z,\quad Y'=Y+S_n(Y)+C-s(t),\qquad G_B(Z)=Y(B)-B ,
$$
where $S_n(y)=s(y\bmod B)+\lfloor y/B\rfloor$. Take $\lfloor Z/B\rfloor=J$. Define
$$
             u_*(X)=\Phi^{-1}(X-1)-X\qquad(1<X<3/2),
$$
with the inverse on $[1,\infty)$. This is positive, continuous and strictly decreasing on that interval.

**Theorem.** Fix any compact subinterval of $(1,3/2)$ for $J/K$, and any constants $0<\epsilon<M$. For each such $J$, the number of different outputs
$$
            G_B(Z)=(J+1)B+w,\qquad \epsilon KV\le w\le MKV          \tag{1}
$$
is $o(K\ell)$ uniformly in $J$. There is no restriction on the input remainder other than the phase condition. This includes the case when both input and output are in their separating ranges.

We will also use a statement about the passage before a single reset. Suppose a path visits a cut $uV$ with depth $y(uV)$ and coefficient $C+L$, and later has to reach $B$ in a short clock window depending on $L$. We count intermediate terminal depths **after** that reset. Section 5 gives the precise application to physical blocks.

## 1. The last reset and the preceding visits

Consider (1). HarmonicSteps gives exactly two removals of $B$, since one removal would leave the index at $J$. Away from the separating depth it gives a final remainder above $B/2$, inconsistent with (1). Put $L=J+1$. If $t_1$ is the first removal time, then
$$
                    \frac{L-t_1/V}{K}=1+o(1)
$$
by Section 2 of HarmonicSteps. From this reset up to the next one our depth $y$ is $Y-LB$ and the coefficient is $C+L$. Let $T$ be the clock of the second removal. The new depth $Y-(L+1)B$ has coefficient $C+L+1$ and ends at $w$.

Let $\mathcal P_r$ be the minimal rotation orbit of the normalized phase parameter, as in [RepeatedCells](RepeatedCells.md). Time translations by multiples of $V$ preserve it for all sufficiently large $n$. Use
$$
    c=c_r,\qquad v_r=C-c,\qquad k_r=\min(2,v_r),\qquad q=L+1+v_r .
$$
Then
$$
                       (q-k_r)V<T<qV .                             \tag{2}
$$
Indeed if $T\le(q-k_r)V$ we can restart the signed comparison there with coefficient $c+k_r$, at deficit at most $Dn+o_n(n)$ if the depth has fallen below zero. For $v_r\le2$ this is $C$, and otherwise use $c+2$ with [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) and [FiniteTracking](../comparison/FiniteTracking.md). The target $(b-q+k_r)V$ is reached by its clock or missed by a bounded amount. A fall after a hit costs only $O_b(n)$ at that clock by complementation. This contradicts (1). If $T\ge qV$, the last nonnegative portion after the reset has coefficient $c$ after removing $qV$ in time. Its entry is $O_b(n)$ and [FirstUnitCoefficient, (2)](../comparison/FirstUnitCoefficient.md) gives $w\le(1+3\Delta)V+O_b(n)$ or $w=(b-q)V+O_b(n)$, again impossible since $\Delta=C-a_0=o(K)$. This is exactly the clock argument in RepeatedCells, Section 3. It uses only the **last** crossing, regardless of the number of earlier ones.

For integer $u$ with $z=(L-u)/K\in[0.52,0.96]$ put
$$
                         Z_u=y(uV)+(L-u)V .
$$
All these clocks are strictly between the two removals. As in [HarmonicRuns, (2)](HarmonicRuns.md),
$$
           y(uV)/(KV)=2(1-z)+o(1),\qquad
              \lfloor Z_u/V\rfloor/K=2-z+o(1).                     \tag{3}
$$
For clarity the clock after subtracting $uV$ has coefficient $C+L-u$ on the remaining portion to $T$. The time available is $(z+o(1))KV$ by (2). A fresh entry after this cut could not reach $B$ by that clock because $z\le0.96$. Thus the depth is positive up to that hit. An unbounded initial ratio $y(uV)/(KV)$ would give an earlier hit by the large-entry estimate of HarmonicHolds. For a bounded ratio the lower time bound excludes a parameter tending to one or below. Inverting [HarmonicPassage](../comparison/HarmonicPassage.md) yields (3). This verifies the use of HarmonicRuns with a preceding reset and a clock that always advances.

In this part $Z_{u+1}=G_V(Z_u)$ by the exact translation in HarmonicSteps, Section 4. In particular every integer index between $1.06K$ and $1.46K$ is visited, for large bases and orders. The index increments are one with at most one zero. After a visit with remainder at least $V/2$, that inequality persists and all increments are one. For the application use a slightly larger closed interval inside $(1,3/2)$ containing the range in (3).

## 2. What can share one visit?

We compare visits with the **same integer value** $Z_u$ in (3), allowing the parent $J$ and cut $u$ to vary. Their indices
$$
                                  p=L-u
$$
have diameter at most two. In fact the normalized phase at this cut is $Z_u+C-1\bmod D$. All compared paths have the same rotation orbit in (2) since no clock is held. Suppose two indices are $p,p+l$ with $l\ge3$. The second initial depth is $lV$ less, and the larger coefficient cancels this difference in the digit sums while both inputs are in $[0,B)$. Both remain positive up to their respective hits by Section 1. The clock window (2) in these coordinates has upper endpoints $q'V,(q'+l)V$ for $q'=p+1+v_r$.

Thus when the first hits $B$ the second has reached $B-lV$. It retains at least $(b-l-1)V+2b$ by clock $q'V$ by the reverse estimate of [AnyStride](../comparison/AnyStride.md) on the complement. After removing this spatial pivot and the clock prefix $q'V$, the coefficient is
$$
                     C+p+l+b-l-1-q'=c+D-1 .
$$
[SpeedB, part 1](../comparison/SpeedB.md) forces the remaining $(l+1)V$ in less than $V$ clocks, contrary to the lower endpoint of (2). This proves the diameter bound, as in [NormalizedRuns](NormalizedRuns.md), now for a cut inside the last passage.

For a fixed $p$ and fixed $Z_u$ the whole trajectory after translation by $uV$ is determined, with the same second removal and the same equation on both sides of it. Different $L$ can still give different terminal times $(b-u)V$. We need the following simple observation:
$$
              |w-w'|\le V+o_n(V)                                   \tag{4}
$$
for any two such endpoints in (1), at fixed $b$. Indeed the two times are in the last $O(K)$ cells of the translated clock. Between them the depth cannot drop by a fixed fraction of $V$ by the reverse bound on its complement below $B$ with coefficient $-C-p-1$. For the other direction take the least multiple of $V$ above or equal to the earlier endpoint. Its leading digit is $O(K)$. On positive excesses over that pivot remove the earlier time prefix of weight $b-O(K)$. The coefficient is then at most $C+O(K)-b\le-\lceil D/2\rceil-3$, so the invariant ceiling of SpeedB bounds the excess by $O_b(n)$ from crossings, including an initial zero. The phase is unnecessary for this ceiling. This proves (4). In particular for fixed $J$ one visit determines at most three outputs, and this remains true over several $J$ if their required intervals for $w$ are separated by $2V$ or more.

## 3. Visits with a large remainder

Call a passage in Section 1 regular here if some $Z_u$ in the indicated range, at index at most $J_*=\lfloor1.43K\rfloor$, has remainder at least $V/2$. It then has such a visit at $J_*$ and the next index is $J_*+1$. Put $X_*=J_*/K$, $\lambda_*=2(X_*-1)$. At that next index write
$$
              Z_{u+1}=(J_*+2)V+z',\qquad
                    -z'/W=(X_*-\lambda_*+o(1))K .                  \tag{5}
$$
Indeed the first input remainder is at least $V/2$, so its normalized size tends to infinity. Now use (4) of HarmonicSteps and the final residual $\lambda_*+o(1)$ there. Equivalently the right side of (5) is $(2-X_*+o(1))K$.

Apply [GridDescent, (4)](GridDescent.md) at scale $V$, with index $J_*+2$ in place of its $L$. For every sufficiently small fixed $\delta>0$, the intervals of its grid needed for $z'$ have at most $2\delta K+3$ consecutive indices $m$ centered at $(2-X_*)K$. The residual $(J_*+2-m)/K$ is near $\lambda_*$, separated from zero and one. The next value $Z_{u+2}$ therefore has at most
$$
                   (2\delta K+4)\ell+O(\ell/\log b)
$$
possibilities. The constants here can use fixed margins independent of $\delta$. The cuts through $u+2$ lie in (3) since $1.43$ is strictly inside its index range. Letting $\delta$ decrease shows that the number of possible such values is $o(K\ell)$. Section 2 counts the resulting endpoints by at most three per value, for a fixed $J$ or for separated ranges as in (4).

## 4. Four visits in the separating range

Choose four indices $A_i=\lfloor(1+i/12)K\rfloor$ for $1\le i\le4$. Choose a fixed $\delta_0>0$ so small that the intervals
$$
                I_i=[u_*(1+i/12)-\delta_0,u_*(1+i/12)+\delta_0]
$$
are pairwise disjoint with positive gaps and have positive left endpoints. Let $E_n$ count **all distinct pairs** $(i,w)$ with
$$
          G_B(Z)=A_i B+w,\quad
          \lfloor Z/B\rfloor=A_i-1,\quad w/(KV)\in I_i .           \tag{6}
$$
These are four families of (1) in fixed positive ranges. In particular (4) gives the threefold bound for their union. We claim
$$
                     4E_n\le 3E_{n-1}+o(K\ell).                    \tag{7}
$$

Choose one realizing path for every pair. All regular paths together contribute $o(K\ell)$ by Section 3. For each remaining path take the first visit in (3) to each $A_i$. Its predecessor has index $A_i-1$. Its remainder $x$ must satisfy $x/(KW)\in I_i$. Otherwise, along a violating subsequence, the input to the **following** step $G_V$ is separated from the separating depth at $A_i/K$, since $A_i/K\to1+i/12$. By HarmonicSteps, Sections 1–2, the following remainder is above $V/2$. This would give regularity before $J_*$. Thus the four visits are four different members of (6) at order $n-1$.

A single such pair at order $n-1$ specifies $Z_u$ exactly. By Section 2 it can occur for at most three of the chosen parents in (6), including those with different indices $i$. Here the disjoint intervals matter. At fixed $p$ the terminal times may differ, but (4) excludes two of the four different specified ranges. For the same $i$ the horizon is fixed by $p$. This proves (7).

The error in (7) is bounded for all sufficiently large $n$ at each base by $\varepsilon_b K\ell$ with $\varepsilon_b\to0$. Iteration at fixed $b$ eliminates any finite initial value, giving $\limsup_n E_n\le\varepsilon_b K\ell$. This is where the strict inequality $3<4$ is used. Finally, for any **one** $J$ in the theorem we can use the same four visits for each nonregular path, now counting the parents at that fixed $J$. The same threefold bound gives at most $3E_{n-1}/4$ nonregular outputs. Together with Section 3 this proves the theorem. The proof applies on one minimal rotation orbit with its size in place of $\ell$.

## 5. A uniform bound in an exceptional physical run

Take $P=b^h$, $Q=P/b$ and the blocks of [HarmonicRuns](HarmonicRuns.md) from $j_0=\lfloor0.93K\rfloor$ down to zero. Use any stable entrance on the label with first offset at most $P+Dh+O_b(1)$, and let $\mathcal S_h$ be the set of first offsets after block zero. Then
$$
                \boxed{\qquad \limsup_{h\to\infty}|\mathcal S_h|
                                      =o(K\ell)\quad(b\to\infty).\qquad} \tag{8}
$$
This bound holds for the entire list without averaging in $h$. Compare the smaller [mean bound](NormalizedRuns.md), which averages over the heights and starts the run at a different index.

To see this, paths reaching the early table in block zero give at most $\ell$ exits. On each remaining path take $j=\lfloor0.90K\rfloor$. Write $w$ for the terminal depth of that block, also the entrance depth in block $j-1$. By (2) of HarmonicRuns,
$$
                          w/(KQ)=0.20+o(1).
$$
The block has exactly one hold. Its held input clock lies in
$$
 (j+v_r-k_r)Q<t<(j+v_r)Q,
$$
where $r$ is the orbit **after** the hold. For the lower endpoint through $jQ$ use the origin shift at coefficient $C$ in HarmonicRuns. For the rest, the proof of (2) above works with the physical signed rule and post-hold coefficient $C+j$, as in [LowerTerminal, (5)](../comparison/LowerTerminal.md). In particular the lower input at $c_r+2$ also allows the physical boost. Equivalently one can use the time restriction of NormalizedRuns, Section 1, whose proof at this index needs the above bounds on $w$, the single hold and the preceding positive portion.

Use (3) for the physical depth before the hold with $V=Q$, $L=j$ and $0.52\le z\le0.89$. This follows directly from HarmonicRuns. To fit this shorter range take the single index $\lfloor1.18K\rfloor$, still strictly below $J_*$. It is covered by the theorem already proved for (1) at order $h-1$. The pre-hold normalized map is exactly $G_Q$ and Section 3 bounds the regular possibilities by $o(K\ell)$. Any nonregular path gives a separating visit at this index by Section 4, with its predecessor at the preceding index. The number of such visits is $o(K\ell)$ by (1), using any fixed compact positive interval around the separating depth.

For a fixed such visit, or a fixed value at $J_*+2$ in the regular case, the same argument as in Section 2 gives at most three possible $p=j-u$. The new phase orbit is common because each of the paths has exactly one hold. The upper endpoint in the translated clock is now $(p+v_r)Q$. The coefficient at the high pivot in the diameter argument is $c_r+D$ instead of $c_r+D-1$, so the same strict time contradiction applies. At fixed $j,p$ the cut is fixed, hence so is the terminal depth. All remaining blocks are deterministic. This proves (8).

The [integer tests](verify_grid_descent.py) include the time windows, the common-coordinate identity, and the counting inequality under separated output requirements. They do not numerically test the large-height cutoff.
