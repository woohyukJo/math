# Descending through an undetermined coefficient by counting small deficits

Let $b$ be sufficiently large, $D=b-1$, $m$ its odd part, and $T_e(x)=x+s_b(x)+e$ at fixed $e\ge0$ on the nonnegative integers with $x+e>0$. Fix one nonzero doubling label of $x+e\bmod m$ with period $\ell$. Use the negative stable lift and the cyclically ordered rotation orbits of [RecordRuns](RecordRuns.md). Write
$$
      c_-=\min_i c_i,\qquad c_+=\max_i c_i
$$
for the extremes of their first exact unit-speed coefficients. Let $d_i\le c_i\le d_i+2$ be the finite bounds of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md). Call an orbit active when its table at $c_i$ contains at least one early hit.

Assume all orbits active and the regularity condition of [PhaseRouteCuts](PhaseRouteCuts.md) on a set of heights of positive lower density. Write $r_*$ for the integer in [TileRanks](TileRanks.md), so $r_*\mid\ell$ and $r_*$ bounds the number of permanent classes at every drift.

**Theorem.** If $r_*=\ell$, the first coefficients must have one of the two forms
$$
 \boxed{\qquad
       \{c_i\}=\{c_-\}\qquad\text{or}\qquad
       \{c_i\}=\{c_-,c_-+2\}. \qquad}                                \tag{1}
$$
In the second case every minimum orbit has $d_i=c_i$ and every tag on every maximum orbit is an early hit at its first coefficient.

Consequently any of the following gives $r_*<\ell$.

* The first coefficients have spread one, or take at least three different values.
* They have spread at least three.
* They have spread two, and some minimum has $d_i<c_i$ or some maximum has a miss.

In each case the count of permanent classes is at most the largest proper divisor of $\ell$. In particular **for prime period this proves coalescence on the label at all drifts under the stated conditions**. For bounded periods at sufficiently large bases regularity is supplied by [SimultaneousCoverage](SimultaneousCoverage.md), and an inactive orbit already yields coalescence by RecordRuns. The theorem gives no assertion that the first coefficients of a given family differ.

The step that allows a descent of one further unit is an exclusion of a moving band of deficits. It does not require a signed lower bound at every $c_i+1$.

## 1. The small deficits form a common list

Fix one rotation orbit with first coefficient $c$ and $c+1\le C$. Put $P=b^h$, $H=Dh$. At coefficient $c+1$ consider all exact nonnegative portions from height at most $h^{12}$ at any clock, remaining below $P$ through clock $P$. A deficit is $P-1-x(P)$.

For every fixed $B>0$ the number of heights $N\le h\le2N$ at which **any** such portion has deficit within $B\log(2+h)$ of $H$ is
$$
                              O_{b,B}((\log N)^2).                   \tag{2}
$$
In fact, for every $V\ge2$, the union of all deficits in $[0,V]$ across the orders $h\ge\lceil\log_b(4V+4)\rceil+h_0$ has at most $O_b(1+\log V)$ members, for a fixed sufficiently large $h_0$.

To prove this, use the high record sets $\mathcal H_n$ in [IntermediateCounts](../comparison/IntermediateCounts.md). Their cardinalities satisfy $|\mathcal H_{n+1}|\le|\mathcal H_n|+u$ by (6) there, with $u$ the orbit size. If $h>n_0=\lceil\log_b(4V+4)\rceil+h_0$, the miss is high and its deficit is less than half of $b^{h-1}$. Section 3 of [LargeDeficits](../comparison/LargeDeficits.md) projects it with **the identical integer deficit** to the list at order $h-1$. Repeating gives membership in $\mathcal H_{n_0}$ for the entire union. This proves the assertion. For (2) take $V=3DN$. Each integer on that list is within the stated distance of $Dh$ for at most $O_{b,B}(\log N)$ possible $h$, proving (2).

At coefficient $c$ itself a near miss of this size is excluded at every sufficiently large order. Indeed it fits the allowance $h^5$ of [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md), whose eventual list has bounded deficits. At coefficients $c+2$ through $C$, [LowerTerminal](../comparison/LowerTerminal.md) already gives bounded misses for the allowed small signed starts.

## 2. What an early hit forces at full rank

At each regular height use the $\ell$ listed points of the terminal table at $C$ and follow them across consecutive blocks with coefficients $C-1,C-2,\ldots$. A block at $B$ has width $P^2$ and effective drift $P-H-B$. Throughout we use $a_0\le B\le C$ with $C-a_0=o(b)$, so all the placements required by PhaseRouteCuts are available.

We recall the implications of full rank from [PhaseRouteGap, Sections 1–2](PhaseRouteGap.md). At the beginning of one block suppose the incoming phases run through the full label and the offsets lie in $[0,H+O_b(\log h)]$. The predicted phases at the next entrance are obtained by $P+1$ doublings. The negative lift of a prediction is the comparison deadline tag. An ordinary exit has that phase. A departure one step earlier has the preceding phase in doubling order and offset $O_b(h)$. These are the only options.

If one exit is ordinary with offset at most $H+O_b(\log h)$, then **all** are ordinary, all offsets are at most $H+O_b(\log h)$ and their diameter is $O_b(\log h)$. Briefly, proceed in the cyclic order of the predictions. An early departure at the next index would give equal phases in the two small windows. An ordinary successor with offset $y$ much greater than the current $x$ can use the local drift $y-x-s_b(x)$ for an immediate identification, or the other row at scale $P$ if this drift exceeds the placement range. Both would contradict full rank. The remaining upper increment is $O_b(\log h)$, which suffices on traversing the entire fixed cycle. An orbit with $B<c_i$ cannot occur in that situation: its exit is either one step earlier or ordinary with offset at least $P/2-1$.

Suppose now one of these ordinary small outputs comes from an actual early comparison hit. Then its offset is $H+O_b(\log h)$, so **all** offsets lie within $O_b(\log h)$ of $H$. At all but a density-zero set of heights this forces every output to come from an early hit. To verify this consider the signed comparison from
$$
                       y(0)=H+B-1-F(x),\qquad F(x)=x+s_b(x).
$$
Its input is between $-O_b(\log h)$ and $H+O_b(1)$. On the last nonnegative portion before a hit or a large positive endpoint it is exact and ordinary, with entry $O_b(h)$ by the sign-change bounds in PhaseRouteGap. Without a hit, an ordinary output in the indicated band would have to be the deficit at $P$ on just such a portion. This is excluded at $c_i+1$ by (2), and at $c_i$ or above $c_i+1$ by the bounded-miss observations of Section 1. There are finitely many orbits and coefficients at the fixed base. The constants in the band can be chosen uniformly since only finitely many blocks are used.

Thus after one known hit, even at an unclassified coefficient on another orbit, all the inputs to the next block are given by a **finite list of formulas**. Indeed the hit pairs $(\tau,w)$ have positive bounded leads and bounded overshoots by FirstUnitCoefficient, Section 1, and [PhaseBridgeEntry](PhaseBridgeEntry.md). The physical offset formula for block $B$ starts at
$$
                     H-1-B-F(w)-s_b(\tau)
$$
and applies $z\mapsto F(z)-B-s_b(i-1)$ for $i=\tau-1,\ldots,1$. This is [NextTables, Section 3](NextTables.md). There is no assumption that the choice of pair is independent of the height.

## 3. Passing the largest first coefficient

Suppose $c_-<c_+$ and $r_*=\ell$. By PhaseRouteGap we may assume $c_+-c_-\le2$. At $C$ all members of the initial list give early hits and the outgoing phases run through the label. At each following coefficient $B\ge c_+$ a minimum orbit has $B\ge c_-+2$ except possibly at $B=c_+$ in the spread-one case. While this inequality holds it supplies an ordinary small output by LowerTerminal. Hence Section 2 propagates the full set of phases and the small upper bound down to the entrance to block $c_+$. This induction needs only a small ordinary output and permits a bounded miss.

We claim that at $c_+$ one can obtain an **early hit** on a maximum orbit, outside a density-zero set of heights. If $c_+=C$, the initial table supplies it and all its phases directly. Otherwise, choose a maximum orbit whose immediate predecessor in cyclic order is not a maximum. Such an orbit exists since the first coefficients are not constant. As $g$ divides sufficiently high powers of $b$, the rotation by $P+1$ moves each orbit to its immediate successor. Therefore every predicted tag on this maximum orbit comes from the chosen nonmaximum orbit at $c_++1$. There $c_++1\ge c_{\rm prev}+2$ and all its offsets are given by the known signed table. They are either fixed bounded deficits or from the finite early formulas of Section 2. This remains true if the preceding block was the initial one.

Apply the claim of NextTables, Section 3, to these inputs at $B=c_+$. It uses [TypicalLaunches](../comparison/TypicalLaunches.md) and its preimage bounds on the specified formulas. Its density-one assertion is simultaneous over the finite menus and all possible tags. In particular activity of the chosen orbit gives an early hit. The full-rank conclusion of Section 2 then makes every output at $c_+$ an early hit, including all the possible unclassified transitions. On any maximum orbit, an early hit from the final ordinary portion is in the unique stabilized list at $c_i$. Thus every tag on every maximum orbit is early.

## 4. The next coefficient

All inputs at $B=c_+-1$ are now on the finite menus. If any orbit has $c_i=B$, use NextTables once more on this orbit. An early tag exists by activity, and hence that orbit supplies a small ordinary exit. Section 2 would force all exits to be ordinary and small, impossible on a maximum orbit since $B<c_+$. This eliminates spread one and the three-level case of spread two.

In the remaining nonconstant case there are just the two values $c_-$ and $c_-+2$. If some minimum has $d_i<c_i$, then $d_i+2\le c_i+1=B$. [FiniteTracking](../comparison/FiniteTracking.md) and [LowerTerminal, Section 2](../comparison/LowerTerminal.md) give a signed terminal table for this orbit also at $B$, with only early hits and bounded misses. The same contradiction follows. Thus every minimum has $d_i=c_i$. All the density-one conditions used above can be intersected with the positive lower density of regular heights. This proves the theorem. $\square$

In particular a nonconstant list of first coefficients on a prime period in the indicated regime can obstruct this argument only by omitting its middle integer. Tied coefficients and the remaining two-level case require a further step. The [integer checks](verify_moving_deficits.py) test the projection coordinates, the moving-band count and the cyclic choice of a predecessor.
