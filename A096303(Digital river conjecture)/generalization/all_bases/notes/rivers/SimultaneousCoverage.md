# Simultaneous coverage without a coefficient-gap assumption

Use a sufficiently large base $b$, $D=b-1$, and one nonzero physical label of period $\ell=gu$ in the notation of [RecordRuns](RecordRuns.md). There are $g$ minimal rotation orbits, each of size $u$, on the negative stable lift. The integer $g$ is the largest divisor of $\ell$ supported on primes dividing $b$. Use $C,a_0,\Delta=C-a_0$ of [RaisedCoefficient](RaisedCoefficient.md), and $\omega=1-U-a_0/b$ of [LinearClasses](LinearClasses.md). Write
$$
   L=\log b,\qquad \sigma=\frac1{1000}(\log L/L)^{1/3},\qquad
   N=\lfloor b^{1-8\sigma}\rfloor,\qquad S=\lfloor N/4\rfloor .
$$

For $0\le i\le S$ consider the terminal comparison table $E_{C+i}$ of [RankIntervals, Section 1](RankIntervals.md). At $P=b^h$ let $J_i=P+Dh-C-i$. A height is **covered** if the following holds simultaneously for these tables. For each $i$, each integer $1\le a\le P/2$ with $k=(J_i-a)/D$ integral, and all inputs of the label below $J_i$ at drift $a$, the path visits a listed point
$$
                         b^k-\tau P-1-w,\qquad (\tau,w)\in E_{C+i},
$$
before its first exit at $b^k$. Each table has exactly one early pair per deadline tag.

**Theorem (hand argument).** The upper natural density in $h$ of the heights which are not covered is at most
$$
       \boxed{\qquad O\left(\frac{\ell}
                   {\min(g,N)\,\sigma L\,\omega^2}\right).\qquad}      \tag{1}
$$
The implied constant is absolute. In particular there is an absolute $c>0$ such that if
$$
                        \ell\le c(\sigma L)^{1/5},                   \tag{2}
$$
the covered heights have lower density at least $1/2$. For any bounded period the lower density tends to one with $b$. This last statement uses the order of limits in which we take the density at the given base first.

No relation such as $C-c_r\le1$ between the raised coefficient and the first exact coefficients is assumed. The result is simultaneous over a growing range of terminal coefficients. When (1) is large, [HalfCell](HalfCell.md) still supplies another test under its separate hypothesis.

## 1. A repetition at the next block forces a sizable endpoint

Write $Q=P/b$, $R=Q/b$. We have
$$
 \Delta\le 2 b^{1-(1000/30)\sigma}+1,\quad
  \omega\gg L^{-2},\quad N=o(b\omega/L^4),\quad \Delta=o(N).
$$
These follow from [FasterMargin](../comparison/FasterMargin.md) and [SpeedEnvelope](../comparison/SpeedEnvelope.md). In particular $N+\Delta+20$ fits the original simultaneous allowance $J_b$ of [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md), as well as the larger one of [ExponentialGrid](ExponentialGrid.md).

The table construction and entrance reduction of [TableIntervals, Section 1](TableIntervals.md) apply through $S$. Here only the proof before the use of the one-unit gap is needed. To check the increase in $S$, the lower passage at $C+i$ uses the decreasing cost, with $|1-C-i|\le b/5$. The upper cell bound and the projection to the preceding digit require $\Delta+i+5\le J_b$. The last three blocks use the same two entrance intervals with the left allowance nondecreasing in $i$. Thus the early tables and reduction are unchanged. In particular the number of choices of $i$ is not a factor in the density estimate.

A failed height supplies **one** path with consecutive exceptional blocks of coefficients $C+j$ for at least $S+3\le j\le N$. The block numbers decrease in chronological order. The paths have one repetition in each of these blocks, and the orbit indices after the repetitions advance by one modulo $g$. Write $r$ for the index after the repetition in block $j$ and $v_r=C-c_r$. This orbit is active and $v_r>0$ by [RecordLaunches](../comparison/RecordLaunches.md) and RecordRuns. Its held input clock $t_j$ satisfies
$$
      (j+v_r-k_r)Q<t_j<(j+v_r)Q,\qquad k_r=\min(2,v_r),              \tag{3}
$$
by the argument of [LowerTerminal, (5)](../comparison/LowerTerminal.md) with reference $C$. It uses the two-unit transfer only on the active orbit in question.

For $S+4\le j\le N$, denote the final depth in block $j$ by $w_j$. It is also the initial depth of block $j-1$. Put
$$
                            J_0=\lfloor b\sigma\omega\rfloor .
$$
We claim
$$
                         J_0 Q\le w_j<0.8P.                          \tag{4}
$$
The upper bound is the failed left entrance test of RecordRuns. For the lower bound use the proof of SpeedEnvelope, Section 7, through $b^{1-6\sigma}$ periods of length $Q$. The coefficient of the next block is $C+j-1$ and
$$
       (C+j-1-a_0)/b\le(\Delta+N)/b=o(\sigma\omega).
$$
So until a first attainment of $2\sigma\omega P$ the parameter on each short interval is at most $1-(1-3\sigma)\omega$. By that proof, an entry at most $J_0Q$ has subsequent increase per period, in units of $P$, at most $b^{-1+4\sigma}+o_h(1)$. This also applies to any fresh nonnegative portion. The total increase is less than $\sigma\omega$ for sufficiently large $b$ and then $h$. But block $j-1$ has a repetition before $(N+\Delta)Q\le b^{1-6\sigma}Q$ by (3), which is impossible. This proves (4).

## 2. What one orbit costs

Use mesh $Q=b^n$, $n=h-1$, high threshold $J=\lfloor b\omega/100\rfloor$ and losses $Z_{1,n}(r),Z_{2,n}(r)$ as in [LogarithmicCount, Section 1](LogarithmicCount.md). Omit a term if the coefficient in its definition exceeds $C$. The mean bounds are
$$
           \langle Z_1(r)\rangle\le u,\qquad
           \langle Z_2(r)\rangle\ll \frac{b}{L\omega}\,u .           \tag{5}
$$
We show that every orbit occurring in the range of (4) satisfies
$$
                     Z_{1,n}(r)+Z_{2,n}(r)\gg J_0.                  \tag{6}
$$

Remove $(j+v_r-k_r)Q$ from time on the last nonnegative portion after the repetition. The coefficient is $c_r+k_r$ and its input has height $O_b(h)$, at an arbitrary clock. It ends at time $dQ$, $d=b-j-v_r+k_r$, with endpoint $w_j$ of (4). There was no previous hit of $dQ$ since $b-d=o(b)$ and a decrease of a fixed fraction is impossible by the complementary reverse bound within $P$. The same argument applies at all translations below.

At $k_r=1$ test for the first low cut from index two, as in [LinearClasses, Sections 2–3](LinearClasses.md). A low cut means no hit by the deadline and an endpoint below $(i-1)Q+JQ/b$ at the cut $iQ$, or a path not yet present. A low cut exists because the endpoint is below $0.8P$. At a low cut $a\le J_0/2$, remove $aQ$ in time and $(a-1)Q$ in position. The last nonnegative portion at $c_r$ starts at most at $JQ/b$ and has at least three cells remaining in its horizon. Its small alternative gives an original endpoint at most $(a+2+3\Delta)Q+O_b(h)$, while the continuing alternative gives $(d-1)Q+O_b(h)$. Both contradict (4). Thus at least $J_0/2-O(1)$ consecutive high records end at a missing successor. The same argument works with an initial allowance $JQ/b$ when testing from cut **three**, by the extra cell in LinearClasses. The longest chain in this component costs $\gg J_0$ in $Z_{1,n}(r)$ since $J_0=o(J)$.

At $k_r=2$, test the first low cut $a$ from index two. If $a\ge J_0/2$, the terminating high chain costs $\gg J_0$ in $Z_{2,n}(r)$. Omitting the first record for this count still leaves the asserted order. Otherwise translate at $a$ to coefficient $c_r+1$ exactly as above. The required endpoint is now at least $J_0Q/2$, with deficit at least $P/10$ at its new deadline. Apply the preceding first-layer argument from cut three with $J_0/2$ in place of $J_0$. This gives the required charge to $Z_{1,n}(r)$. All the deterministic transfers just used are within one orbit, since shifting by $Q$ preserves it. This proves (6).

## 3. Summing the charges

Among the indicated $N-S-3$ consecutive indices, at least a constant times $\min(g,N)$ different orbits occur. Sum (6) over those orbits and then sum over the failed heights. The upper mean of the losses over **all** orbits is $O(b\ell/(L\omega))$ by (5). Dividing by $J_0\min(g,N)$ proves (1). In particular this argument does not multiply an individual orbit's charge by its number of visits.

For (2), $\omega\gg\ell^{-2}$ by LogarithmicCount, Section 2. Thus (1) is at most an absolute constant times $\ell^5/(\sigma L)$. The remaining claims follow. $\square$

## 4. Consequences for the meeting problem

Whenever (1) gives positive lower density of coverage, in particular under (2), [LeadGraph](LeadGraph.md) and [TileRanks](TileRanks.md) give the following conclusions **without** the gap hypothesis of HalfCell.

* The constrained minimum rank $r_*$ from TileRanks divides $\ell$, and $\sup_e N_e(\mathcal R)\le r_*$. This is a divisor assertion for that rank, not for the actual count.
* For each of the $S+1$ tables one can also bound $\sup_e N_e(\mathcal R)$ by the independence number of its lead graph. The minimum of these bounds applies. Thus if even one table has a complete graph, coalescence on this label holds at every drift.
* For a label of length two, a counterexample requires the two leads to be equal in **every** one of the tables $C,\ldots,C+S$. For any prime length the mixed-type test of [NextTables](NextTables.md) also applies. Its use of HalfCell in Section 2 is exactly the coverage argument on a list of preceding blocks. Those same blocks and (3)–(6) work at the shifted boundaries there.

The proof gives no general separation between the two leads in the length-two example. Nor does the density conclusion alone ensure coverage at the prescribed heights of [PhaseBridge](PhaseBridge.md).

See [the clock restriction](ResetWindows.md) for the two remaining times at a failed block and [the finite checks](verify_coverage.py) for the arithmetic of the charges.
