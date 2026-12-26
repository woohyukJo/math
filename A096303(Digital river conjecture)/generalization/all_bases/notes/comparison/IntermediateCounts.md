# Counting intermediate terminal depths one coefficient above unit speed

Fix a sufficiently large $b$ and a minimal stable rotation orbit $\mathcal P$ as in [FirstUnitCoefficient](FirstUnitCoefficient.md). Let $u=|\mathcal P|$, $c=c_{\mathcal P}$, and assume $c+1\le C$ with the notation there. Put
$$
                l=3(c-a_0),\qquad J=J_b,\qquad K=J-l-6 .
$$
Thus $J<b/10$ and $K\sim J\gg b/(\log b)^4$ uniformly as $b\to\infty$. We study the comparison **at $c+1$**
$$
 x(t+1)=F(x(t))+c+1-s(t),\quad x(t)-t+c\equiv2^t p\bmod D,\quad p\in\mathcal P. \tag{1}
$$
Use nonnegative portions and stop at a negative output. All clocks and states are integers.

For $B=b^n$ and $d=b$ or $b-3$, take any entry by clock $dB$ with height at most $(n+1)^{12}$. Count the distinct endpoints $x(dB)$ in
$$
                         [JB,(d-J)B] \tag{2}
$$
from paths staying below $dB$ through that clock. Denote this count by $M_n(d)$. We also use the event $I_n$ that at least one of the two counts is positive.

**Theorem.** At each fixed sufficiently large base, with averages taken over the integer exponents $n$,
$$
 \limsup_{N\to\infty}\frac1N\sum_{n=1}^N I_n\ \le\ \frac{u}{K},\qquad
 \limsup_{N\to\infty}\frac1N\sum_{n=1}^N M_n(d)\ \le\ \frac{bu}{K} . \tag{3}
$$
In particular the number of intermediate endpoints is bounded on average, independently of the exponent. A bound above one on the first limsup can of course be discarded. These estimates concern heights, not a probability distribution of the entrances to a physical block.

## 1. Records and the alternative after a low cut

At scale $n$ use all starting heights up to $n^{12}$ and arbitrary entry clocks through $B$. Record a first hit of $B$ by $B$ as $(\tau,w)$ as in [StableRecords](StableRecords.md). Also record a miss by its deficit $e=B-1-x(B)$ if $x(B)\ge JB/b$. Let $\mathcal H_n$ be the resulting set, $N_n=|\mathcal H_n|$. The deficit allowance is now a fixed fraction of the spatial interval. The hit pairs have uniformly bounded leads and overshoots by [FirstUnitCoefficient, Section 1](FirstUnitCoefficient.md).

Consider a path at the larger scale with target $dB$, stopped at its first hit or at its clock. For $2\le j<d$ call the cut $(jB,jB)$ high if it has a first hit by its clock or, in the absence of such a hit,
$$
                        x(jB)\ge(j-1)B+JB/b .
$$
Call it low otherwise, including a path starting after its clock. We use the cuts only when a first hit of $dB$ has not intervened.

A high cut supplies an element of $\mathcal H_n$. Indeed before the cell starting at $(j-1)B$ the peak is at most $(j-1)B+O_b(n)$ by the upper cell bounds of FirstUnitCoefficient. Subtract $(j-1)B$ from both coordinates on the last nonnegative excess portion ending at the specified hit or miss. It begins at height $O_b(n)$, since $j\ge2$ and the original floor is much smaller than $(j-1)B$. Every input fits the matching prefixes, and the large clock translation preserves the phase set.

At a low cut $j$ with $d-j\ge2$, any later terminal outcome is either
$$
 \begin{array}{ll}
 \text{small:}&x(dB)\le(j+1+l)B+O_b(n),\\
 \text{shifted:}&x(dB)=(d-1)B+O_b(n)
                    \text{ in a fixed list of at most }u\text{ values}.
 \end{array} \tag{4}
$$
In particular there is no early hit of $dB$ after this low cut. The shifted list depends on $n,d$ and the parameters, but not on $j$. In using this assertion we require $j+1+l<d$, as will always hold below.

To prove it, use clock origin $jB$ and spatial origin $(j-1)B$. As long as the state is above that origin and below $dB$ the coefficient becomes **$c$**. At time zero its local height is at most $JB/b$, or the portion begins later by crossing from below or by original entry. In the latter cases the height also lies in the same range. Apply the upper cell bound on $[0,B]$. On the second cell a nonnegative excess over the next level $B$ starts at height $O_b(n)$. If it supplies a record at the second cut with allowance $n^5$ as in FirstUnitCoefficient, it continues through the remaining matched cells by the permutations at $c$. Its final record is at the target $(d-1)B$ and determined by the final tag. The bounded early steps from a hit to clock $dB$ give a unique value for that tag, using (1) in the original coordinates. There are at most $u$ tags because all the translations are by multiples of $B$.

Otherwise at the second cut the gap is greater than $n^5$ or the portion has not started. After subtracting the two matched prefixes on the local clock and local state, each positive crossing is delayed, and [FirstUnitCoefficient, (5)](FirstUnitCoefficient.md) gives peak at most $lB+O_b(n)$ above this second level. This gives the small bound. One may take the last nonnegative portion over $(j-1)B$ up to the putative hit of $dB$ or the deadline. Before that hit all the digits used here add exactly, since both original coordinates are below $dB\le bB$. The two outcomes preclude such a hit, proving (4).

## 2. A partial function on the records

Successive high cuts at $j,j+1$ are related by one partial function on $\mathcal H_n$. In coordinates $t=jB+v$, $x=jB+z$ it is given by
$$
                   z'=z+\sigma_n(z)+c+1-\sigma_n(v), \tag{5}
$$
where $\sigma_n$ is as in StableRecords. Start from $v=-\tau,z=w$ or $v=0,z=-1-e$. Stop at the next first hit or deadline, returning a special symbol for a low cut. This rule is independent of $j$ as long as $1\le j\le b-1$.

To check its range, the initial position at a high cut is at least $(j-1)B+JB/b$ unless the recorded hit already has position at least $jB$. Until reaching the next pivot the state can lose only $o(B)$ by complementation below $bB$ and [AnyStride, (2)](AnyStride.md) at coefficient $-c-1$. Indeed the complement is at most $bB$, and at fixed $b$ the reverse peak increases every such floor by $o(B)$ uniformly. This proves $z>-B$, including at a first low successor. The initial lead is bounded. No earlier piece could have reached the next target, and the final update is made below it. This proves the asserted determinism, including the first transition from high to low.

## 3. The loss in the number of records

First consider the list $\mathcal H_{n+1}$, so the terminal time is $bB$. An outcome not among the at most $u$ shifted values of (4) must have a high cut at $j=2$. Indeed the alternative small value there is less than $JB$. For fixed $j=2$ its record determines the entire rest of the path. It follows that
$$
                    L_n:=N_n+u-N_{n+1}\ge0 . \tag{6}
$$
Any set of records that cannot serve at $j=2$ for a nonshifted high outcome has size at most $L_n$.

Now take a path giving (2) for either choice of $d$. Let $a$ be its first low cut from $j=2$ onwards. It exists and
$$
                        J-l-1\le a\le d-J+2 . \tag{7}
$$
Indeed (4) excludes any earlier low cut since the shifted alternative exceeds $(d-J)B$ and the small alternative would be below $JB$. At $d-J+2$ a high cut would have position at least $(d-J+1)B$, and losing a whole $B$ before the end is impossible by the same reverse estimate. In particular the use of (4) for the lower bound is within its specified range. The path gives at least $K$ consecutive high records immediately before $a$ at indices at least two.

Consider the records at $j=a-r$, $1\le r\le K$. They are distinct because the number of transitions in (5) to the first low cut is $r$. None can serve at index two for a nonshifted member of $\mathcal H_{n+1}$. If one did, the first low cut on that continuation would be $2+r$, by (5). By (4) either it gives a shifted outcome or its value is at most $(3+K+l)B+O_b(n)<JB$. Both contradict the choice of the continuation. Thus
$$
                          K I_n\le L_n. \tag{8}
$$

For a fixed $d$ take one witness per distinct endpoint counted by $M_n(d)$. Charge its $K$ records just selected. One record can be charged at most $b$ times, because at any fixed index $j$ it determines the entire remaining path and there are at most $b$ indices. It follows that $K M_n(d)\le b L_n$. Sum this and (8) over the sufficiently large exponents. The $N_n-N_{n+1}$ terms telescope and the last negative term can be dropped. This proves (3). $\square$

## 4. Consequence at a distance of one

Suppose for a single label that **every** minimal rotation orbit has $C-c_{\mathcal P}\le1$. Let $s_1$ be the total size of those with difference one. At every fixed external drift the number of meeting classes on this label is finite. More precisely, let $F_0$ be the number of pairs in the finite rectangle of [RaisedCoefficient, (4)](../rivers/RaisedCoefficient.md) for the terminal coefficient $C$. Then the class count is at most
$$
                         F_0+\left\lfloor b s_1/K_0\right\rfloor ,
                  \qquad K_0=J-3\Delta-6 . \tag{9}
$$
Here the displayed coefficient difference is an additional condition. No assertion about its validity at every radix is made.

Indeed only the orbits with difference one can leave a possible exceptional first repetition in block 3. Its clock is then in $(3Q,4Q)$. Subtract $3Q$ from time and take the last nonnegative portion after that reset. If its depth at the end gives neither entrance in (5) of RaisedCoefficient, that depth is in (2) with $B=Q$, $n=h-1$ and $d=b-3$. The upper endpoint in (2) has slack since the left allowance there exceeds $J+3$ in units of $Q$. There cannot have been an earlier hit of $dQ$ on this portion, since a subsequent drop of at least $JQ$ is excluded by the reverse estimate, complementing below $P$. The entry is $O_b(h)$ and the translated coefficient is $C=c_{\mathcal P}+1$. Thus each counted endpoint fixes an actual position and accounts for at most one class.

Sum (3) over these orbits. There are arbitrarily large exponents at which the total count is at most $\lfloor b s_1/K_0\rfloor$, by integrality. On these exponents place a cut $Y=U b^\theta P^2$ with $U$ a repunit of length $d_0-e$ for fixed $d_0>e$, $d_0\equiv2-C\bmod D$, and $\theta=(P-Dh-C+1-d_0)/D$. The four blocks have the required drifts and any fixed finite set of older starts enters within the stated bounds. All nonexceptional paths visit one of the $F_0$ points, proving (9).

If $s_1<K_0$, the first estimate of (3) also gives a positive lower density of exponents with no exception in this test. We have not proved that those exponents include the special heights used for the simultaneous mergers of [PhaseBridge](../rivers/PhaseBridge.md). Counting the early points individually in (9) avoids that extra requirement.

The [integer checks](verify_intermediate_counts.py) compare actual local transfers with (5) and test the counting argument on finite partial functions. The asymptotic hypotheses are not inferred from the tests.
