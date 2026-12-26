# Consecutive exceptional blocks and the order of their phases

Fix a sufficiently large $b$ and a nonzero physical label $\mathcal R$ of length $\ell$. Write $D=b-1=2^\alpha m$. Use $\mathcal P$ for the stable lift of $-\mathcal R$ modulo $D$, and $\sigma$ for doubling on it. The inverse powers of $\sigma$ are taken in this cycle. Write $\ell=gu$, where $g$ is supported on primes dividing $b$ and $(u,b)=1$. Partition $\mathcal P$ into the orbits $\mathcal P_r$ of $\sigma^g$, indexed so $\sigma\mathcal P_r=\mathcal P_{r+1}$, with indices modulo $g$. Each has size $u$.

Take the coefficients and allowances of [RaisedCoefficient](RaisedCoefficient.md) and [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md). Write
$$
 c_r=c_{\mathcal P_r},\quad v_r=C-c_r,\quad
 0\le v_r\le\Delta=C-a_0,\qquad
 J=J_b,\quad j_*=J-\Delta-1,\quad N=j_*-2 .
$$
In particular $N\sim J\gg b/(\log b)^4$. For a phase $p\in\mathcal P_r$ write $E_p$ for its unique record at coefficient $c_r$.

Use the following subset of $\mathcal P$:
$$
 \mathcal B=\{p\in\mathcal P_r:\ v_r>0,\ E_p\text{ is an early hit}\},
 \tag{1}
$$
taking the union over $r$. One may further delete any phase for which all sufficiently large starts at clock zero and coefficient $c_r$ with that normalized phase are known to be successful in the sense of [RecordLaunches](../comparison/RecordLaunches.md).

## 1. A finite condition on runs

Take $Q_0$ to be any residue modulo $\ell$ attained by $b^{h-1}$ for arbitrarily large $h$. Thus $Q_0=0\bmod g$. Define on the whole cycle
$$
 \Psi_{Q_0}(p)=\sigma^{v_r Q_0}p\quad(p\in\mathcal P_r),
 \qquad
 \Phi_{Q_0}=\Psi_{Q_0}\,\sigma^{1+DQ_0}\,\Psi_{Q_0}^{-1}. \tag{2}
$$
The permutation $\Psi_{Q_0}$ acts within each $\mathcal P_r$.

**Theorem.** If for some such $Q_0$ there is **no** $p$ with
$$
              p,\Phi_{Q_0}p,\ldots,\Phi_{Q_0}^{N-1}p\in\mathcal B, \tag{3}
$$
then the label has one meeting class for every nonnegative external drift. In particular, the conclusion holds if
$$
                          |\mathcal B|<\min(N,\ell). \tag{4}
$$
It also holds if every string of $N$ consecutive orbit indices contains some $r$ with $v_r=0$, regardless of the sizes of the individual orbits.

For (4) we can take $Q_0=1\bmod u$ and $Q_0=0\bmod g$. Indeed take $h-1$ sufficiently large and a multiple of the order of $b$ modulo $u$ (no restriction if $u=1$). Then $1+DQ_0$ is $1$ modulo $g$ and $b$ modulo $u$. It is prime to $\ell$, so (2) is a single $\ell$-cycle. The string in (3) visits $\min(N,\ell)$ different phases. Also at every step the orbit index advances by one, since the exponent is one modulo $g$ and the conjugating permutation preserves every orbit. Notice that $N$ need not reach $\ell$.

This is a sufficient condition, with data from exact unit-speed paths instead of a universal early exit at the upper thresholds. We have no general bound on the longest run in (3), nor an effective cutoff for computing the eventual lists here.

## 2. More blocks in the same placement

Put $P=b^h$, $H=Dh$, $Q=P/b$, $R=Q/b$. Use the placements of [PhaseBridge](PhaseBridge.md) with terminal coefficient $C$, and the entire finite rectangle of early pairs from RaisedCoefficient. The required $Q_0$ is realized along an arithmetic progression in $h$ because powers of $b$ modulo $\ell$ are eventually periodic. PhaseBridge, Section 5 permits this progression.

For $0\le j\le j_*+1$ the block
$$
                [Y-(j+1)P^2,Y-jP^2)
$$
has drift $P-H-C-j$ in its own coordinates. Indeed the prefix just before $Y$ has maximal final digit and $j_*+1<b$. For any fixed finite set of earlier starts all paths enter block $j_*$ with stable phases at offsets at most $P+H+o(h)$. The same offset bound holds at each subsequent entrance.

Use the depth and repeated index rule of RaisedCoefficient, (3), with coefficient $C+j$. For every $j\ge2$ through $j_*$ call the entry acceptable if its offset lies in
$$
    [0,M Q+3H/2]\quad\hbox{or}\quad
    [P-JQ-O_b(h^{12}),P+H+o(h)], \tag{5}
$$
where $M=b+C+2-\lceil b/2\rceil-8$. The constant in the lower endpoint of the second interval can be fixed large enough for all bounds below. We have $M>3J$ eventually, since $J=o(b)$.

An acceptable entry into any block from $j_*$ through $3$ gives an acceptable entry in the next block. Here are details, also for other entries.

* No fresh comparison of initial height at most $JQ+o(P)$ can reach $P$ through clock $JQ$ for the coefficient $C+j$, by [PhaseBridgeSubdivisions](PhaseBridgeSubdivisions.md) and $\Delta+j\le J-1$. After a repetition the new entry is $O_b(h)$, as are later sign changes, so a second repetition is late.
* At and after $(\Delta+j+1)Q$, a repetition leaves only $O_b(h)$ positive depths. All remaining $Q$-cells have upper coefficient below $a_0$. The next block receives offset at most $H+o(h)$ or in $[P-O_b(h),P+H+o(h)]$. The decreasing-clock bound on negative depths applies with fixed coefficients since $b$ is fixed first.
* If there is no repetition, or just one at or before $jQ$, subtract $jQ$ from time. The resulting coefficient is $C$. The exact launch and retention estimate of RaisedCoefficient, Sections 2 and 4, with $j$ in place of 3, gives depth at least $P-jQ-H-o(h)$ at the end, or an earlier small arrival. This uses $s(jQ+t)=j+s(t)$ through the last input and the single-digit target $(b-j)Q$. Hence the next offset is at most $jQ+H+o(h)$.
* From the left interval in (5), use the pivot $P-MQ$ as in [PhaseBridgeBlocks, Section 3](PhaseBridgeBlocks.md). Its coefficient is $C+j+b-M\ge\lceil b/2\rceil+8$, so the first repetition is before $Q$. From the right interval a first early repetition is excluded by the first item.

An acceptable entry into block 2 reaches the common point of PhaseBridge by RaisedCoefficient, Section 3. Thus a path still not accounted for must give an unacceptable entrance in **every** block down to block 2. In each block $j_*,\ldots,3$ it has exactly one repetition, and it leaves with an intermediate offset at clock $P$. It cannot arrive on the negative side of the last input, since that arrival is small.

## 3. Tracking the phase of the one repetition

In block $j$ let $p_j$ be the normalized comparison phase after the repetition. On a portion with no repetition the shifted physical phase is $-\sigma^i p_j$ at clock $i$. At a repetition the normalized phase doubles because the actual river advances but the clock is held fixed. Since the end of the block uses clock $P$, the next normalized phase after the repetition is
$$
                          p_{j-1}=\sigma^{P+1}p_j . \tag{6}
$$
Let $r$ be the index of $p_j$ and $q_j=j+v_r$. A repetition at or after $q_jQ$ gives an acceptable exit by [FirstUnitCoefficient, Section 5](../comparison/FirstUnitCoefficient.md) after replacing 3 by $j$. Indeed the last nonnegative portion has polynomial height at entry and coefficient $c_r$ on subtracting $q_j Q$. Its final depth is at most $(1+3\Delta)Q+O_b(h)$ or is $P-q_jQ+O_b(h)$. Here $1+3\Delta<J$ and $q_j<J<M$.

Consequently the remaining path has a repetition at an index $i_j$ satisfying
$$
                jQ<i_j<(j+v_r)Q . \tag{7}
$$
It has a nonnegative depth above $(h-1)^{12}$ at $q_jQ$ and stays nonnegative thereafter, since any later fresh entry would give the same dichotomy. On this translated clock the initial phase is
$$
                         \pi_j=\sigma^{(j+v_r)Q}p_j.
$$
If $\pi_j$ is a miss tag, RecordLaunches forces a large terminal depth. The argument there with $q=q_j$ applies since $q_j+3\Delta+2<M$. The same holds if all large starts at that phase are successful. This proves $\pi_j\in\mathcal B$.

Put $z_j=\sigma^{jQ}p_j$. From (6) we get
$$
                       z_{j-1}=\sigma^{1+DQ}z_j,\qquad
                       \pi_j=\Psi_{Q_0}(z_j).
$$
Thus the sequence of $\pi_j$ in chronological order is exactly the string (3). Its exclusion proves the theorem. $\square$

## 4. Counting even when there is a long run

There is a second use of the consecutive blocks. Suppose that on the cyclic index set every string of $N$ indices avoiding $v_r=0$ has at least $s\ge1$ occurrences of $v_r=1$, allowing repeated indices. Other differences may be greater than one. Let $s_1$ be the total number of phases in orbits with $v_r=1$ and put $K_0=J-3\Delta-6$. For every external drift the number of classes on this label is at most
$$
                         \ell+\left\lfloor\frac{Nb s_1}{sK_0}\right\rfloor . \tag{8}
$$
If there is no string avoiding zero, Section 1 already proves coalescence.

To prove (8), allow all sufficiently large $h$ and place the blocks as in [IntermediateCounts, Section 4](../comparison/IntermediateCounts.md). Choose the drift immediately after $Y$ by [SingleDrift](SingleDrift.md) with size $\lfloor P/3\rfloor$ and residue $2-C\bmod D$. The carry exponent remains positive of order $P$. Every path reaching an acceptable entry gets to an early pair in the fixed rectangle (4) of RaisedCoefficient. Its first offset above $Y$ is $H+O_b(\log h)$ by the direct calculation in [BoundedRepresentatives](BoundedRepresentatives.md), so these paths merge to at most $\ell$ points by SingleDrift at row zero. The interval available after $Y$ easily contains the $O(P)$ further steps.

Now fix any finite collection of pairwise disjoint starts. Every path outside the preceding count must give at least $s$ occurrences of (7) on orbits with $v_r=1$. At each such occurrence subtract $jQ$ from the clock after the repetition. The last nonnegative portion has coefficient $c_r+1=C$ and starts at height $O_b(h)$. Its endpoint is counted by $M_{h-1}(b-j)$ of IntermediateCounts on that orbit, since it lies between $JQ$ and $(b-j-J)Q$ by $M>3J$. An earlier hit of $(b-j)Q$ is excluded by the reverse estimate as in that note.

The proof of IntermediateCounts, (7)–(8), applies without change to any $d=b-j$ here. The first low index is still between $J-l-1$ and $d-J+2$ because $d\ge b-J>2J$, with $l=3(c_r-a_0)$. At each fixed $j$ distinct disjoint paths have different endpoints. Sum their occurrences over the $N$ blocks and the indicated orbits. The sum of these endpoint counts has upper mean at most $Nb s_1/K_0$ by IntermediateCounts. Along arbitrarily large $h$ it is at most the integer part of this bound, so division by $s$ proves (8). The conclusion is uniform in the external drift.

For example, if $g\le N$ and even one orbit has $v_r=1$, every string visits it at least $\lfloor N/g\rfloor$ times. This gives finiteness regardless of larger differences elsewhere. A single orbit with $v_r=0$ in this range already gives one class.

The [integer checks](verify_record_runs.py) test the sign and repetition count, the conjugacy, the maximal period choice, and the cyclic counts in (8). The estimates on large radices are hand arguments.
