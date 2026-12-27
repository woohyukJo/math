# Two different slopes in a run of exceptional physical blocks

Keep [DenseTables](DenseTables.md). For a sufficiently large base $b$, fix one nonzero physical label $\mathcal R$, a doubling cycle on the odd part of $D=b-1$. On its negative stable lift write $\sigma$ for doubling, $\ell=gu$ for the period, $g$ supported on primes dividing $b$ and $(u,b)=1$. The minimal orbits under $\sigma^g$ have size $u$. Use $C,a_0,\Delta=C-a_0$, $\beta=\Xi+\Lambda$, $K=\beta b/\log b$ on the full lift. Put
$$
 L=\log b,\qquad \epsilon=\exp(-(\log L)^{3/2}),\qquad
      j_*=\lfloor0.88K\rfloor,\qquad S=\lfloor0.40K\rfloor .
$$
We take upper natural densities in the integer height $h$ at the fixed base. The error bounds are then uniform in the label.

Let $P=b^h$, $H=Dh$, $Q=P/b$, $R=Q/b$. Use successive physical blocks of width $P^2$ with drifts $P-H-C-j$, reading $j=j_*,j_*-1,\ldots,0$. Allow every stable entrance of the given label in the first block with offset from zero through $P+H+2b$. For $0\le i\le S$ test whether a path has a listed point $-\tau P-1-w$ relative to the right boundary of block $i$, for some $(\tau,w)$ in its early table $E_{C+i}$.

**Theorem (hand argument).** These tables exist, with one early record per deadline phase. The upper density of heights at which **some** test fails for **some** entrance is
$$
 \boxed{\qquad
           O\big(\epsilon(1+u/K)\big)\quad(\ell\ge b^{3/4}),\qquad
           O(b^{-1/4}L^3)\quad(\ell<b^{3/4}).
               \qquad}                                             \tag{1}
$$
In particular the bound is $O(L\epsilon)$ for every individual label. This is smaller than $L^{-m}$ for each fixed $m$, and $S$ can already be taken proportional to $K$. In a long cycle the key cost applies **at each failing height** before averaging.

## 1. Consequences of a failed test

Here are the details allowing a longer interval in the entrance reduction of [TableIntervals, Section 1](TableIntervals.md). Take $J'=\lfloor0.02K\rfloor$ for the right allowance in [RecordRuns, (5)](RecordRuns.md). At any $0\le j\le j_*+1$, on any sufficiently large spatial power, a fresh entry with height at most $J'Q+o_h(P)$ cannot hit $P$ through clock $(j_*+\Delta+6)Q$. Its normalized parameter is at most $0.90+o_b(1)$ by $\Delta=o(K)$ and the lower time bound of [UniformHarmonic](../comparison/UniformHarmonic.md) applies. The statement for every large power uses its own $P,Q$. In contrast to the earlier simultaneous allowance, the bound on height and the bound on time are chosen separately.

In [RaisedCoefficient, Section 2](RaisedCoefficient.md) the simple-target lower bound applies at every $C+i$ in the test, since costs decrease and $|1-C-i|\le b/5$ eventually. For the bounded first hits the exclusion just proved works through $(\Delta+i+5)Q$ and at the smaller power as well. After that time the coefficient on any new excess over a target, removing the indicated clock prefix, lies below $a_0$. This gives the same linear excess and finite rectangle, including strictly positive leads. The last two projections and the transfer permutations of [RankIntervals, Section 1](RankIntervals.md) therefore give the asserted stable tables. No bound on their leads uniform in $b$ is required.

Use the left entrance of RecordRuns, (5), unchanged. Any acceptable entry at $j\ge i+2$ gives a listed point in block $i$. Indeed a left entrance has a hold before $Q$, and a right entrance has no hold before $(j_*+\Delta+6)Q$. After any hold a new one cannot be early by the fresh-entry exclusion. A late hold gives a small or right entrance to the next block. With no hold or just an early one by $jQ$, subtraction of $jQ$ in time gives the ordinary launch at $C$, thus a left entrance. The left allowance contains every $(j+1)Q+O_b(h)$ used here. At the last three blocks use [RaisedCoefficient, Section 3](RaisedCoefficient.md) with $C+i$ as terminal coefficient. The left allowance only increases, the same exclusion through $(\Delta+i+5)Q$ suffices, and the delayed launch uses the simple-target and boosted bounds at $C+i$ and $C+i+D$. Thus every entrance in the common right allowance works also in this last step.

One witness to any failure consequently has exactly one hold at every $j$ from $j_*$ through $S+3$ and the usual positive segment before that hold. The last phase estimates of RecordRuns and [PeriodBound, Section 1](PeriodBound.md) give the window
$$
        (q-k_r)Q<t_j<qQ,\qquad
        q=j+v_r,\qquad v_r=C-c_r>0,\qquad k_r=\min(2,v_r),           \tag{2}
$$
at the input clock $t_j$ of the hold. Here $c_r$ is the first unit coefficient on the orbit $r$ after the hold. For clarity $t_j>jQ$ follows from the launch at $C$, and the upper endpoint follows from the small-or-continuing alternative after removing $qQ$ in time. The small allowance at $c_r$ is $(1+3\Delta)Q+O_b(h)$, strictly inside the right allowance. When $v_r>2$, the signed bound at $c_r+2$ gives the lower endpoint, with the physical boost allowed. These arguments occur at indices whose next block is unaccepted. The pre-hold positivity follows since a fresh entry after a fall cannot reach the target by $qQ$.

Let $w_j$ be the terminal depth, also the entrance depth in block $j-1$. Take the two index intervals
$$
       I_1=[0.73K,0.77K]\cap\mathbb Z,\qquad
       I_2=[0.43K,0.47K]\cap\mathbb Z .
$$
For $j\in I_k$, $k=1,2$, [HarmonicRuns, (2)](HarmonicRuns.md) in its all-cycle form gives $w_j\asymp KQ$. Indeed its proof applies on the positive segment in block $j-1$ using (2) there, regardless of the chosen terminal test. For $\ell\ge b^{3/4}$ use the sharper scale $K'$ from [SharpPassage](../comparison/SharpPassage.md). Uniformly,
$$
           \boxed{\quad
         w_j/Q=(1+H_k)K'-(k+1)(j-1)+O(\epsilon K).
                        \quad}                                     \tag{3}
$$
Here $H_k$ is the harmonic number. The parameter $(\Delta+j-1+w_j/Q)/K'$ is in a compact part of $(H_k,H_{k+1})$ by the coarse estimate and $K'/K\to1$. The tentative passage has clock $t_{j-1}+1$ and duration $(j-1+O(\Delta+1))Q$. Invert the linear piece of SharpPassage, (2), using $\Delta+1=o(\epsilon K)$.

## 2. What one terminal record specifies

Fix one rotation orbit $r$ after a hold. At a failing height consider the occurrences on the chosen witness in $I_1,I_2$ using this orbit. Split them as in [PeriodBound, Sections 1–2](PeriodBound.md). Use $J=\lfloor b\bar\omega/100\rfloor$ and chain length $\lfloor J/20\rfloor$ of [UniformGrid, Section 1](UniformGrid.md). In particular $K=o(J)$, so the first low cut will occur well before this chain length, and the high records can be charged using the full first-layer loss $Z^s_{r,h-1}$ of that note.

In the first alternative, the last nonnegative portion at $c_r+1$ on the clock shifted by $(q-1)Q$ has entry at most $JR$, horizon $(b-q+1)Q$ and endpoint $w_j$. Test for the first low cut $a_j$ from index three. The proof of [DenseTables, (4)](DenseTables.md) gives
$$
                      a_j=w_j/Q+O(1+\Delta).                         \tag{4}
$$
Indeed the preceding high record, when present, gives a lower bound $(a_j-2)Q-o_h(Q)$ for the endpoint. After a low cut the translated terminal portion at $c_r$ gives the small bound or position within $O_b(h)$ of the penultimate level. The latter is excluded by $w_j\asymp KQ$. This also excludes a first low cut at index three. The enlarged allowance and projection from cut three are exactly those in UniformGrid. There are $\gg K$ high records before this low cut. The last one belongs to a terminating component of the regular transfer, with lower cost $\gg K$ in $Z^s_{r,h-1}$. Thus if $t$ counts the different **last high tags** over the two intervals then
$$
                    t K\ll Z^s_{r,h-1},\qquad
                        \langle Z^s_r\rangle\le u .                  \tag{5}
$$
Here $\langle\cdot\rangle$ denotes upper mean. In particular these are tags of the first layer, even when $v_r\ge2$.

Write $p_j$ for the phase parameter after the hold, so $p_{j-1}=\sigma^{P+1}p_j$. Equality of last high tags implies
$$
                a_j-a_{j'}\equiv (D+Q^{-1})(j-j')\pmod u ,           \tag{6}
$$
since the tags are $\sigma^{(q+a_j-2)Q}p_j$ and $r$ is fixed. Inverses are modulo $u$.

The second alternative has a position $y_j((q-2)Q)\in[P-4Q,P)$ on the positive segment before the hold. In detail an excess above $JR$ after the hold at $(q-1)Q$ requires $t_j<(q-2)Q+3R$ by the small bound at $c_r-1$. The bound on the preceding position then follows from TightSpeed as in PeriodBound. The preceding full period has coefficient $c_r+3$ on orbit $r-1$. Thus this alternative requires $Z^f_{r-1,h-2}\gg b$ with upper mean at most $4u$ by [FastPulse](FastPulse.md). If $\ell\ge b^{3/4}$ the number $f$ of distinct such positions has
$$
                              \langle f\rangle\ll u/b .              \tag{7}
$$
We take zero counts in the absence of a witness. Equality of two such positions implies $(D+Q^{-1})(j-j')\equiv0\bmod u$ by the phase at the cut, with the same one hold still to come. It also implies $|w_j-w_{j'}|\le Q+o_h(Q)$ by PeriodBound, Section 4: at the cut the coefficient becomes $c_r+2$, the two continuations agree to the earlier translated endpoint, and on the extra time the large clock digit permits gain of at most one cell up to $o_h(Q)$. Here the endpoints are $\asymp KQ$ and the shifted clock digit is $b-O(K)$, so the same bound holds using the invariant ceiling above the next multiple of $Q$.

## 3. Two rotations with close steps

For long cycles, each occurrence in one interval $I_k$ is assigned one of the $m_0=t+f$ data of Section 2, distinguishing the two alternatives. Write $\|x\|$ for distance to the nearest integer. By (3), (4), (6), and the equality rules after (7), two indices in $I_k$ using the same datum satisfy
$$
           \left\|(D+Q^{-1}+k+1)(j-j')/u\right\|
                                    \le C_1\epsilon K/u=:\delta .   \tag{8}
$$
For the second alternative use $(k+1)|j-j'|\ll\epsilon K$ from (3). The fixed inverse of $Q$ may be represented by any integer in (8).

Suppose $u>\epsilon K$. Then $g\le b/u\ll L/\epsilon$. The indices using orbit $r$ in each interval form one residue class modulo $g$ by the physical phase update. Use $j_{k,0}+gz$ for $0\le z<N$ in each interval with the **same** $N\gg K/g$. Thus the two rotations
$$
                     z\theta_k,\qquad
            \theta_k=g(D+Q^{-1}+k+1)/u\pmod1,\quad k=1,2
$$
each lie in a union of at most $m_0$ arcs of radius $\delta$. We claim
$$
                        m_0\gg\frac{\min(K,u)}{\epsilon K}.          \tag{9}
$$

If $m_0\ge1/\epsilon$ or $4m_0\delta\ge1$, this already holds. Otherwise $m_0^2=o(N)$ and $m_0^2g/u=o(1)$ since $\epsilon^{-1}=b^{o(1)}$. By using the pair of assigned data at the first $m_0^2+1$ values of $z$, obtain a common $1\le q'\le m_0^2$ with $\|q'\theta_k\|\le\delta$ for both $k$. Write $s_k$ for the signed step of this size. For $0\le l'\le n'=\lfloor(N-1)/q'\rfloor$ the points $l's_k\bmod1$ are in the indicated arcs. Joining successive points along that signed step gives a segment on the circle covered by the same arcs enlarged to radius $2\delta$. Since their total length is below one, this implies
$$
                          n'|s_k|\le4m_0\delta .
$$
But $s_2-s_1\equiv q'g/u\bmod1$ and $q'g/u=o(1)$. Hence
$$
                   8m_0\delta\ge n'q'g/u\gg K/u.
$$
This proves (9), without restricting the multiplicative order of $b$ on the phases. Keeping the same stride $q'$ in the two intervals is essential.

## 4. The density and two consequences

If $\ell\ge b^{3/4}$ and $u>\epsilon K$, use any one fixed orbit. By (5) and (7), $\langle m_0\rangle\ll u/K$. Applying (9) at each failing height gives density $O(\epsilon\max(1,u/K))$. Otherwise select a set of at most $1+O(g/K)$ cyclic orbit indices meeting every string of $|I_1|$ consecutive indices. Each failure needs either a slow loss $\gg K$ on one of these or a fast loss $\gg b$ on its predecessor. The combined density is
$$
                    O((u+\ell/K)/K).
$$
For $u\le\epsilon K$ this is $O(\epsilon)$ since $K\gg b/L^3$. For $\ell<b^{3/4}$ it is $O(b^{-1/4}L^3)$. This proves (1).

The coverage includes every natural test in [SimultaneousCoverage](SimultaneousCoverage.md) at $i\le S$, with its own $J_i=P+H-C-i$. Indeed the last blocks of width $P^2$ have exactly the required coefficients through the terminal block, since $j_*+1<b$, and the preceding jump bound supplies stable entrances. Thus the upper bound $\min_{0\le i\le S}\alpha(E_{C+i})$ of [LeadGraph](LeadGraph.md) holds over this larger range. Moreover [PeriodBound, Section 5](PeriodBound.md) now gives at most $\ell$ first offsets on a nonzero label at $b^k$ from starts below $b^{k-1}$, simultaneously for $0\le e\le k^{1-\sqrt\epsilon}$ at every sufficiently large exponent $k$. In that argument one chooses the two intermediate exponents between $1-\sqrt\epsilon$ and one using $L\epsilon=o(\sqrt\epsilon)$. The zero label contributes one, so the total is at most the odd part of $b-1$.

The unheld comparison also benefits. In [ExactGrid, (3)](ExactGrid.md) the maximum phase fraction has upper mean $O_\eta(\epsilon)$ on each orbit. For $\ell\ge b^{3/4}$ use (2) of SharpPassage to invert on $[\eta,1-\eta]$ in Section 2 there. The inverse is Lipschitz on this range since it meets only finitely many linear pieces. Thus in Section 3 of that note at most $O_\eta(\epsilon K)$ cut indices occur at each fixed $j$. For $\ell<b^{3/4}$ even one first alternative costs $\gg_\eta K$ and a second costs $\gg b$, giving density $O_\eta(u/K)$.

The [integer checks](verify_two_slopes.py) test the two phase identities, the simultaneous rotation estimate and the index ranges. These conclusions allow sparse exceptional sets. They do not guarantee that any particular height prescribed by [PhaseBridge](PhaseBridge.md) is covered.
