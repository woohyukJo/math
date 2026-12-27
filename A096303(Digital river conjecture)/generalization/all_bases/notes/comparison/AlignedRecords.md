# Rigidity near the line at the one-unit coefficient

Use the hypotheses of [LinearDeficits](LinearDeficits.md) at $a=c+1\le C$, where $c$ is the first exact unit coefficient on a minimal rotation orbit $\mathcal P$ on a nonzero stable cycle. Write $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. The comparison is
$$
            x(t+1)=F(x(t))+a-s(t),\qquad
                 x(t)-t+a-1\equiv2^t p\bmod D,\quad p\in\mathcal P . \tag{1}
$$
Use nonnegative trajectories from finite starting clocks and heights. As in [ProjectedRecords](ProjectedRecords.md) a record at a matched cut $(Y,Y)$ is the first hit of position $Y$ by clock $Y$ with its lead and overshoot, or the deficit $Y-1-x(Y)$ on a miss. The tag is $2^Y p$. We use cuts after the initial clock.

Put $L(t)=\log(3+t)$ and
$$
                        R(t)=L(t)^2/\log(2+L(t)).
$$

**Theorem.** If one infinite path has $x(t)=t+o(R(t))$, there is a fixed table $\mathcal E$ with one record per tag in $\mathcal P$. Every such path, from any allowed phase on this orbit, has the specified record at every sufficiently large power of $b$. More generally, given any fixed $0<\theta<1$, the same holds at all sufficiently large $Y$ with
$$
                        \nu_b(Y)\ge\theta\log_b Y.                  \tag{2}
$$
Every sufficiently large signed transfer $G_j$ at coefficient $a$ permutes $\mathcal E$ by the deadline tag rotation $2^{b^j}$. Two such infinite paths with the same normalized phase agree eventually at equal clocks.

The result quantifies the error needed from the initial path. It does not assume that the entire high-record list stabilizes, or that a path approaching slope one without an error bound must have this property. The existence hypothesis is still open in general.

## 1. A finite family of meshes

Take paths on an interval of clocks $[b^N,b^{N+1}]$ or on $[t_0,b^N]$ for some fixed $t_0$. Suppose their absolute errors about the line are uniformly bounded by $H_N=o(N^2/\log N)$. In the first case we need a definition at the left edge, so use the cuts in $(b^N,b^{N+1}]$ and take first hits from the left edge of each mesh cell. In the second case use the cuts in $(0,b^N]$, taking the first hit since $t_0$. In both cases all cuts considered are multiples of $b^j$ with $j\ge\eta N$ for fixed $\eta>0$ and $j\le N$. We may include several paths with different initial phases in $\mathcal P$.

Let $V_j$ be the set of all records at those cuts over the given paths. The following assertions hold simultaneously for $j$ in this range when $N$ is large.
$$
  V_{j+1}\subseteq V_j\subseteq\mathcal H_j,\qquad
              V_{j+1}\subseteq G_j(V_j),\qquad
                       |V_j|=o(N),                                \tag{3}
$$
using $j<N$ for the statements involving $j+1$. Here $\mathcal H_j$ and $G_j$ are the high list and the deterministic signed transfer at order $j$ in ProjectedRecords.

Indeed put $B=b^j$ and take a cut $Y$ in the indicated range. Before its last cell of length $B$ a hit is impossible since $H_N=o(B)$. On that cell take the last nonnegative portion of the excess over $Y-B$ through the hit or deadline. Its entry size is at most $O_b(N+H_N)<j^{12}$ by the starting bound or the size of one jump. For the first cell at the origin use the initial clock if necessary. On all inputs the position and time prefixes add exactly. Thus the record belongs to $\mathcal H_j$ with the same data, and a miss is high. All removed clock prefixes are multiples of $B$, preserving the rotation orbit. This argument also shows that the record at a cut in two meshes is identical.

For $bB\mid Y$ the preceding cut $Y-B$ has order exactly $j$. Its actual record transfers to the one at $Y$ by the signed rule (6) of ProjectedRecords. In detail, put $U=Y-B$ and subtract $U$ from both coordinates. Negative local arguments in $[-B,0)$ have digit sum relative to the prefix equal to $Dj-1-s(-1-z)$ because $b\nmid U/B$. On nonnegative inputs before the next hit the usual digits suffice. The error bound keeps both local coordinates inside the signed chart from the previous hit or miss. Both cuts are available even for the first positive multiple of $bB$ after the left edge. This proves the image inclusion.

The hits come from a fixed finite list by FirstUnitCoefficient, Section 1. Misses at one tag have size at most $H_N$ and by LinearDeficits are separated by at least $\kappa_b j$ at all these orders, since $H_N=o(j^2/\log j)$. Consequently $|V_j|=O_b(1+H_N/j)=o(N)$ uniformly. This proves (3). Only $o(N)$ orders can have a strict inclusion. At any equality $V_j=V_{j+1}$ the partial function $G_j$ restricts to a permutation of $V_j$ by its image inclusion. This counts actual records and does not use a mean estimate over a sparse set of heights.

## 2. One record per tag on the coarser meshes

Fix $0<\theta_0<1$. We claim $V_{\lceil\theta_0 N\rceil}$ has at most one record per tag. If two such distinct records exist along a sequence, [SimultaneousRelease](SimultaneousRelease.md) with $\gamma=\theta_0/2$ gives a subsequence and at least $\delta N$ orders $j\in[\eta N,\gamma N]$ with agreement early in their transfers. Choose a smaller fixed $\eta$ in (3) if necessary. The records are present throughout this range by nesting. Some such $j$ has $V_j=V_{j+1}$ since there are only $o(N)$ changes. A permutation cannot identify the two records, a contradiction.

For a nonempty family they give **exactly** one record per tag: consecutive cuts of the coarser mesh advance by $2^{b^{\lceil\theta_0 N\rceil}}$ and more than $|\mathcal P|$ such cuts occur. This proves a finite assertion as well. On a single interval with the indicated error, even when the paths vary with $N$, the records at all these cuts are determined by their tags. No independence from $N$ has yet been asserted in that case.

## 3. Stabilization for an infinite path

Take any one infinite path with the stated error. Its maximum error on $[t_0,b^N]$ is $o(N^2/\log N)$, by using the eventual bound on the tail and absorbing the fixed initial part. With $\theta_0=1/3$, Section 2 gives a full table at this $N$. The tables for $N$ and $N+1$ agree: the cuts at multiples of $b^{\lceil(N+1)/3\rceil}$ through $b^N$ provide every tag in both. Thus one fixed $\mathcal E$ works eventually. To obtain (2) use $\theta_0<\min(1/3,\theta/2)$ and $N=\lceil\log_b Y\rceil$. The meshes for $1/3$ and for $\theta_0$ agree on a full set of tags in their overlap. The same argument with two paths considered together gives the identical table for both. A common normalized phase then gives identical first hits or identical missed positions at the same large power, proving eventual agreement.

For any sufficiently large $j$ use the cuts $Y=v b^j$, $1\le v\le |\mathcal P|+1<b$, on the infinite path. These give every incoming tag and its successor, with each intermediate pivot of exact order $j$. Thus $G_j$ permutes the fixed table for **every** sufficiently large $j$. Also the actual signed transition for each such tag stays within $o(j^2/\log j)$ of the local line up to the next record, because it is a translated segment of this path. If the original path has an $O_b(L(t))$ error the transition bound is $O_b(j)$ instead.

In particular any ordinary comparison giving a listed record at a sufficiently large power extends with the same error type. Indeed concatenate the transitions at mesh $b^j$ through the next larger power, then repeat. At a higher-order cut start the new transfer at the actual hit time or the missed position, using its new order. The signed negative part is then an ordinary global position because the pivot is positive and the error is much smaller than the mesh. The digit identities of Section 1 hold up to each next hit, and the finite initial segment is immaterial. This proves the theorem. $\square$

See [TrackedLaunches](TrackedLaunches.md) for success on ordinary starting intervals under a slightly smaller error hypothesis. The [finite checks](verify_aligned_records.py) test projection, nested cut sets, and transfer bijectivity at equal consecutive sets.
