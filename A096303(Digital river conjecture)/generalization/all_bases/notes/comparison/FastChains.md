# Fast transfer graphs at fixed bases

**Status.** Hand proof candidate. The comparison result gives a positive lower density of usable orders on **each** rotation orbit under a coefficient inequality. It applies at every fixed $b\ge128$ satisfying that inequality. We include its consequence for a label with an early table, distinguishing density of coverage from the unequal-time merger of that table.

Use [WideFast](WideFast.md) on a single minimal rotation orbit of a nonzero stable cycle. Put $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$, $S=b^n$, $B=bS$, $\theta=7/8$. Let $c$ be its exact finite-peak threshold and $g$ its first line coefficient at speed $b$. Assume $g-c\le0.68 b$. Write $m_0$ for the number of stabilized records at $g$ over the **whole orbit**. We have $m_0\le D/2$ by WideFast, Section 2.

## 1. An interval of intermediate outcomes to exclude

Use the exact rule
$$
    X(t+1)=F(X(t))+g+1-s(t),\qquad X(t)-t+g\equiv2^t p\bmod D,
$$
with parameter in the orbit and nonnegative portions. Put
$$
              K_0=\lceil 23b/40\rceil-5 .
$$
Note $K_0>D/2$. For every integer $1\le K\le K_0$, the set of orders $n$ for which there is any one of the following outcomes has upper natural density at most $m_0/K$:

* For some $4\le d\le b$, start at an arbitrary clock in $[0,dS]$ with height at most $B/20$.
* Remain below $dB$ through the deadline, and have
$$
             (K+4+0.30 b)B<X(dS)\le(d-2)B .                      \tag{1}
$$

In particular at $K=K_0$ the upper density is strictly below one. The interval in (1) then starts strictly below $7bB/8$. The order threshold, and the rate of convergence to the bound on upper density, can depend on the fixed base. Neither depends on selecting entrances.

## 2. Records at the next coefficient

At coefficient $g+1$ form the finite list $\mathcal H_n$ of records from any entry of height at most $n^{12}$ in $[0,S]$. Use first hits of $B$ by $S$ and misses whose terminal position is at least $\theta B$. A hit records its lead and overshoot, and a miss its deficit $B-1-X(S)$. The phases are determined by these integers. All hit pairs are uniformly bounded. Indeed [FastBand, Section 3](FastBand.md) applies since $g+1\le\lceil b/2\rceil+9\le\lfloor39b/50\rfloor+1$.

On a longer word of length at most $bS$ from height at most $B/20$ call cut $j$ high if $jB$ has been hit by clock $jS$ or, without such a hit, if the position at the cut is at least $(j-1+\theta)B$. Count a cut before entry as low. At every high cut with $j\ge2$ the record belongs to $\mathcal H_n$ on subtracting the preceding matched prefixes. For this, up to $S$ from the initial allowance the peak is at most $B+O_b(n)$. In the proof of [FastDelay, Section 2](FastDelay.md) use $d_0=g+1-c+2$. The first mass test still has strict slack since
$$
              1.042(0.05+0.68+5/128)<1 .
$$
Matched cells then have the same cap. Inherited or fresh excesses at entry over the preceding pivot from the second cell onwards are $O_b(n)$. This proves the projection, including a first hit in the last cell.

Consecutive high cuts are related by one partial function $G_n$ on $\mathcal H_n$ as in [FastPulse](../rivers/FastPulse.md). Use the signed transfer in [SupportedRecords, (8)](SupportedRecords.md) with state order $n+1$, clock order $n$ and coefficient $g+1$. It starts from a given record, goes to the next hit or deadline, and takes that new record if it fits the chart and the list. An actual high cut immediately followed by a low one has no image.

For clarity, the position after a high cut stays above the preceding pivot through this transfer. At the cut it is at least $\theta B$ above it up to $O_b(n)$ from a bounded early hit. Before any first proposed drop, complementation below $bB$ and of the clock below $bS$ gives a decreasing-clock comparison at the fixed coefficient $-D-g-1$. Its floor increases by $o(B)$ by [AnyStride](AnyStride.md). The signed formulas are valid on negative inputs and on the bounded pre-deadline part of an early hit. The next level could not have been attained before this transfer by the preceding caps. In particular one record cannot have both a high and a low successor on these words.

## 3. The cost of a low cut

Suppose the cut at $lS$ is low with $d-l\ge4$. Subtract $lS$ in time and $(l-1)B$ in position, taking the last nonnegative excess. Its entry is within $\theta B$, or a fresh crossing of height $O_b(n)$, or a later original entry. The new coefficient is $g$. Until a proposed hit of $dB$ all prefixes add exactly. Apply WideFast, (1), through the translated deadline, including also a first proposed hit before the deadline. More explicitly, if such a hit is proposed, continue the ordinary translated comparison as needed when applying the upper caps. A later stop cannot undo the upper bound through the preceding hit: the first three cells have their caps, and after them either the crossing of the third pivot is delayed or the signed permutations give the continuing records. Neither possibility allows the larger target $(d-l+1)B$.

Thus either the final height is at most
$$
                            (l+2+0.30 b)B ,                         \tag{2}
$$
or there is a continuing record at position $(d-1)B$ with deadline $dS$. A negative final excess already gives (2). The second possibility supplies at most $m_0$ distinct heights for fixed $d,n$. An early hit of $(d-1)B$ gives a prescribed state at a bounded number of clocks before $dS$, and continuation to that time is deterministic. A bounded miss gives the state directly. Both statements are independent of $l$.

Set
$$
               N_n=|\mathcal H_n|,\qquad
              Z_n(K)=N_n-|\operatorname{im}G_n^K| .
$$
We claim
$$
        N_{n+1}\le N_n-Z_n(K)+m_0,\qquad
        \limsup_{M\to\infty}\frac1M\sum_{n\le M}Z_n(K)\le m_0.        \tag{3}
$$
For a witness of a record at order $n+1$ use $d=b$. If any cut $2\le l\le K+2$ is low, (2) is less than $\theta bB$ and only the continuing outcome is possible. It gives at most $m_0$ records in all. These are misses at the full target, by the peak bound just proved. Otherwise the first $K+1$ tested cuts are high, so the record at $K+2$ belongs to $\operatorname{im}G_n^K$ and determines the rest of the trajectory. The a priori caps also exclude a hit of the whole target before this cut. This proves the first inequality. Sum and use nonnegativity of $N_{M+1}$ for the second.

A path as in (1) has high cuts two through $K+2$, since (2) contradicts its lower bound and the continuing outcome contradicts its upper bound. Here $d-l\ge4$ follows already from (1). It has a later low cut by $d-1$ by retention from any high cut there. The component of the last high record before this first low cut terminates and contains a chain of at least $K$ edges. On a longest chain to the terminal vertex the first $K$ vertices are outside $\operatorname{im}G_n^K$. Indeed no longer backward path is possible to any of those vertices. Hence $Z_n(K)\ge K$. Now (3) proves Section 1.

More generally if $Z_n(K)<K$, every record in the $K$th image belongs to a cycle. Otherwise a longest transient gives the same $K$ missing vertices, including when it feeds a cycle. This observation applies at a positive lower density of orders for $K=K_0$.

## 4. A use in the full meeting problem

Use the hypotheses of [BothSpeeds](../rivers/BothSpeeds.md), including any needed exclusion of its residual event on the relevant heights. Consider an unaccounted entrance in a physical block $j$ with post-hold orbit $i$, and take $J_i=g_{i-1}-c_i-2$ as there. We use the following extra lower hypothesis on the **pre-hold orbit**. At coefficient $g_{i-1}+1$, any nonnegative entry at clock zero below the target $(b-J_i-1)Q$ attains that target by its deadline at speed $b$ or one clock later, without preceding sign loss. This is automatic for $g_{i-1}+1\ge\lfloor b/2\rfloor+3$ by [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md). The conclusion below can use any $K$ with
$$
                       1\le K\le K_0,\qquad
                         K+6.05\le0.70 b-J_i .                    \tag{4}
$$

In the notation of BothSpeeds the fast clock-zero position at $k=0$ is less than $Q$. Indeed if at least $Q$, removing one more $Q$ in position yields precisely the lower test just stated, contradicting absence of a hold before the observation at time $Q$. On the last nonnegative excess over $Q$ until that observation, the same removal gives coefficient $g_{i-1}+1$, this time from entry $O_b(h)$ at an arbitrary clock. By Section 3 of WideFast the observed value belongs to
$$
                 \big((b-J_i-2.05)Q,\ (b-J_i-1)Q\big) .
$$
Apply (1) with $B=Q$, $S=Q/b$, $d=b$, $n=h-2$, on that orbit. The original depth is below $P=bQ$, so the required upper restriction on the path holds. This forces the loss $Z_{h-2}(K)\ge K$.

For example take $N=1$ in LaunchRectangles and $\Delta=1$. Sum the bounds $m_0/K$ over the possible pre-hold orbits, with their own $K$ satisfying (4) and the additional lower test. If the sum is below one, the common early table covers all entrances at a positive lower density of heights. This concerns entry to the table and requires the stated hypotheses. The known construction to merge the table works on prescribed progressions and on certain special intervals. Positive lower density alone does not show that one of its heights has coverage. $\square$

The [checks](verify_wide_fast.py) include the endpoint arithmetic and the graph counting argument on finite partial maps.
