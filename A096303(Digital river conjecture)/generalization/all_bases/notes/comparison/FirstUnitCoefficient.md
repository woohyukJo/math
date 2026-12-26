# The first coefficient admitting an exact path of unit speed

Use the notation of [RaisedCoefficient](../rivers/RaisedCoefficient.md) for a sufficiently large radix $b$, $D=b-1$, the stable lift of a nonzero negative cycle, and the coefficients
$$
                 a_0\le C,\qquad \Delta=C-a_0 .
$$
Here $a_0$ is the ordered upper threshold on that entire lift, modulo $D$. Fix **one orbit** $\mathcal P$ under multiplication by $2^{b^n}$ for all sufficiently large $n$. These orbits stabilize because the cyclic subgroups decrease as $n$ increases. The exact comparison on this set, at an integer $c$, is
$$
 x(t+1)=F(x(t))+c-s(t),\qquad x(t)-t+c-1\equiv2^t p\pmod D,\quad
 p\in\mathcal P, \quad F(x)=x+s_b(x). \tag{1}
$$
Use nonnegative inputs and stop at a negative output. We put $s=s_b$.

**Theorem.** There is a least integer $c_{\mathcal P}$ at which an infinite exact path of (1) from a finite starting clock and height has $x(t)/t\to1$. It satisfies
$$
                       a_0\le c_{\mathcal P}\le C .
$$
At this coefficient there is one eventual terminal record of [StableRecords](StableRecords.md), at speed one, for **every** tag in $\mathcal P$. Every such record continues indefinitely, with $x(t)=t+O_b((1+\log(2+t))^3)$ beyond its first cut. The conclusion requires no early exit assumption, even if $c_{\mathcal P}$ exceeds the ordered upper threshold on the set. It does not assert that every start is successful.

Write $B=b^n$. From any clock in $[0,bB]$ and height at most $n^{12}$ at $c=c_{\mathcal P}$, a path nonnegative through $dB$, $2\le d\le b$, has one of two outcomes.
$$
 \begin{array}{ll}
 \text{Small:}&x(dB)\le (1+3\Delta)B+O_b(n),\\
 \text{Continuing:}&x(dB)=dB+O_b(n)\text{ on an infinite path of unit speed.}
 \end{array} \tag{2}
$$
Here and below, an assertion at a clock requires that the path has begun by then. At any $a_0\le c<c_{\mathcal P}$ only the small bound is needed. All assertions at scale $n$ are for sufficiently large $n$ at the given $b$.

## 1. The upper estimates throughout the interval

Take the allowance $J_b$ from [PhaseBridgeSubdivisions](../rivers/PhaseBridgeSubdivisions.md). In fact
$$
             3\Delta+10\le J_b,\qquad J_b<b/10 \tag{3}
$$
eventually by the estimates there and in RaisedCoefficient. Use its explicit choice of $J_b$.

At every $a_0\le c\le C$, on a cell $[0,B]$ an exact portion of (1) from any clock with height at most $J_bB/b$ has peak at most $B+O_b(n)$. Indeed it cannot reach $B$ by clock $(\Delta+5)B/b$ by PhaseBridgeSubdivisions. On each later cell with prefix $i\ge\Delta+5$, the excess over $B$ has ordered upper coefficient at most $C+1-i<a_0$. Its crossings have size $O_b(n)$ and there are only $b$ cells at fixed $b$. This also proves the assertion for partial paths. For the residue of the upper inequality use the actual coefficient $c+1-i$ after prefix subtraction, retaining the associated phase. The upper estimates on the full stable cycle suffice throughout.

From a polynomial initial height the lead and overshoot of every first hit of $B$ by $B$ are bounded independently of $n$. The nested proof of [PhaseBridgeSeveral, Section 2](../rivers/PhaseBridgeSeveral.md) uses just the preceding upper estimates after each translation. In particular the path is at most $iB+B+O_b(n)$ on the $i$-th successive cell of length $B$ through $bB$. For each $i\ge1$ the nonnegative excess above $iB$ enters at height $O_b(n)$. The proof with the smaller cells is unchanged. While below the next pivot the translated excess uses exact updates. Lead zero is excluded by [PhaseBridgeEntry, Section 2](../rivers/PhaseBridgeEntry.md), since $c\le C\le1+b/5$. We also have the upper bound of [LogarithmicError, Section 1](LogarithmicError.md) at speed one, with $\beta=(\Delta+5)/b$ and one prefix digit, whether or not that speed is attained.

## 2. A weaker late-entry estimate suffices for stabilization

Consider the following property at $c$, with $l_c=3(c-a_0)$. For every fixed $K>0$, from a height at most $Kn$ at clock $t_0\ge n^2 K'$ in $[0,bB]$ the peak through $bB$ is at most
$$
                              l_c B+O_b(n). \tag{4}
$$
The constant $K'$ can depend on $K$ and the fixed data. A path need only be followed up to the stated time or a negative output. At $a_0$ this holds by the quadratic late bound in [GrowthEquivalence](GrowthEquivalence.md), since even the ordered upper rule has a linear peak in the entry height.

**Suppose (4) holds.** Use the lists $\mathcal D_n(c)$ of StableRecords with $V=1$, the current $\mathcal P$, entry height $n^{12}$ and miss allowance $n^5$. The list stabilizes to a finite set $\mathcal D(c)$ and admits the same permutations and infinite continuations. Here we check carefully the change from the critical case.

In the step from $n+1$ to $n$, remove the last matching prefixes at the cut $U=(b-1)B$ in both coordinates. If there was no hit by $U$ and the gap there is at least $n^4$, every crossing in the last cell from below has a local delay $\gg_b n^3$ and fresh height $O_b(n)$. A start after $U$ satisfies the same delay for the crossing. On a nonnegative portion of the excess over $U$ the updates are **exact** at $c$ up to the first attainment of $B$ in these coordinates. Apply (4) at exponent $n-1$, including any last partial portion. The bound is
$$
                           l_c B/b+O_b(n)<B/2 .
$$
This contradicts even the terminal allowance $(n+1)^5$. Thus the preceding record exists and any preceding miss has deficit below $n^4$. For the preceding record and the last cell itself the entry bounds needed for projection follow from Section 1. All time shifts are multiples of $B$ and preserve $\mathcal P$.

The signed transfer from the preceding record is exactly [StableRecords, (5)](StableRecords.md), at $v=0$ and coefficient $c$. Its range check uses only the reverse estimate, which holds for each fixed coefficient. Consequently the cardinalities decrease and stabilize. Every record must then occur as a predecessor, so the smaller deficit bound holds on the entire list. Projecting the last cell gives inclusion and hence equality of the lists. The same proof as there gives indefinite continuation. The permutations admit no two records with the same tag by the two collisions of [RecurringPassages, Section 3](../rivers/RecurringPassages.md). A nonempty tag set must be $\mathcal P$ since it is invariant under a permutation $2^{b^n}$ that acts transitively on $\mathcal P$.

For the error on a continuation, the upper proof of StableRecords uses the logarithmic bound in Section 1. For the lower proof, on the transfer of order $k$ take a sufficiently large fixed $C_1$ and a power $S$ between $C_1 k^3$ and $b C_1 k^3$ and use cells of length $S$. Before the end of a transfer the step sizes are $O_b(k)$ in its signed coordinates. A gap of $S/2$ or more at any input below the current left position pivot therefore delays every subsequent crossing in that cell by $\gg_b k^2$ steps relative to the cell origin, with initial excess $O_b(k)$. To apply (4) on the much shorter cell we use the strengthened delay form established in Section 3 below: from a height $H$ and clock at least $K_0(1+H)^2$ the bound on a cell of length $S$ is $l_c S/b+O_b(1+H)$. The bound is below $S/2$, restoring the gap at the next cell and contradicting the required record. This proves the asserted cubic error once the strengthened form is available. Stabilization and continuation themselves have not used that error estimate.

## 3. Passing a coefficient with an empty list

Here is the induction establishing (4). At each coefficient reached, use the stronger assertion that for every sufficiently large $B=b^n$, an entry of height at most $H$ at clock at least $K_0(1+H)^2$ has
$$
                     \text{peak through }bB\ \le\ l_c B+O_b(1+H). \tag{5}
$$
The assertion at $a_0$ is again the quadratic late estimate. At $c>a_0$ the proof below even allows a sufficiently large constant times $1+H$ as the delay. All constants may depend on $b,c$.

Assume (5) holds at $c$ and $\mathcal D(c)$ is empty. We claim that a start at any clock in $[0,bB]$ of height at most $J_b B/b$ gives
$$
                     \text{peak through }bB\ \le\ (2+l_c) B+O_b(n). \tag{6}
$$

On $[0,B]$ use Section 1. On $[B,2B]$, while above $B$ and below $2B$, the excess is an exact comparison at $c$ after subtracting $B$ from each coordinate. The initial excess at $B$ is at most $O_b(n)$, and every fresh entry from below is of that size. Emptiness of $\mathcal D_n(c)$ excludes a hit of $2B$ by $2B$ and even a miss of size at most $n^5$ there. If the path is not yet present its later entry is small by assumption. Thus in the remaining clocks any crossing of $2B$ is at height $O_b(n)$ and delayed by $\gg_b n^4$ on the clock from $2B$. Before the first hit of $bB$ the excess on $[2B,bB)$ is exact at $c$, because
$$
                  s(2B+u)=2+s(u)\quad(0\le u<(b-2)B)
$$
for the clock and the position. Property (5) gives peak $l_cB+O_b(n)$ on each such portion. Since $2+l_c<b$ this precludes a hit of $bB$ and proves (6).

Now take coefficient $c+1$. Start with $x(t_0)\le H$ at a clock $t_0\ge K_1(1+H)$ with $K_1$ sufficiently large. Choose $T=b^j$ with $T\le t_0<bT$. Then $T$ is above the cutoff in (6) and $H\le J_b T/b$. On $[T,bT)$ subtract $T$ from the clock alone. This gives **exactly** coefficient $c$, since $s(T+u)=1+s(u)$ for $0\le u<(b-1)T$. The normalized phase changes by the allowed rotation $2^T$ since $T\equiv1\bmod D$. Hence (6) gives peak
$$
                          (2+l_c)T+O_b(j) \le J_b T .
$$
This is an admissible start for the same argument at $bT$. Repeat up to the desired horizon $bB$. If $t_0=bB$ there is no step. Otherwise $T\le B$, and by (6) the peak is at most $(2+l_c)B+O_b(n)$. The last expression is at most $(3+l_c)B=l_{c+1}B$ for large $B$, proving (5) at $c+1$. This is the reason for allowing three units per coefficient in the estimates.

## 4. The first nonempty list

Start at $a_0$ and repeat Sections 2–3 while the list is empty. We must stop by $C$. Indeed at that coefficient [RaisedCoefficient, Section 2](../rivers/RaisedCoefficient.md) gives hits from a fixed sufficiently large height at clock zero in every prescribed phase. At the first nonempty list, Section 2 constructs an infinite path of unit speed. At every smaller coefficient from $a_0$ on the list is empty. For a path from any fixed starting clock and height, (6) at those coefficients excludes unit speed since $(2+l_c)/b<1$. Below $a_0$ even the upper comparison has bounded peak from any fixed floor. This proves minimality. In particular the proof makes no monotonicity assertion for exact paths as the coefficient increases.

Finally at any reached coefficient take a path from the polynomial floor in the theorem. If its first cut $(B,B)$ has a record, Section 2 gives indefinite continuation with a record at $(dB,dB)$. Its state there is $dB+O_b(n)$ since there are only boundedly many steps after an early record and every miss is bounded. Otherwise on $[B,dB]$ a nonnegative excess above $B$ is delayed by the original gap $>n^5$ or a late initial start. It has coefficient $c$ exactly while the state is below $bB$. Apply (5) from its $O_b(n)$ entry to obtain peak at most $(1+l_c)B+O_b(n)$ in the original coordinates, again excluding a hit of $bB$. This proves (2). $\square$

## 5. What is still required for the physical paths

In block 3 of RaisedCoefficient choose $\mathcal P$ to be the stable rotation orbit after the first repetition. If that repetition is at or after
$$
                          qQ,\qquad q=3+C-c_{\mathcal P},
$$
and there is no further repetition, subtract $qQ$ from the clock. The last nonnegative portion has exact coefficient $c_{\mathcal P}$ and starts at height $O_b(h)$. With $B=Q=b^{h-1}$ and $d=b-q$ formula (2) gives one of the two admissible ends in (5) of RaisedCoefficient, since $1+3\Delta<J_b$ and $q<M$ there. A negative arrival needs no further argument. Thus the only first repetitions still in question satisfy
$$
                         3Q<i<(3+C-c_{\mathcal P})Q . \tag{7}
$$
For earlier repetitions in this interval the height at $qQ$ can be much larger than the polynomial floor. If it is at most $(h-1)^{12}$, or if a fresh nonnegative portion begins later, (2) also suffices. This leaves the case of a large nonnegative input at clock zero of the translated comparison. The theorem gives a single record per tag for the continuing paths. It has not shown that all those large inputs must use these records.

The [integer checks](verify_first_unit.py) illustrate the propagation of an empty list, exact time translation and the powers of the rotation. They do not certify an asymptotic threshold.
