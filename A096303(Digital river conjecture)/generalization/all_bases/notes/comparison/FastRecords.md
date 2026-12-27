# The first exact coefficient for speed $b$

Keep $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, the nonzero minimal rotation orbit $\mathcal P_r$ of size $u$ and the finite bound $f=f_r$ of [FastBracket](FastBracket.md). For the ordinary comparison
$$
                x'=F(x)+a-s(t),\qquad x-t+a-1\equiv 2^t p\bmod D,
                          \qquad p\in\mathcal P_r                    \tag{1}
$$
stop at a negative output. The entry clock can be arbitrary. Write $T=b^n$ and $B=bT$. The cutoff on $n$ is at each fixed sufficiently large base. Below, a term $o_b(1)$ in a bound on a normalized peak tends to zero as $b$ grows after taking the upper limit in $n$.

**Theorem.** The first coefficient $g_r$ admitting an infinite exact path from a finite input and clock with $x(t)/t\to b$ satisfies
$$
                            f_r\le g_r\le f_r+2 .                   \tag{2}
$$
There is a finite stable list of records at $a=g_r$ at the cuts $(T,B)$. It covers **every** deadline tag in $\mathcal P_r$, with at most four records per tag. It consists of the eventual records from all heights at most $n^{12}$ at any entry clock in $[0,T]$, retaining
$$
 \begin{array}{ll}
    (\tau,w): &\text{first hit of } B \text{ at clock }T-\tau
                                      \text{ with position }B+w,\\
    [e]: &\text{no hit and }x(T)=B-1-e,\qquad 0\le e\le n^5 .
 \end{array}                                                       \tag{3}
$$
A zero lead is permitted. Every path supplying a record at sufficiently large order continues indefinitely at speed $b$. For a tag which has a miss, **every sufficiently large ordinary input** at clock zero or one in that phase progression continues indefinitely at speed $b$.

The complementary assertion is uniform. From any height at most $n^{12}$ at any clock up to $bT$, for $2\le j\le b$, if the path is present through $jT$, then at $g_r$ either
$$
               x(jT)=jB+O_b(n),\quad\text{from a continuing record,}
             \qquad\text{or}\qquad x(jT)\le o_b(1)bB .              \tag{4}
$$
For $a<g_r$ only the small bound is needed. The estimate is useful when $j$ has order $b$. An ordinary path at $g_r$ of speed $b$ cannot at a sufficiently large power $T$ have $x(T)\le B-B/b$; this last exclusion is uniform over those paths already present at $T$.

## 1. Small growth after a delayed entry

We use the following two properties at an integer $a$.

* A late exact entry of height at most $H$ at clock $t_0\ge C_b(1+H)$ has peak at most $\rho_b bB$ through $bT$, where $\rho_b=o_b(1)$.
* An exact entry of height at most $\theta B$, $\theta=1/20$, at any clock has peak at most $\rho_b bB$ through $bT$.

The constants are uniform over the finitely many orbits at each fixed base, enlarging $\rho_b$ by $O(1/b)$ a bounded number of times below. We can always require $\rho_b<\theta/2$ for large bases. We prove the first property at $f$, and pass to the next integer whenever the list is empty.

Indeed the **second** property holds at $f-1$ even for ordered upper portions. This is the second inductive assertion in FastBracket, Section 2, applied with an arbitrarily small fixed margin. For every lower coefficient the small peak bound from a polynomial floor follows from the same estimates and the fixed-margin bound there. To pass from the second property at $a-1$ to the first at $a$, choose a power $V\le t_0<bV$. If no inputs remain only the entry needs to be bounded. Otherwise $V\le T$. On $[V,bV)$ subtract $V$ from the clock, preserving the orbit and lowering the coefficient by one. The entry fits $\theta bV$ and $V$ is large enough if $C_b$ was chosen sufficiently large. Thus the peak fits $\rho_b b^2V$ and is admissible as the next entry at $bV$. Repetition on successive powers proves the assertion. One can increase $\rho_b$ by $1/b$ to include a start at the terminal clock. This implication only needs exact comparisons in the second property.

Throughout the three coefficients $f,f+1,f+2$ the upper cell estimates of FastBracket, (5), and the bounded-lead projection of [FiniteSpeedB](FiniteSpeedB.md) are available. Indeed $a/b=\Xi+o(1)$, so $-0.01b<a<0.56b$ for large bases. On later matched cells $[iT,(i+1)T]$ remove the time prefix $iT$ and position prefix $iB$ on any nonnegative excess. Crossing heights are $O_b(n)$ up to the next pivot, and the excess inherited from the preceding cell is at most $2b$ by (5). The upper inequality suffices for the cell cap. Whenever we need **equality** on such a translated portion we use only inputs below the next pivot, or a longer range on which the prefixes add exactly.

## 2. Stabilization at an integer with the first property

Use the lists (3). The proof is given to specify why a small relative peak from late entries suffices. At scale $n+1$, remove the last matched prefixes $(b-1)T,(b-1)B$. The cut at these prefixes has a preceding record of order $n$. Indeed if there is no hit there and the deficit is at least $n^4$, then every nonnegative crossing above the position prefix in the last cell comes at delay $\gg_b n^3$ with fresh height $O_b(n)$. The same is true for an original entry in the last cell. In the local clock through $T$ the first property applied at order $n-1$ gives peak at most $\rho_b B$. This uses the exact rule before a proposed hit, and contradicts even a miss allowed at order $n+1$. The preceding hit or miss, with deficit less than $n^4$ for a miss, projects to the preceding cell by the upper bounds of Section 1.

The transfer from this predecessor to the last record is deterministic. With clock and position measured from the preceding cut it is
$$
          z'=z+\sigma_{n+1}(z)+a-\sigma_n(i),\qquad
           \sigma_j(x)=s(x\bmod b^j)+\lfloor x/b^j\rfloor .          \tag{5}
$$
It begins at $i=-\tau,z=w$ or $i=0,z=-1-e$. The signed ranges are valid by the same proof as [StableRecords, Section 3](StableRecords.md) at speed $b$: the complement below $bB$ has decreasing upper coefficient $-a-D$ and initial floor at most $B+O_b(n^4)$. By [AnyStride](AnyStride.md) its peak is at most $B+o_n(B)$ at this fixed base. This keeps the local position above $-B$. The bounded lead takes care of the negative clock digits.

The cardinalities are nonincreasing, hence stabilize. At that point every predecessor must occur, so every miss satisfies the stronger bound $e<n^4$. Projecting the terminal record onto its last cell now gives actual inclusion since $(n+1)^4<n^5$. Therefore all lists from some point on agree, and the transfer at **every** such order is a permutation of the list. The tags are determined by the records as $2^\tau(\tau+w+a-1)$ and $a-2-e$ modulo $D$. The transfer advances tags by $\sigma^T$ where $\sigma$ denotes doubling. Thus a nonempty list has every tag.

There is at most one miss of a given tag. From $[e]$ the input at clock one is $D(n+1)+a-2-F(e)$. For two same-tag misses these values differ by a fixed multiple of $D$. If distinct, put $z$ equal to the absolute difference and $k=(z+1+s(z-1))/D$. Choose arbitrarily large $n$ making the smaller value $V b^{k+1}+b^k-z$ by choosing $V$ in the required class modulo $D$. The two values have equal images under $F$ by the digit complement formula, contrary to a permutation. Equality at clock one would itself contradict the permutation. There is at most one positive-lead hit per tag by the two collisions in [SpeedBRecords, Section 4](SpeedBRecords.md). These use only (5) with the coefficient fixed, stable residues, positive leads and permutations at all sufficiently large orders. Finally a lead-zero hit has $0\le w\le D+a-1<2D$ by the final input bound. Thus its tag leaves at most two possibilities. This proves the assertion of four, without requiring uniqueness across the types.

## 3. Continuation and passage to the next integer

A stabilized record continues to the successive aligned cuts by (5), using higher orders at higher carries as in [StableRecords, Section 4](StableRecords.md). A miss gives the true position at the cut and an early record is continued from the hit itself. The signed lower bound keeps the true position nonnegative. At a deadline with a record the position differs from its target by $O_b(n)$ because the earlier steps after a hit are bounded in number and have size $O_b(n)$.

Here is a direct check of speed during a transfer of order $n$. At local clock zero the signed position is $O_b(n)$ and fresh crossings have the same bound. Choose a power $S$ with $n^3\le S<bn^3$. On cells of time $S$ and space $bS$ inside the transfer, the excess over the current position pivot starts at $O_b(n)$ or less, or is absent. At later cells this follows from (5) of FastBracket used at the smaller exponent $\log_b S$, since the end excess there is at most $2b$. A crossing from below starts at $O_b(n)$, within the allowed fraction of $bS$. These applications use the true ordinary coordinates above the pivot, with matched prefix subtraction. The peak bound gives lag above the line at most $O_b(S)$.

If at any one of these cuts the state is below its pivot by at least $bS/2$, each later crossing above this pivot in that cell is delayed by $\gg_b S/n$ clocks, with entry $O_b(n)$. Up to the next target the local comparison is exact, so the first property at the smaller order bounds the excess by $\rho_b bS$. Thus the gap persists at the next cut and precludes even the last record by iteration. This also works up to a putative hit before the final deadline. Therefore such a gap does not occur.

In fact it suffices to have an $o_n(B)$ error throughout the transfer. From a cut already known to have gap less than $bS/2$, a drop during $S$ clocks costs at most $O_b(nS)$ by the original digit bound on the entire transfer. This is $o_n(B)$. The same crude gain bound gives $o_n(B)$ on the upper side. Thus the speed tends to $b$, since the absolute time of the transfer is at least $T-O_b(1)$. No reverse comparison for a partial short cell is needed.

If no record exists at this coefficient, take an entry at most $\theta B$ in $[0,bT]$. The first cell is covered by the cap. In the second, every nonnegative excess over $B$ starts at $O_b(n)$ or less. The empty list excludes a hit or a near miss at $2B$ by $2T$. After $2T$ all crossings of $2B$ are delayed as in Section 2. On the excess above $2B$ until any proposed hit of $bB$, remove $2B$ and $2T$ in the coordinates. Both prefixes add exactly on the remaining inputs since the leading digits stay below $b$. Thus the peak is at most $2B+\rho_b bB$, precluding a hit and proving the second property with an increase of $2/b$ in $\rho_b$. This permits the next coefficient in Section 1.

At $f+2$ an ordinary witness of [FastTracking](FastTracking.md) has a record by (2) there, since its initial floor and allowed terminal error are fixed after choosing the base. So the first nonempty stabilized list is found no later. At smaller coefficients the above peak bounds exclude any fixed exact path of speed $b$. This proves (2). At the first nonempty coefficient, for a polynomial initial entry, failure to have a record at $(T,B)$ gives delayed crossings above $B$, with peak through $bT$ at most $B+\rho_b bB$ by the first property. This proves (4), using the continuation for the other case. Similarly a fixed fractional gap at $(T,B)$ on any ordinary path already present there gives the same bound through $bT$. In particular the fraction $1/b$ works after the height limit at fixed base. This reinstates a gap of at least half at the next power and hence excludes speed $b$.

## 4. Every large launch on a miss tag

Write $a=g_r$. At the clock after a stabilized miss in (5) the state is
$$
                           D(n+1)+a-2-F(e).
$$
It has phase parameter given by the old tag. We verify that it supplies a successful ordinary start at clock one. Protect the nonnegative inputs through clock $C n$ with any fixed $C$. Use a power $V=b^j$ above $2(C+D+10)n$ and at most $b$ times that number. Until reaching $V$ or leaving below zero, the complement below $V$ has decreasing rule with coefficient $-a$ and clock $V-1-i$. From its initial floor its increase is $o_n(n)$ by AnyStride. This excludes a loss of sign. After any hit of $V$, a fresh fall has deficit $O_b(\log V)$ through the indicated clocks and the same reverse argument excludes a deeper fall.

Choose $C$ above the late threshold of Section 1 for all fresh crossings in this transfer, whose heights are $O_b(n)$ by the signed digits. If a negative output occurs later, no subsequent positive portion can have the next record, by the first property applied through local clock $T$. This would contradict the permutation. Hence the path is ordinary up to that record and continues indefinitely at the prescribed speed by Section 3. The clock-one heights as $n$ increases fill an entire tail of the required progression of step $D$. Every sufficiently large clock-zero input of the correct phase has first output in this progression. $\square$

[FastOneUnit](FastOneUnit.md) gives a complementary conclusion when there is a hit. The [checks](verify_fast_records.py) include the tag calculation, the signed charts and the delayed cell sizes.
