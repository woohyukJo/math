# Simultaneous intervals of successful fast launches

Use [FastTransfer](FastTransfer.md) at a sufficiently large base $b$ on a nonzero stable cycle of length $\ell=Gu\ge b^{3/4}$, $G\mid b^\infty$, $(u,b)=1$. Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $\sigma$ for doubling and $\mathcal P_i$ for the orbits under $\sigma^G$ with $\sigma\mathcal P_i=\mathcal P_{i+1}$. For each orbit take its $g_i$, $\mathcal S_n$ and $\mathcal E$ from FastTransfer, always at the first exact speed-$b$ coefficient of that orbit. Call an orbit eligible if $\mathcal E$ is nonempty. This allows the case where some other tags on the orbit have only hits of lead zero. Regularity means that of [ThreeCrossings](ThreeCrossings.md).

For $h\to\infty$ put $M=b^h$. At this inner height take the outer intervals in $n$ given by
$$
       0.30b\le k\le0.31b,\qquad
                 0.008M\le Dh+k+kM-Dn\le0.009M .                   \tag{1}
$$
All digit and height choices are integers. We want three properties for an orbit $\mathcal P_i$:

* $h$ is regular on $\mathcal P_i$,
* $\mathcal S_{h+1}=\mathcal P_i$,
* $h+1$ lies in (6) of PositiveWraps at a regular height on $\mathcal P_{i+1}$.

By FastTransfer, Section 5, the first two give the following assertion at **every** $n$ of (1). Put $V=b^n$, $S=V/b$. On $\mathcal P_i$, every ordinary launch at $g_i$ with first attainment of $V$ from below and without earlier sign loss at clock
$$
                              0.62S\le T\le S-S/b                  \tag{2}
$$
continues forever at speed $b$. The same conclusion holds from every clock-zero height in $[3S,0.01V]$. The third property will provide the distinct, speed-one argument of [NestedHolds](NestedHolds.md), with $\mathcal P_i$ the orbit just before the physical hold.

**Theorem (hand proof candidate).** There are arbitrarily large $h$ with the following conclusions.

1. On any one specified eligible orbit the three properties hold.
2. If $G>0.02K$, $K=(\Xi+\Lambda)b/\log b$, they can hold simultaneously on all eligible orbits except $O(u)=O(\log b)$ of them.

The heights in 1 may depend on the specified orbit. All constants in the exceptional count are absolute. We will need that at least one orbit is eligible when $\ell$ is large enough, and that long strings of consecutive orbit indices when $G>0.02K$ contain many eligible ones.

## 1. Many tags usable in FastTransfer

If the predecessor of a tag under doubling has representative $d$ in $[0.56D,0.65D]$, the tag is in $\mathcal E$. Indeed a hit at lead zero of target $bS$ by clock $S$, for $S$ a power of $b$, must have last input $bS-1-v$ with
$$
                v\equiv g_i-1-d\bmod D,\qquad
                F(v)\le D+g_i-1 .
$$
These are respectively the phase at $S-1$ and the final step obtained by complementation. The least nonnegative candidate for $v$ lies between $0.84D$ and $0.95D$ for large $b$ since $g_i/b=1/2+o_b(1)$. It is below $b$, and twice its value exceeds the bound. Adding $D$ makes even $v$ too large. Thus the tag has no hit of lead zero, and it has a record by FastRecords.

The full cycle has a positive proportion of such tags by [GroupSpeed](../comparison/GroupSpeed.md). Also any single orbit with $u$ at least a fixed positive fraction of $b$ has a proportion bounded below in terms of that fraction. Here are elementary details of the latter claim. Along a subsequence $G$ is bounded. In the fractions $d/D$, doubling advances the binary expansion by one place. The four-digit word $1001$ puts the fraction in $[9/16,10/16]\subset[0.56,0.65]$. Take $m=\lceil\log_2 D\rceil$. The first $m$ binary digits distinguish all representatives since their spacing is at least $1/D$. On $m$ independent uniform binary digits test the four-digit word at starts spaced by $4G$ places, beginning at the first digit. The fraction of strings with fewer than half the expected number of successes tends to zero by the variance bound for independent indicators. Hence all but $o(b)$ representatives have at least $c_G m$ such visits to the interval. On any given predecessor orbit of size $\gg b$ the average number of visits equals the number of tests times the fraction of representatives there in the interval, since $\sigma^{4G}$ permutes that orbit. This proves the assertion on its successor.

If $G>0.02K$, in any string of $\gg K$ consecutive indices of length at most $G$ there are $\gg K/b^\gamma$ eligible orbits, where $\gamma=\log_2(15)/4<1$. Indeed in a portion of the full cycle avoiding the four-digit word, every start except the last $m$ has one of at most $16\cdot15^{\lfloor m/4\rfloor}$ allowed initial words of length $m$, by testing disjoint groups of four digits. Thus any such portion has length $O(b^\gamma)$. Choose a starting representative and advance by single doublings through the given predecessor indices. They are distinct and each visit to the interval gives an eligible successor. In particular the count dominates any fixed multiple of $\log b$.

## 2. A chain of heights

At one stage let $N=b^t$ where $t$ is regular and $t-1$ is in the large-digit interval (6) of PositiveWraps on the required orbits. We keep this interval property on successors as well. Take any $n$ in the set of FastTransfer, (2), at $t$, and let the next stage have $t'=n+1$. The interval property for $t'-1$ is automatic on every orbit where $t$ is regular, by the choice of the larger digit. We require regularity at $n+1$ to continue and at $n-1$ to be able to stop with $h=n-1$.

For a fixed collection of at most two orbits, regularity can remove only $O(N/b)$ choices of $n$. Before the $o_t(N)$ deletions in FastTransfer, the proportion allowed at any fixed residue of $n$ is the expected one up to $O_b(1)$ in the count, and the total is $\ge\delta N$ with $\delta>0$ absolute. Let
$$
                     H_b=\langle b\bmod u\rangle,\qquad
                     m_b=|H_b|.
$$
For $u=1$ use a single shift. The rotations on a minimal orbit induced by $T=b^{n-1}$ are indexed by $H_b$, each occurring with the same frequency up to $o_t(N)$ in the count. Thus at most $C m_b/b$ choices of rotation can be unavailable for this stage, with $C$ absolute. This holds at every sufficiently large stage at the fixed base. To obtain an initial $t$, first choose an arbitrarily large height regular on both orbits, then take $t-1$ in one of its large-digit intervals with $t$ regular. The absolute union width of those intervals in [PositiveWraps, Section 4](PositiveWraps.md) and the same bound on deletions suffice.

Track a set $S$ of successful phases on the specified orbit at height $t-1$, beginning with the empty set if necessary. On a step with rotation $\sigma^T$ we can replace it by
$$
                           S'=\sigma^{-T}(S\cup\mathcal E)           \tag{3}
$$
at height $n=t'-1$. In particular its size never decreases. If $m_b<b/C$ after enlarging $C$ a little, we can always take the same generator, namely $T\equiv1\bmod u$. The induced shift has order $u$ on the minimal orbit. After $u$ stages (3) fills the orbit because $\mathcal E$ is nonempty. We then stop with $h=n-1$. This argument includes $u=1$.

## 3. When the group of rotations is large

Suppose $m_b\ge b/C$. Then $u\ge b/C$ and by Section 1 the set $\mathcal E$ has relative size bounded away from zero. Identify $\mathcal P_i$ with $\mathbb Z/u$ by taking as generator the shift with exponent zero modulo $G$ and one modulo $u$. The available exponents in these coordinates are the elements of $H_b$ up to the deletions in Section 2.

Consider first an unrestricted walk which stays in place with probability $1/2$ and otherwise subtracts a uniform element of $H_b$. Every nonconstant Fourier character has one-step multiplier of modulus $\le1-\epsilon$ for some $\epsilon>0$ depending only on $C$. To check this, write $\lambda=m_b/u\ge1/C$ and take a character of order $q>1$. Only a fraction at most $1/4$ of $H_b$ can have character angle, in turns, within $\lambda/8$ of zero. Indeed the angle is an integer multiple of $1/q$ and cannot equal zero since all group members are units modulo $u$. There are at most $2\lfloor\lambda q/8\rfloor$ allowed nonzero residues, each with at most $u/q$ preimages. Thus the real part of the nonlazy multiplier $z$ stays bounded below one by a fixed amount. Use $|(1+z)/2|^2\le(1+\operatorname{Re} z)/2$.

After $O_C(\log b)$ steps the probability of membership in $\mathcal E$, from any one phase, is bounded away from zero. Indeed the error in each point probability is at most $(1-\epsilon)^m$ after $m$ steps by finite Fourier inversion, and we sum over at most $b$ points. At each nontrivial step insist on an available order for the current stage. Even when choices at previous stages change availability, the probability of any rejected step is at most $O_C(\log b/b)$ by the conditional bound of Section 2. A stay uses no stage. Hence an available sequence sends any specified omitted phase into $\mathcal E$. As long as the size in (3) has not increased, the omitted phase just moves by the specified shifts. Once it is in $\mathcal E$ the next stage increases the size. Repeating a finite number of times gives the full orbit. This proves part 1.

## 4. Many short orbits

In part 2, $u\le b/G=O(\log b)$. Use $u$ successive steps with the fixed generator $T\equiv1\bmod u$. At the initial selection by the two height counts in [NestedHolds, Section 1](NestedHolds.md), remove $O(G/b)$ orbits to start and also remove the predecessors of deleted successors. At each subsequent step the number of candidates before imposing regularity at $n\pm1$ is at least $\delta N/(2m_b)$ for sufficiently large $t$. Regularity at those two heights over all orbits has total failure count $O(GN/b)$. Hence one such $n$ costs only $O(Gm_b/b)$ orbits, again allowing a factor two to protect the successor. Discard them and continue the chain. The density-one requirement of FastTransfer was imposed over the finitely many remaining orbits before this averaging.

In all this removes $O(G u m_b/b)=O(u)$ orbits since $Gu\le b$. Every retained eligible orbit is now full in (3) and satisfies the other two conditions with $h=n-1$ at the last step. The initial scale can be arbitrarily large. This proves part 2. $\square$

The [checks](verify_three_crossings.py) test the group action, the orbit and tag indexing, the bound on small character angles and the digit criterion excluding a lead-zero hit. [PersistentFastLoss](PersistentFastLoss.md) applies the simultaneous intervals to genuine physical failures.
