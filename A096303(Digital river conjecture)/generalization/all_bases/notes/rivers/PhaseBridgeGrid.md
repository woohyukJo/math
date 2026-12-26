# A unit speed bound at every fixed number of coefficients above the threshold

Let $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Take any nonzero doubling cycle modulo $D$ and a nonempty subset $\mathcal P$ of its rotations invariant under the shifts by $b^r$ for all sufficiently large $r$. Let $A$ be the unit-stride upper threshold in [GrowthEquivalence](../comparison/GrowthEquivalence.md) on this set, with modulus $D$. No exact exit at $A$ is required here.

Fix nonnegative integers $j,M,N$ independently of the base. Write $P=b^h$, $Q=P/b$ and $R=P/b^2$. Use the ordered upper comparison
$$
 x_{t+1}\le F(x_t)+A+j-s(t),\qquad
 x_t-t+A+j-1\equiv 2^t p\pmod D,\qquad p\in\mathcal P. \tag{1}
$$
We use nonnegative integer states, allowing arbitrary entry clocks.

**Theorem.** For all sufficiently large bases, on taking $h$ sufficiently large afterwards, no path of (1) from height at most $M Q+o(P)$ can attain $P-o(P)$ by clock $NQ$. In particular from $o(P)$ the upper comparison still has the **unit** bound on the scale of the clock, for every fixed $j$. The base cutoff may depend on $j,M,N$, uniformly over the cycle. The meaning of $o(P)$ here and throughout is at each fixed base as $h\to\infty$.

The key estimate is on a short interval of levels at the start. The time needed for one increment of $Q$ is a little greater than $R$. At the last passage of an aligned level the digit sum of the clock is restricted. At the first few levels this forces the integer part of the clock in units of $R$ to advance by **at least two** at each increment. The low digit sum then forces much larger jumps over the next multiples of $Q$.

## 1. A local crossing cost

For any fixed nonnegative integers $i,J$, a passage from at most $iQ+o(P)$ to at least $(i+1)Q-o(P)$ needs more than
$$
 (1+J/b)R \tag{2}
$$
consecutive updates. In this assertion the starting clock need not be aligned. Choose $b>i+1$ and use the quantities of [PhaseSpeed](../comparison/PhaseSpeed.md), writing $r=e^{-1/b}$, $L=\sum_{v=0}^{D}r^v$, and $H_\mu=\tfrac12\mathbb E X_t$ for the distance statistic on the cycle. Denote its jump factor by $a(X_t)$ to avoid conflict with our coefficient $A$. We recall the estimates used from that note.

* Uniformly on the cycles, $H_\mu\gg1/\log b$. With $\delta=1-A-j$ one has $\delta/b\ge-1.001H_\mu$ for sufficiently large $b$. Indeed [AllDepthThreshold](../comparison/AllDepthThreshold.md) with [FasterMargin](../comparison/FasterMargin.md) at $\delta_0=\lfloor b(\Lambda-\eta_b)\rfloor$ gives an exact path through all large powers from a fixed input in any chosen rotation of $\mathcal P$. Hence $A\le1-\delta_0$. Use $\Lambda\ge-H_\mu$ from [BroadRows, Section 2](BroadRows.md) and $(1+j)/b+\eta_b=o(H_\mu)$.
* The monotone function $V$ of PhaseSpeed, Section 1, has row weights $r^{s(q)}$ at positions $bq$, except that the weights in the first $20k$ rows after each positive multiple of $b^k$ are erased. By Sections 2 and 3 there, a single update at clock $t$ increases $V$ by at most $r^\delta r^{s(t)}(a(X_t)+O(1/b))$. This holds also on nonpositive steps by monotonicity. On any interval of length at most $R$ the total increase is at most
$$
 (1-0.0005H_\mu)L^{h-2}.
$$
Indeed this is their inequality (7) at scale $R$, using the bound on $\delta$. It is uniform in the starting clock. Equivalently one can use their weighted discrepancy estimate on complete blocks of $b$ clocks and two partial end blocks. The bound on the sum of clock weights in $R$ consecutive positions is $L^{h-2}$ by reducing to the low $h-2$ digits.

The additional $J R/b$ consecutive clocks contribute at most $O(J L^{h-3})$, by dividing into $J$ intervals of size $R/b$ and using the bounded jump factor. This remains true with $o(P)$ extra clocks at an additional cost $o_h(L^{h-2})$ at fixed $b$. To see the latter assertion, for each fixed $l$ cover a sufficiently short interval by two aligned blocks of size $R/b^l$ and then let $l$ grow.

On the position side, the complete rows $iR\le q<(i+1)R$ have total unmodified weight $r^i L^{h-2}$. For $1\le k\le h-2$ the erasures within these rows cost at most $20k r^iL^{h-2-k}$, by fixing the low suffix and summing over the prefixes. Erasures beginning before $iR$ cannot extend into the block because $20k<b^k$. Orders above $h-2$ do not occur in the block. Thus
$$
 V((i+1)Q)-V(iQ)\ \ge\ (1-O(1/b))r^iL^{h-2}.
$$
Moving either endpoint by $o(P)$ costs $o_h(L^{h-2})$ by the same short-interval covering in row coordinates. As $r^i=1-O(i/b)$ and $L\asymp b$, the lower bound exceeds the total available increase for (2) at sufficiently large $b$ and then large $h$. This proves the local assertion, even with $o(P)$ extra clocks.

## 2. A finite grid at a fixed base

Suppose there were crossings as in the theorem along a sequence of heights at a sufficiently large fixed $b$. Take the uniform limit $f$ of a subsequence of the running maxima divided by $P$, against clock divided by $P$, on $[0,N/b]$, with constant extensions before and after the path. This is the record compactness of [CriticalSpeed](../comparison/CriticalSpeed.md). We can assume $N\ge1$. Then $f(0)\le M/b$, $f(N/b)\ge1$. For each integer $M<i<b$ let $g(i/b)$ be the **last** time at height $i/b$ and put
$$
 G_i=b^2g(i/b),\qquad n_i=\lfloor G_i\rfloor .
$$
The last passage theorem of CriticalSpeed, including its phase-restricted version, implies that $G_i$ has a terminating base-$b$ expansion, with digit sum
$$
 S(G_i)\le i+j . \tag{3}
$$
Indeed the translated coefficient $A+j+i-S(G_i)$ must permit macroscopic growth, and $A$ is the first such coefficient by GrowthEquivalence. The translations preserve the ordered congruence modulo $D$ since the subtracted prefixes agree with their digit sums modulo $D$ and the phase rotations are allowed.

For any prescribed finite range of $i$ we have
$$
 n_{i+1}\ge n_i+2 \tag{4}
$$
at every step in that range for sufficiently large $b$. Otherwise, since the fractional part of $G_{i+1}$ is at most $(i+1+j)/b$ by (3), we would have
$$
 G_{i+1}-G_i\le 1+(i+1+j)/b .
$$
Between the two limiting times the approximating paths must go from at most $iQ+o(P)$ to at least $(i+1)Q-o(P)$. The former bound holds at an input nearest to the first time by the running maximum. The latter follows from a record by the second time, since the maximum at the first time is strictly smaller in the limit. This contradicts Section 1, for example with $J=i+2+j$. The finite range is fixed before imposing the lower cutoff on $b$.

Here is the exact range that suffices. Put $i_0=M+1$ and define recursively
$$
 i_{a+1}=2i_a+j+1,\qquad 0\le a<N+1 .
$$
Use (4) up to $i_{N+1}$, choosing $b$ larger than this index plus $j+N+2$. Then $n_{i_a}\ge ab$ by induction. Indeed if $n_{i_{a+1}}<(a+1)b$ its units digit would be at least $2(i_{a+1}-i_a)=i_{a+1}+j+1$, contrary to (3). This proves $G_{i_{N+1}}\ge(N+1)b$ although the whole time interval ends at $G=Nb$. The contradiction proves the theorem. $\square$

## 3. Unit speed

For fixed $j$ use the theorem with $M=0$ and $N=j+2$. A record limit from zero at coefficient $A+j$ cannot exceed $1$ before clock $1$. Otherwise its last passage of $1$ occurs at a terminating time $g(1)<1$ of digit sum at most $1+j$. Therefore $g(1)\le(1+j)/b$, contradicting the theorem at the slightly longer horizon $N/b$.

Consequently every such limit satisfies $f(t)\le t$. To see this, suppose $f(u)\le u$ at a terminating point. Add a power $v=b^{-k}$ with $u/v$ integral and not ending in the maximal digit. If $f$ strictly exceeded $u+v$ before clock $u+v$, take the last nonnegative excess over $uP$ on a portion attaining that strict excess, and subtract $uP$ from the clock as well. The initial height is $o(P)$ by the starting bound or by the crossing estimate $O_b(h+1)$. The clock prefix is fixed, and subadditivity in the position gives the upper comparison at the same coefficient on that portion. The phase is allowed. Rescaling by $vP$ contradicts the preceding no-excess statement. Thus $f(u+v)\le u+v$ by continuity. Adding one digit unit at a time from the highest place proves the inequality at all terminating points, hence everywhere. One can first take the horizon to be a sufficiently large integer and use constant extension after a shorter path.

In particular the two conclusions concern the ordered upper comparison itself. To use the first one for an exact comparison on a physical label modulo $m$ with the exit assumption of [PhaseBridgeEntry](PhaseBridgeEntry.md), use its equality of the two upper thresholds on the whole cycle. At most $\alpha$ initial updates before the stable lift is reached can add only $O_b(h)$ below $P$.
