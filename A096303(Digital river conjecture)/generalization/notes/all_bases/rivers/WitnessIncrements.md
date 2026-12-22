# What increments of persistent witnesses would have to encode

Fix a base $b$, put $D=b-1$, let $m$ be its odd part, and fix a doubling cycle modulo $m$. Use the [diagonal test](RankDensity.md) at $X=2^v$ with drift $d\in[X,2X)$. All probabilities below sample $d$ uniformly in this interval unless otherwise specified.

Suppose that along a sequence $X\to\infty$ a fraction $1-o(1)$ of the drifts admit a rising edge on the chosen cycle with different first exits. Write $x_d$ for **any** choice of its left endpoint. Set arbitrary nonnegative values at the missing drifts. Such a supply of edges is necessary if the conjecture fails on the label, by RankDensity.

## 1. A statistical restriction

Let $y_d$ be nonnegative integer centers. Assume the two lists
$$
 x_d-y_d,\qquad g_d=y_{d+1}-y_d
$$
are tight under the sampling above. Tight means that for every $\epsilon>0$ some constant bounds the absolute value outside a fraction at most $\epsilon$ of every sufficiently long list. For example one can take $y_d=x_d$ if the sum of absolute increments is $O(X)$. The second differences are unrestricted.

Consider any limiting joint distribution $\eta$ of
$$
 \left(\omega_d=(g_{d+j})_{j\in\mathbb Z},\quad y_d\in G\right),
 \qquad G=\varprojlim_h\mathbb Z/b^h\mathbb Z.
$$
Extend the centers constantly past either end when sampling finitely many increments. For precision one can compactify the increment alphabet by a point at infinity and use weak limits on the compact countable product. Tightness makes all individual increments finite almost surely in a limit. The group coordinate records the residues to every finite depth. Write $\nu$ for the marginal on increment sequences and $m_G$ for uniform independent base-$b$ digits.

**Theorem.** Every such limit is singular with respect to $\nu\times m_G$.

In particular, for every $\epsilon>0$, along the convergent subsequence there are fixed $H,h$ and a rule assigning a set of at most $\epsilon b^h$ residues to each window of increments $g_{d-H},\ldots,g_{d+H}$. For all sufficiently large members of the subsequence the assigned set contains $y_d\bmod b^h$ with probability at least $1-\epsilon$. The rule may depend on the limit and on $\epsilon$.

Indeed singularity gives a set of full $\eta$ measure and zero product measure. Approximate it in the sum of these measures by a finite union of cylinders specifying finitely many increments and a finite residue, with error below $\epsilon^2/8$ for $0<\epsilon<1$. The cylinders can be chosen clopen by using singletons of integers or complements of finite sets in the compactified alphabet. Use one common depth and window for all of them. The average fraction of residues in the resulting sets is at most $\epsilon^2/8$ under $\nu$. Clear the sets whenever this fraction exceeds $\epsilon$ at an individual window. By Markov's inequality at most $\epsilon/8$ of the mass is lost. The resulting event is still clopen, so the conclusion transfers by convergence. The limit of $x_d$ itself need not be computed for this argument.

## 2. Escape of the displacement

Write $R$ for the shift of increment sequences and
$$
 h_q(\omega)=\sum_{j=0}^{q-1}\omega_j .
$$
The marginal $\nu$ is stationary. For every fixed $H$,
$$
 \lim_{M\to\infty}\frac1M\sum_{q=1}^M\nu\{|h_q|\le H\}=0 . \tag{1}
$$
To see this choose $W$ making $|x_d-y_d|>W$ rare by tightness. For any sampled $d$, whenever $|y_{d+q}-y_d|\le H$, a valid witness at $d+q$ with error at most $W$ lies within distance $H+W$ of $y_d$. On the drift interval $[d+1,d+M]$ use [RealLines, Section 1](RealLines.md) with a horizontal line of this height. For any desired small exceptional fraction, first choose a fixed time $N$, then take $M$ sufficiently large. The bound holds uniformly in the height, including heights selected from the data. For fixed $M,N$ and $X$ sufficiently large the witness paths stay below their test boundaries through time $N$. Averaging over $d$ costs at most the missing and excessive-error fractions plus $O(M/X)$ for endpoints. Take the subsequential limit first. For each fixed $q$ the displacement event is a continuity set since the increments are finite almost surely. Then let $M$ increase and let the excessive-error bound tend to zero. This proves (1).

By diagonal selection there are $q_j\to\infty$ with $|h_{q_j}|\to\infty$ in $\nu$-probability. In the proof of the invariant-density lemma of [CarryAction](CarryAction.md) only this subsequence of powers is needed for the first step. All later steps use a constant translation.

## 3. Excluding an absolutely continuous component

Extend the limit by taking a further subsequence for the trajectories
$$
 z_i(d)=T_d^i(y_d),\quad i\ge0,
$$
viewed in $G$, together with the trajectories at $d+1$, the signed error $x_d-y_d$, and the flag for presence of a witness. Use a countable product as in Section 1. Endpoints have negligible probability, so both trajectories have the same marginal law when paired with their own increments, the flag is one almost surely, and the signed error is finite almost surely.

On the base and first coordinate the limiting update is
$$
 S:(\omega,z_0)\longmapsto(R\omega,z_0+\omega_0).
$$
It is invertible almost everywhere and preserves both $\eta$ and $\nu\times m_G$. The latter claim uses translation invariance of $m_G$. By uniqueness of Lebesgue decomposition, the absolutely continuous and singular parts of $\eta$ are separately invariant. Take a product-null carrier of the singular part and its union under all integer powers of $S$, which is still product-null. The complement is invariant and carries exactly the absolutely continuous part of $\eta$.

Suppose this complement has positive $\eta$ mass and restrict the extended law to it, normalizing to probability. Both consecutive samples still have identical marginals because membership in the complement agrees for the two samples. Its increment marginal $\nu'$ is stationary and dominated by a constant times $\nu$. In particular (1) still gives escape along the same subsequence. The restricted first projection is absolutely continuous with respect to $\nu'\times m_G$, by factoring its product density through its increment marginal.

At the actual consecutive samples the transformation in [CarryAction, Section 1](CarryAction.md) has shifts $a_i=\omega_0+i$. We can pass this identity to the restricted law one coordinate at a time. More precisely, if all earlier group coordinates avoid the eventually constant strings almost surely, the required digit changes are locally determined at almost every point, and the relation for the next coordinate modulo each fixed power must hold in the joint limit. A violation at such a point would have an open neighborhood of violations disjoint from all valid consecutive samples. This argument uses the unrestricted joint limit before restriction, so does not require a continuity set for the chosen carrier. The relation holds initially at coordinate zero. Applying the induction in Section 3 of CarryAction now gives, at every finite length, the restricted first projection followed by an independent product of Haar coordinates. In particular the exceptional strings are null at every coordinate, justifying the induction.

Finally, for any **fixed** integer offsets $u,u+m$ consider the signed updates relative to the reference $z$:
$$
 e_0=u,\qquad e_{i+1}=e_i+\phi(z_i,e_i),
$$
and likewise for the second offset. These are well-defined at all times almost surely. The two positions at time 1 have finite signed gap divisible by $m$. At times $i\ge1$ the digit strings $z_i+e_i$ are independent uniform strings even conditional on the starting digits, by translation by a quantity determined by earlier coordinates. The signed gap therefore follows the [carry process](CarryProcess.md) and is absorbed almost surely. This holds for all integer offsets at once by countability. No independence of the sampled error from the reference is required.

At almost every point take the finite offset given by the sampled error and the finite time of absorption. Each digit change used in those steps stabilizes after finitely many digits. Hence equality of the two integer displacements is forced on an open neighborhood with that same error. On all actual samples in that neighborhood the corresponding two trajectories meet by the specified time, impossible for a witness at all sufficiently large $X$. Formally the neighborhoods with a fixed time bound and witness flag one have zero limiting mass, and the space has a countable basis. This contradicts positive mass of the restricted law and proves the theorem. $\square$

## 4. A prime-power consequence for an ergodic joint limit

Suppose in addition that $\eta$ is ergodic under $S$, meaning that every invariant event has probability zero or one. Then **there is a prime $\pi\mid b$ such that the entire sequence $y_d\bmod\pi^j$, $j\ge1$, in the limit is determined by the increment process**. No finite window size is asserted for exact determination.

Here is the argument. For each character $\chi$ factoring through a finite residue group, take
$$
 f_\chi(\omega)=\mathbb E_\eta[\chi(z_0)\mid\omega].
$$
Invariance implies $f_\chi(R\omega)=\chi(\omega_0)f_\chi(\omega)$. Its modulus is constant by ergodicity. If nonzero then $\chi(z_0)/f_\chi(\omega)$ is invariant, hence constant, and its conditional expectation is one. Thus $\chi(z_0)$ itself is determined by $\omega$. Such characters form a subgroup.

If that subgroup were finite of size $K$, the conditional distribution modulo $b^h$ would have every atom at most $K/b^h$ by finite Fourier inversion. Indeed only the determined characters can have nonzero coefficients. This gives $\eta\le K(\nu\times m_G)$ on cylinders and therefore on the full sigma field, contradicting singularity. Hence the subgroup is infinite. Orders divide powers of $b$, so some prime divisor $\pi$ has unbounded exponents in those orders. Taking integer powers of the determined characters recovers the character $z\mapsto \exp(2\pi i(z\bmod\pi^j)/\pi^j)$ for every $j$, as claimed.

In particular the increment $\omega_0$ must be a difference $f_j(R\omega)-f_j(\omega)$ modulo every $\pi^j$ for this prime, by taking the determined residue functions. The argument does not establish ergodicity for a given sampling sequence. Without it Section 1 still applies. Neither statement rules out highly informative increment records or unbounded jumps.
