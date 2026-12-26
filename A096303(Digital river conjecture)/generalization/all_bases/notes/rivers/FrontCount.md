# The exit count for every bounded period

Use the conventions of [LinearExits](LinearExits.md). Take $D=b-1=2^\alpha m$ with $m$ odd and a nonzero doubling label $\mathcal R$ modulo $m$ of length $\ell$. Write $\mu_b$ for the distribution of the **negative** stable lift divided by $D$. The number $N_e(\mathcal R)$ counts permanent meeting classes at external drift $e$ and $B_{e,k}(\mathcal R)$ counts first offsets at $b^k$ from all starts below $b^{k-1}$.

**Theorem (hand argument).** For every fixed $L_0$ and $0<\gamma<1$, for all sufficiently large bases, **every label of length $\ell\le L_0$** satisfies
$$
       \boxed{\quad N_e(\mathcal R)\le\ell\quad(e\ge0),\qquad
                 B_{e,k}(\mathcal R)\le\ell
                         \quad(0\le e\le k^\gamma).\quad}             \tag{1}
$$
The second assertion is for all sufficiently large $k$ at the given base. The zero label has the same conclusion by [ZeroExit](ZeroExit.md). The upper bound by period does not give one class on an arbitrary nonzero label.

More generally along **any** sequence with $b\to\infty$ and
$$
       \liminf_b\int\|x\|\,d\mu_b(x)>0,\qquad
                   \log(2\gcd(b,\ell))=o(\log b) ,                   \tag{2}
$$
both upper bounds in (1) hold with $(1+o_b(1))\ell$ on the right. The norm denotes distance to the nearest integer. There is no assumption of convergence to uniform measure, of a small gap between exact and upper coefficients, or of coverage by early tables.

The first assertion of (1) is a consequence: every point of a cycle of period at most $L_0$ has reduced denominator dividing one of $2^j-1$, $1\le j\le L_0$. The possible nonzero measures form a finite list and (2) holds. An integer bounded by $(1+o(1))\ell$ for bounded $\ell$ is at most $\ell$ eventually. This improves the fixed-cycle consequence of [PhaseEdgeCount](PhaseEdgeCount.md).

## 1. Two uses of the same endpoint

Put $U=\sup_s\int\{s+x\}\,d\mu_b(x)$, $L=\log b$ and $\Xi_b=\Xi(\mu_b)$ of [UnitFront](../comparison/UnitFront.md). Write $a_0,C,\Delta$ as in [RaisedCoefficient](RaisedCoefficient.md). By [SpeedEnvelope, Section 2](../comparison/SpeedEnvelope.md) and (2), there is a constant $\omega_0>0$ for which
$$
           \Xi_b-a_0/b\ \ge\ 1-U-a_0/b\ge\omega_0
$$
eventually. We may decrease $\omega_0$ at will. We also have $\Xi_b\le1/2$ and $\Delta=o(b)$. Fix any sufficiently small **constant** $\epsilon>0$ compared with $\omega_0$. We can and do take $\epsilon<\omega_0/100$. In all estimates below the onset can depend on $\epsilon$. The constants in the final counts can be taken independently of it.

For the upper comparison use
$$
           U'=1-\Xi_b+\epsilon/8,\qquad
           \omega'=\Xi_b-\epsilon/8-a_0/b .
$$
We may take $1/2\le U'\le1$ because $\Xi_b\ge1-U\ge\tfrac12\int\|x\|\,d\mu_b(x)$, decreasing $\omega_0$ if needed. The conclusion (9) of SpeedEnvelope holds with $U',\omega'$ in place of $U,\omega$. Here is the justification. On the grid $m_0=\lceil L^{60}\rceil$, $T=\lceil b/m_0\rceil$ of that note the initial bound (3) there can be replaced by
$$
                        g_b(a)\le e^{U'+a/b-1}
                              \qquad (|a|\le2b)
$$
for all sufficiently large bases in this sequence. Otherwise take a subsequence of the violating coefficients with $a/b$ and $\mu_b$ convergent and use [SpeedFront, (4)](../comparison/SpeedFront.md) with $\lambda=1$ and continuity of $\Xi$. The fixed slack $\epsilon/8$ makes this impossible. All further steps of SpeedEnvelope use that initial bound, the vanishing growth below $a_0$, and additions of prefix weights to $a$. Replacing the constant term in $\xi=U+a/b$ changes no difference of two such parameters. The ranges $\xi_0\ge1/4$, $\omega'\ge\omega_0/2$ give the required bounds on the logarithmic slope and the coefficient range in Sections 3–6 there. Thus the longer time exclusion applies with $\lambda'_0=(L-150\log L)/\omega'$.

On the other side, by SpeedFront, for an integer coefficient at least $b(\Xi_b+\epsilon/4)$ and at most $2b$, the lower comparison from a sufficiently high fixed entry at clock zero hits each single-digit multiple of a large power by its speed-$b$ clock plus one. The height of the required entry can depend on $\epsilon$ and $b$. We will have a fixed positive fraction of $b^h$ available as $h\to\infty$.

## 2. Localizing an exceptional endpoint

Use the terminal reference $A$ and the five blocks $A+4,\ldots,A$ of [WitnessTransport, Section 3](../comparison/WitnessTransport.md) and [NearPhaseCount](NearPhaseCount.md). If all orbits are inactive the exceptional list is empty. Otherwise
$$
  0\le A-c_r\le M_b+2\quad\text{on active orbits},\qquad
  1+M_b\le 1+(\gcd(b,\ell)-1)\lceil\log_2 b\rceil=b^{o(1)}.
$$
Let $P=b^h$, $Q=P/b$, and take a path not already covered by the $\ell$ possible record positions. Its terminal depth $w$ in block four is the initial depth of block three. Block three must have its repetition strictly after $3Q$ and before $(M_b+5)Q$. We claim
$$
       \beta=\Xi_b-A/b,\qquad
                            |w/P-\beta|\le\epsilon .                \tag{3}
$$
We have $\omega_0/2\le\beta\le 7/10$ for all sufficiently large $b$.

If $w/P\le\beta-\epsilon$, at coefficient $A+3$ the upper exclusion of Section 1 has
$$
             D_*=1-U'-(A+3)/b-\beta+\epsilon
                              =7\epsilon/8-3/b\ge\epsilon/2 .
$$
It precludes the repetition for at least $\lfloor D_* e^{\lambda'_0 D_*/2}/100\rfloor$ units of $Q$, exceeding $M_b+5$ for all large $b$ by (2). This holds also for each new portion after a sign change.

If $w/P\ge\beta+\epsilon$, subtract the spatial pivot $jQ$ with
$$
                  j=\lceil b(\Xi_b+\epsilon/4)\rceil-A-3 .
$$
Then $1\le j<b$ and the excess starts at clock zero above $\epsilon P/2$. Up to a hit of $P$ the new coefficient is exactly $A+3+j$, the digits add without a carry and the phase remains on the prescribed cycle. Hence the target $(b-j)Q$ of this excess is reached by $(b-j)Q/b+1<3Q$. This contradicts the lower bound on the repetition time. This proves (3).

## 3. Counting and the order of limits

Use [LinearClasses](LinearClasses.md) with its internal $J=\lfloor b\omega/100\rfloor$ and $K=\lfloor J/20\rfloor$, where $\omega=1-U-a_0/b\ge\omega_0$. The charge in [NearPhaseCount, (5)](NearPhaseCount.md) applies to (3). For precision, when the first low cut there has index $a\ge(\beta-2\epsilon)b$, the preceding chain has length at least $\omega_0 b/3$ for large $b$. It contributes at least a constant times $b$ to the second-layer count, and the number of possible indices is $O(\epsilon b)$. In the other case the translated position is above $\epsilon b Q$, its deficit is at least $b Q/5$ and the one-unit chain contributes at least a constant times $\epsilon b$ to the first-layer count. Here $M_b+\Delta=o(\epsilon b)$ at every fixed $\epsilon$. Thus all constants in the counting inequalities depend at most on $\omega_0$, including the lower bounds on the fractions of the chain length used. The single-layer contribution is bounded as there.

The upper mean in the integer heights at each base of the complete list size $M_h$ of [LinearExits, Section 1](LinearExits.md) therefore satisfies
$$
                \langle M\rangle\ll_{\omega_0}
                       \ell(1+\epsilon b+\epsilon^{-1})
                       \ll_{\omega_0}\ell\epsilon b .
$$
First choose $\epsilon$, then take $b$ sufficiently large, and only then use the mean as $h\to\infty$. The choice of the number of intervening blocks in [RadixCount](RadixCount.md) gives $N_e(\mathcal R)\le\ell+O_{\omega_0}(\ell\epsilon)$ uniformly in $e$. The propagation and choice of a band of heights in LinearExits give the same bound for $B_{e,k}(\mathcal R)$ with the error multiplied by $O(1/(1-\gamma))$. Since this works for every sufficiently small fixed $\epsilon$, with constants independent of it, the limsup of the ratios is at most one. This proves (2) and hence (1). $\square$

The [finite checks](../comparison/verify_rotation_step.py) test the changed pivot and both normalized parameters. They do not estimate how large a base is needed for (1).
