# Simultaneous close visits on the scale of one step

Fix a base $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ for fixed $e\ge0$. Starts are nonnegative integers with $x+e>0$. The phase $x+e\bmod m$ doubles at each step. Its doubling cycle is the label. For two starts on the same label, let $D_y(z)$ be the distance from $z$ on the first orbit to the nearest visit to its phase on the orbit from $y$.

The strongest bound for a pair is [Theorem 3 in Section 8](#8-a-polynomial-relative-bound-by-processing-the-tuples-separately). It gives a saving of a power of the logarithm of position. For all members of a fixed finite tuple approaching simultaneously see Theorem 1. For a common cut on the scale of the iterated logarithm see [LowSpacing](LowSpacing.md).

## 1. Results

**Theorem 1.** Fix $q\ge2$ and let $M$ tend to infinity. Set
$$
 h=\lfloor\log_b M\rfloor,\qquad P=b^a\le Dh/8<bP,\qquad
 \epsilon=\left(\frac{(\log a)^3}{a}\right)^{1/(q-1)} .
$$
Here and below unsubscripted logarithms are natural. In the interval
$$
 M<z<M+M b^{-c_b h^{3/4}} \tag{1}
$$
every $q$ starts at most $M$ have visits $z_i$ and an integer $d$ with
$$
 P b^{-O_{b,q}(a/\log a)}\le d\le P
$$
such that for $0\le n\le P^{1/3}$ all $z_{i,n}=T_e^n(z_i)$ are still in (1), with
$$
 \max_{i,j}|z_{i,n}-z_{j,n}|=O_{b,q}(\epsilon d),\qquad
 s(z_{i,n})+e=d+O_b(a). \tag{2}
$$
The visits need not have the same indices on the original orbits. The construction supplies one finite sequence of test blocks for every start up to $M$ and every tuple of size $q$. The successful block can depend on the tuple.

When $i,j$ have the same label of period $\ell$, let $\lambda_{ij}\in\mathbb Z/\ell$ satisfy
$$
 z_j+e\equiv 2^{\lambda_{ij}}(z_i+e)\pmod m,\qquad
 r_{ij}=\min_{k\equiv\lambda_{ij}\bmod\ell}|k|.
$$
For $2\ell\le n\le P^{1/3}-2\ell$ the **same-phase distance** satisfies
$$
 D_{x_j}(z_{i,n})=(r_{ij}+O_{b,q}(\epsilon))d . \tag{3}
$$
Here $x_j$ is the start of orbit $j$. Thus coincident phases give vanishing relative distance, while a nonzero phase difference gives a positive integer in the limit along a subsequence.

**Consequences.** For any $\ell+1$ fixed starts on a label of period $\ell$, some pair $x,y$ satisfies, for every phase $\rho$ of that label,
$$
 \liminf_{\substack{z\to\infty\\z\text{ on }x,\ z+e\equiv\rho\bmod m}}
 \frac{D_y(z)}{s(z)+e}=0 . \tag{4}
$$
Indeed two of the $\ell+1$ visits have identical phase, and a fixed pair recurs along a subsequence. Each long interval covers all phases. For two prescribed starts the same conclusion always holds when the minimum in the numerator allows any phase, even across different labels.

There is a simultaneous version for countably many starts. Enumerate them, apply the theorem to the first $q$ at sufficiently large $M=M_q$ to make the relative error less than $1/q$, and increase the windows past all preceding ones. Choose a subsequence by successive finite pigeonhole arguments and a diagonal selection, fixing the phases at the central visit of each individual orbit eventually. This assigns each start one phase of its label. On a common sequence of growing intervals, all members of any fixed finite subset are within $o(d)$ of one another at corresponding steps. For any pair on the same label their normalized same-phase distances there tend to the cyclic distance of the assigned phases. Meeting starts necessarily have the same assignment, by (3) and eventual equality of their tails. This construction does not require a limiting frequency or a choice of measure on the starts.

**Theorem 2.** For $q=2$, (1)–(3) can be achieved together with the following lower bound. Write $t=\lfloor a/(\log a)^2\rfloor$. For two nonmeeting starts $x,y$ on the same label, for $2\ell\le n\le t$,
$$
 D_y(z_{1,n})\ge Da-O_b(a/\log a). \tag{5}
$$
This is the leading constant of [CommonSpacing](CommonSpacing.md), now on the same visits as the relative approach. If the aligned phases coincide, (2) and (5) bound the very same distance from opposite sides. The orders of magnitude leave a gap.

## 2. The cost of a simultaneous alignment

For the proof take
$$
 m_0=\lfloor1/\epsilon\rfloor,\qquad N=m_0^{q-1}.
$$
All asymptotic estimates concern sufficiently large $P$, so $m_0\ge2$. Let $v_1,\dots,v_q\in[0,2P]$ be arbitrary integer positions and $A$ the previous positive drift. Take $U$ uniform on $[2,8N]$. Choose $d$ as the greatest integer at most $A/U$ congruent to $A+1\bmod D$. Assume $A/(16N)\ge P^{3/4}$. Then
$$
 A/(16N)\le d\le A/2,\qquad \max_w\Pr(d=w)\ll_b N/A. \tag{6}
$$
Indeed rounding subtracts less than $D$, and an interval of length $D$ in the variable $A/U$ has inverse image of length at most $64DN^2/A$.

Write $v_*=\min_i v_i$. We claim that with probability at least $1/(4N)$ there are nonnegative integers $k_i\le 3P^{1/4}$ such that
$$
 |v_i-v_*-k_i d|\le 2d/m_0 \quad (1\le i\le q). \tag{7}
$$
To see this, take independent $V,W$ uniform on $[0,8N]$. Map $V$ to the vector of fractional parts of $(v_i-v_*)V/A$ in $q-1$ coordinates, dropping one zero coordinate. Do the same for $W$. Split the cube into $N$ equal boxes of side $1/m_0$. The collision probability is the sum of squares of their probabilities, hence at least $1/N$. The event $|V-W|<2$ has probability at most $1/(2N)$. The density of $|V-W|$ is at most $2/(8N)$. Therefore a subset of $[2,8N]$ of length at least $2$ gives distance to the nearest integer at most $1/m_0$ in each coordinate. The uniform $U$ lies in it with probability at least $1/(4N)$. Since rounding changes $(v_i-v_*)U/A$ to $(v_i-v_*)/d$ by at most $2PD/d^2=O_b(P^{-1/2})$, (7) follows.

Take $K=\max_i k_i$, and follow orbit $i$ under $T_d$ for $K-k_i+n$ steps. In this local coordinate the position is
$$
 v_i+(K-k_i+n)d+O_b((K+n)a)=v_*+(K+n)d+O_{b,q}(\epsilon d). \tag{8}
$$
In fact each position before those steps stays below $P^2$ by the bound $d+2Da$ on steps below $P^2$ and $K+n=O(P^{1/3})$. This proves the digit-sum error estimate. In particular even the unrounded step counts in (8) refer to ordinary iteration. No altered updates are used.

## 3. Discarding a successful tuple while retaining all future paths

Use the initial block
$$
 d_0=P-Da-30D,\qquad k_0=2a+2 .
$$
The first exits from $[0,b^{k_0})$ at drift $d_0$ of all starts in $[0,d_0+Dk_0)$ give a set $S_0$ of offsets after subtraction of $b^{k_0}$. By [SparseClocks, Sections 2–3](SparseClocks.md),
$$
 |S_0|\le R=\lceil (1+a)^{57D+1}\rceil .
$$
The first $bP$ steps fit inside that block. Keep all $q$-tuples of offsets in $S_0$, allowing repeats. This list contains every possible tuple of actual arrivals once the blocks are placed.

At a later block with previous parameters $(A,k)$, a choice $d$ from Section 2 has
$$
 \tau=(A+1-d)/D\in\mathbb N_{>0},\qquad k'=k+\tau .
$$
Use drift $d$ and width $b^{k'}$. All entrances are at most $2P$ throughout since $d+Dk'=A+Dk+1$, and the number of blocks will be $o(P)$. Every trial of (8) fits. By averaging over $U$, choose a drift successful for at least a fraction $1/(4N)$ of the remaining tuples. Remove all successful tuples from the list of obligations. Propagate all others to their actual first exits from this block and subtract its width. In particular a success only removes an obligation to find a close visit. It never identifies two trajectories for future propagation.

We may allow the smaller success fraction $1/(8N)$ for use in Section 5. Use at most
$$
 B=\lceil 8N(q\log R+2)\rceil
$$
such trials, since $R^q(1-1/(8N))^B<1$. The worst drift factor is $(16N)^{-B}$ by (6). As $N\le a/(\log a)^3$,
$$
 B\log(16N)=O_{b,q}(a/\log a),\qquad
 d_0(16N)^{-B}\ge P b^{-O_{b,q}(a/\log a)}\gg P^{3/4}. \tag{9}
$$
This also verifies the applicability condition in Section 2 before every trial. The logarithmic dependence on the number of tuples in the trial count is essential. A separate large drift decrease for each tuple would exceed the budget.

## 4. Placing the blocks and reading the phases

Set $H=h-\lfloor P^{3/4}/(8D)\rfloor$ and take $V b^H$ to be the first multiple strictly above $M$. Then $E=e+s(V)\le P^{3/4}/4$ eventually. Within this large block place the consecutive blocks in the parameter sequence, using the construction of [CommonPair, Section 2](CommonPair.md). Explicitly, for the last block $j$ choose a positive prefix $U_j$ of weight $d_j-E$ with nonzero units digit, filling the lowest digits with $D$ and then one possible partial digit. In reverse order set
$$
 U_{i-1}=U_i b^{\tau_i}-1.
$$
The starts of the blocks are $Y_i=V b^H+U_i b^{k_i}$. The identity $Y_i=Y_{i-1}+b^{k_{i-1}}$ and $s(U_i)=d_i-E$ follow directly, since the units digits are nonzero. The placement fits since
$$
 (d_j-E)/D+2+k_j\le d_0/D+k_0+j/D+2<H.
$$
The ordinary update up to each exit, including the step of exit, is exactly the translated $T_{d_i}$.

Every earlier start up to $M$ enters the first block in the prescribed initial interval. Indeed all preceding steps have size $O_b(h)<b^{k_0}$, and the immediately preceding prefix has weight one less. All blocks lie below $M+2b^H$, which fits (1) for a suitable $c_b>0$ since $P>Dh/(8b)$. Each tuple's successful block therefore gives its claimed visits. The offset formulas yield (2).

If the phases of the two selected visits are related by exponent $\lambda_{ij}$, then the second trajectory at relative time $n+u$ has the first trajectory's phase at time $n$ precisely for $u\equiv-\lambda_{ij}\bmod\ell$. For $2\ell\le n\le P^{1/3}-2\ell$ the preceding and following such visits are in the observed segment, except that the visit at relative time $n$ itself may already qualify. The closest must be among the qualifying neighbors on the two sides in time, allowing relative time $n$. This follows from strict increase and (2), since at the previous step the second path lies strictly below the first position and at the next strictly above. Moving by at most $\ell$ steps changes the position by $u d+O_b(\ell a)$ with the indicated sign. This proves (3).

## 5. Absolute separation during the first steps of an approach

We prove Theorem 2 by inserting additional blocks into the construction. In this section $q=2$. Track the full current image set $S$ of $S_0$ even when a tuple is removed from the unfinished list. Put
$$
 W=d_0(16N)^{-B},\qquad L=\left\lfloor W/(1+a)^{57D+4}\right\rfloor .
$$
Before each large decrease of drift, try the options $\tau=1,\ldots,L$ at the current block parameters, with $d=A+1-D\tau$. If any choice strictly reduces $|S|$, use that block and propagate $S$ and the unfinished list, then try again. There are at most $R-1$ such extra blocks over the **entire** procedure, since no continuation increases the image cardinality. Their total additional drift loss is at most $DRL=o(W)$, even if charged after all the large decreases. Thus (9) still holds with an extra factor $1-o(1)$, $j\le B+R=o(P)$, and the same placement works.

At the stop preceding each large trial the next $L$ cheap options act injectively on $S$. For distinct $v,w\in S$ of the same phase modulo $m$, [DigitSteering, Theorem 2 and (8)](DigitSteering.md) imply
$$
 |F(v)-F(w)|\ge D\log_b L-O_b(\log\log L)=Da-O_b(a/\log a). \tag{10}
$$
Indeed the progression of drifts has difference $D$ and all the boundedly many steps of that lemma fit, so a merger would contradict injectivity. Equation (10) concerns the entrances before the large trial. The difference of first images is independent of the drift chosen for that trial.

We additionally exclude the following choices of the large-trial drift. In these exclusions let $v,w$ range over $S$.

1. For any integer $j$ with $1\le|j|\le 5P^{1/4}$ require
$$
 |v-w+j d|>P^{1/3}.
$$
Only $O(R^2 P^{1/4}(1+P^{1/3}))$ integers can fail. By (6) the excluded probability is $o(1/N)$.
2. Set $C=b^{\lceil(114D+20)\log_b a\rceil}$. For $1\le j\le t$ require $v+jd$ to be at distance greater than $2a^4$ from $C\mathbb Z$. Among integers from $1$ to $A$ the fraction violating any one such condition is
$$
 O\big((a^4+j)/C+C/A\big)
$$
by counting complete residue periods of length $C/\gcd(C,j)$ and a remainder. Multiply by $O_b(N)$ using (6), then sum over at most $Rt$ tests. The excluded probability is again $o(1/N)$.

Thus each tuple still has probability at least $1/(8N)$ of success after both exclusions, as allowed in Section 3.

Consider a successful pair of nonmeeting starts. When $r_{12}>0$, (3) already implies (5). When $r_{12}=0$ the aligned visits have the same phase and their distance is $o(d)$. This gives the nearest same-phase distance, since immediate neighbors of the aligned second visit are at distance $d-o(d)$ or more. If the two counts in (8) are different, the first exclusion gives a distance at least $P^{1/3}-O_b((3P^{1/4}+t)a)$ throughout the first $t$ steps.

If the counts coincide, both $k_i$ in (7) are zero since one entrance equals $v_*$. Thus both aligned visits are the entrances themselves, and the phases of $v,w$ agree modulo $m$. They are distinct by nonmeeting. For $|v-w|>a^3$, the $O_b(ta)$ error suffices. Otherwise the positions at each time $1\le j\le t$ lie in one common $C$-block, by the second exclusion and the $O_b(ta)$ error. Their digit sums differ by at most $D\log_b C=O_b(\log a)$. Starting at (10), the loss in distance through the next $t$ steps is at most $O_b(t\log a)=O_b(a/\log a)$. This establishes (5).

## 6. The obstruction from distinct phases

There is a useful converse to the simultaneous approximation argument for a **specified pair**. Fix $0<\eta<1$ and a label of period $\ell$. Suppose that sufficiently far along two actual orbits of this label the nearest same-phase distance is always at least $\eta$ times the step of the first orbit. Then the following test can force close visits only with different phases.

At a large trial with previous drift $A$, let the entrance offsets be $v\le w$ and $g=w-v$. If $g\ge \eta A/8$, choose $U$ uniform on $[2,8N]$ as in Section 2, now with $q=2$. Write $\lambda$ for the phase shift of $w$ relative to $v$ at the trial drift. It is fixed before the trial because $d\equiv A+1\bmod D$. Since $g/A\ge\eta/8$, the interval swept by $gU/A$ has length tending to infinity. The fraction of $U$ with
$$
 |gU/A-k|\le1/m_0,\qquad k\equiv\lambda\pmod\ell
$$
for some integer $k$ is at least $1/(\ell m_0)$ for all sufficiently large $P$. This follows by counting entire periods of length $\ell$ in the swept interval. Rounding gives (7) with this $k$, advancing the lower entrance by $k$ steps to align the phases. For $g<\eta A/8$ and equal entrance phases one may instead take $U$ uniform on $[2,3]$, so $g<\eta d/2$ and equal counts suffice.

For clarity, repeated tests can turn this observation into a concrete necessary pattern. In the first case use the uniform law on $[2,8N]$, in the second use $[2,3]$, and mix these two laws with equal probabilities independently at each of $B'$ successive trials. Keep $m_0=N$ as in Section 2 and take
$$
 B'=\lceil 32\ell N(2\log R+2)\rceil.
$$
Then (9) still applies with $B'$ in place of $B$. No extra cheap trials are required. For a specified initial pair of offsets, call a trial eligible if $g\ge\eta A/8$ or the two entrance phases agree. Conditional on the entire past, each eligible trial has probability at least $1/(2\ell N)$ of producing same-phase distance less than $\eta$ times one step, throughout the aligned segment. The phase comparison uses the usual shifted residues in the local coordinates. One may ignore initial pairs outside the label since the label is preserved.

For an initial pair the probability of avoiding success through at least $\lfloor B'/2\rfloor$ eligible trials is at most
$$
 (1-1/(2\ell N))^{\lfloor B'/2\rfloor}.
$$
Apply conditional expectation successively at the eligible trials, which are determined before the next random choice. A union bound over $R^2$ initial pairs makes the total less than one. Choose one successful parameter sequence for that union bound and place it physically by Section 4.

Consequently any two prescribed actual orbits obeying the assumed positive lower bound must have, on more than half these successive trials,
$$
 |v-w|<\eta A/8\quad\text{and distinct phases at entrance}. \tag{11}
$$
This statement is simultaneous over all earlier starts for which the lower bound holds over the tested interval. An arbitrarily small fixed positive threshold may replace $\eta/8$ in (11), by reducing the threshold used in the test. Thus repeated small gaps with the wrong phase are the residual obstruction to this particular method.

The test does not give a merger when the normalized distance is small. Even a same-phase distance tending to zero *after normalization* can grow in absolute size. The lower bound (5) illustrates this possibility at the exact visits used for the comparison. The observation windows and the lag bounds in (7)–(8) are finite, so a later meeting of the two starts is compatible with all the finite calculations.

## 7. A near-square-root approach before a large carry

A stronger restriction on the wrong-phase case uses the **preceding** block. Suppose that for a pair of starts $x,y$ of the same label, some $0<\eta<1$ satisfies
$$
 D_y(z)\ge\eta(s(z)+e)
$$
at every sufficiently late visit on the first trajectory, in every phase. Then, for every sufficiently large $M$ with $P$ as in Section 1, there is a segment to the right of $M$ on the two actual orbits with
$$
 \begin{aligned}
 &\text{length in steps}\ \ge \lfloor\sqrt{P/\log P}\rfloor,\\
 &\text{step lengths}\ =P+O_{b,\eta}(\log P),\\
 &\text{pairwise distance at corresponding times}\
      =O_{b,\eta}\big(\sqrt{P\log P}\,\log\log P\big),\\
 &\text{distinct phases at every corresponding time}.
 \end{aligned} \tag{12}
$$
These steps immediately precede the individual first crossings of one common boundary. In particular, if the same-phase relative liminf stays positive, the unrestricted relative distance must occasionally drop to order $P^{-1/2}\sqrt{\log P}\log\log P$ on a long actual segment. The assertion also explains why a proof relying only on closeness without inspecting the phases would need an additional argument.

**Proof.** Retain the list $S_0$ and the bounds on $R$ from Section 3. Write
$$
 H_0=C\sqrt{P\log P},\qquad B_0=\lceil C_1\log(2R)\rceil ,
$$
where $C,C_1$ are sufficiently large constants depending on $b,\eta$. First add an untested block with drift $A_0$ in $[2H_0,2H_0+D]$ in the required class modulo $D$. Its exponent is $k_0+(d_0+1-A_0)/D\gg_b P$. Every later test is therefore preceded by a block of width $b^{\Omega_b(P)}$. Use the same placement as in Section 4 with the parameter $H$ there replaced by $h-\lfloor H_0/(8D)\rfloor$. The least drift in this proof is at least $H_0$, so the prefix budget holds and the whole placement lies below $M+2M b^{-\lfloor H_0/(8D)\rfloor}$.

At each of $B_0$ trials, given previous drift $A$, take $U$ uniform on
$$
 [1+1/(8B_0),1+1/(4B_0)]
$$
and round $A/U$ down to $d\equiv A+1\bmod D$ as before. The total decrease is at most $B_0((2H_0+D)/(4B_0)+D)<H_0$ eventually, so $H_0\le d\le A\le 3H_0$. Every first-exit offset is at most $2P$ as before.

For a given pair of entrance offsets $v\le w$, put $g=w-v$. If
$$
 g\ge 200 b B_0 H_0, \tag{13}
$$
the interval swept by $gU/A$ has length $g/(8B_0A)\ge 8b$. Choose the phase shift $\lambda$ of the higher entrance relative to the lower one, determined in advance by $A+1\bmod D$. Counting complete periods, a proportion at least $\eta/(100b)$ of the $U$ have
$$
 |gU/A-k|\le\eta/32,\qquad k\equiv\lambda\pmod\ell
$$
for an integer $k\ge0$. Here $\ell\le b$ and we treat only pairs on the chosen label. Rounding changes $gU/A$ by at most $2PD/H_0^2=o(1)$ for fixed $C$. Hence $|g-kd|\le\eta d/16$ eventually. Over $k\le 3P/H_0$ steps from the lower entrance, the digit contribution is $O_b((P/H_0)\log P)$, at most $\eta H_0/16$ by the choice of $C$. All these steps stay below $P^2$ in the local coordinate, by the same first-crossing argument as in Section 2. The resulting two same-phase positions thus differ by less than $\eta d$, and both step lengths are at least $d$. This contradicts the assumed distance bound regardless of the ordering of the two starts.

Choose trial drifts by averaging over the pairs still satisfying (13) at all trials reached so far. Discard a pair as soon as (13) fails, or upon a successful same-phase approximation. Among the others a fraction at least $\eta/(100b)$ succeeds at each trial. Thus $B_0$ trials suffice by taking $C_1$ so large that $R^2(1-\eta/(100b))^{B_0}<1$. For the actual pair the second kind of discard is impossible, so some test has $g<200bB_0 H_0$.

Write $Y$ for its boundary, and $Q=b^k$ and $A$ for the preceding width and local drift. At positions $Y-r$ with $1\le r\le P^2$ the step length equals
$$
 A+Dk-s(r-1)=P+O_{b,\eta}(\log P),
$$
by complementation and $A+Dk=d_0+Dk_0+O(B_0)$. Each of the last $\lfloor\sqrt{P/\log P}\rfloor$ visits before the entrance lies in this range: the preceding block has width much larger than $P^2$ and all steps in it are at most $2P$. Both original starts are below the preceding block. Reading corresponding visits backwards, the distance increases by at most $O_{b,\eta}(\log P)$ per step. This proves the size estimates in (12). Equal phases at any of these pairs would violate the assumed lower bound since the two positions are $o(P)$ apart and their steps are asymptotic to $P$. This proves the phase assertion. $\square$


## 8. A polynomial relative bound by processing the tuples separately

One can use a different trial count when only a close **pair** is required, even from a longer tuple. This improves the relative rate to a power saving. It does not retain the simultaneous alignment of all $q$ members of Theorem 1.

**Theorem 3.** Take $M,h,P=b^a$ as in Section 1 and put $p=57D$, $H_1=P^{2/3}$. For every sufficiently large $M$ the following statements hold in
$$
 M<z<M+2M b^{-\lfloor H_1/(8D)\rfloor}. \tag{14}
$$

* For any two prescribed starts up to $M$, visits on their orbits can be paired for $\lfloor P^{1/3}\rfloor$ consecutive steps so that the distance divided by the step at either position is
$$
 O_b\big(P^{-1/3}(1+a)^{2(p+1)}\big).
$$
If they are on the same label these visits can be taken in the same phase unless the pair is already close with different phases immediately before a chosen carry, in the precise sense of the first case below.
* For each label of period $\ell$, all its starts up to $M$ can be partitioned into at most $\ell$ sets such that **each pair in the same set** has visits in the same phase throughout $\lfloor P^{1/3}\rfloor$ consecutive steps with
$$
 \frac{D_y(z)}{s(z)+e}
 \ll_b P^{-1/3}(1+a)^{2(p+1)}. \tag{15}
$$
The stronger estimate using the actual paired distance in the numerator and either orientation holds as well. In particular one pair among any $\ell+1$ fixed starts on this label recurs arbitrarily late, giving this bound in every phase along a subsequence. A common placement works for the entire statement, though the successful block can vary between pairs. For $b\ge11$ the exponent parameter $p$ may be replaced by $4D$, using the initial exponent and sparse estimate of [ModularWords, Section 4](ModularWords.md).

**Proof.** Use the initial image $S_0$ of Section 3. Reserve a budget of
$$
 B_1=R^2+1=O_b((1+a)^{2(p+1)})
$$
trials. Keep one obligation per distinct pair of initial offsets and propagate every offset through all future blocks, keeping even those whose pairs are already treated. A block exit at a power of $b$ keeps the label when the new drift is congruent to the old drift plus one modulo $D$, since that power is one modulo $m$. Choose an untested block after $S_0$ with drift $A_0$ in $[2H_1,2H_1+D]$ in the required residue class. Each subsequent trial with previous drift $A$ may choose **any**
$$
 \frac{A}{1+1/(4B_1)}\le d\le\frac{A}{1+1/(8B_1)},\qquad d\equiv A+1\bmod D. \tag{16}
$$
The interval length tends to infinity. All drifts stay between $H_1$ and $3H_1$ by the bound on total loss in Section 7. Every test has a preceding block of width $b^{\Omega_b(P)}$. The placement proof there with $H_1$ in place of $H_0$ gives (14), since the initial exponent is $O_b(a)$ and $B_1=o(P)$. All entrances are still below $2P$. No assertion about the phases depends on later choices: the residue of each local drift is already determined by the preceding drift and the number of blocks.

At each trial select any untreated pair whose current entrance phases agree or whose current offset difference is at least $200bB_1H_1$. If there is no such pair, reserve this trial as the final one and stop the selection. Write the selected offsets as $v\le w$ and $g=w-v$. There are two cases.

**Small entrance difference.** Suppose
$$
 g<200 b B_1 H_1 .
$$
Any choice in (16) is allowed. Use the last $\lfloor P^{1/3}\rfloor$ visits of each orbit before its entrance, paired backwards from the respective last visits. At a preceding position $Y-r$ with $1\le r\le P^2$ the step is
$$
 A+Dk-s(r-1)=P+O_b(a+B_1),
$$
where $k$ is the preceding exponent. This holds by complementation, as in Section 7. The selected visits are all in this range by the $2P$ bound on steps in the preceding block and its much larger width. At corresponding updates the **common term $A+Dk$ cancels**, leaving a difference at most $O_b(a)$. Hence the paired distances are at most
$$
 g+O_b(P^{1/3}a)=O_b(B_1 P^{2/3}).
$$
Step lengths are asymptotic to $P$. The entrance phases coincide exactly when the corresponding phases of these earlier visits coincide, by invertibility of doubling modulo $m$. In this case the chosen visits precede the test block. They are genuine visits on the original orbits. The argument only uses that both trajectories traverse the preceding block and have the indicated exits from it.

**Large entrance difference.** Suppose $g\ge200 b B_1 H_1$. As the real variable $U$ ranges over $[1+1/(8B_1),1+1/(4B_1)]$, the interval swept by $gU/A$ has length at least $8b$. For starts on one label choose an integer $k'$ in this interval such that
$$
 2^{k'}(v+d)\equiv w+d\pmod m .
$$
The residue of $d$ is fixed, so this prescribes just one class modulo $\ell$. For starts on different labels any integer suffices. We can choose $k'$ in the middle half of the interval, and then round $g/k'$ to the nearest allowed drift in (16). The middle-half margin in $U$ gives a margin of order $H_1/B_1$ in $d$, tending to infinity. Thus the rounding error is at most $D$. We get
$$
 k'\le 3P^{1/3},\qquad |g-k'd|\le Dk' .
$$
Advance the lower entrance by $k'$ steps, then advance both trajectories another $\lfloor P^{1/3}\rfloor$ steps. All positions stay below $P^2$ in the local coordinate. The difference is $O_b(P^{1/3}a)$ including the actual digit contributions, and steps are at least $H_1$. This gives the desired relative estimate and the prescribed phases.

After treating the chosen pair, mark its obligation as complete and propagate all offsets through the chosen block by ordinary first exits. The offsets and phases are allowed to change under this propagation. At most $R^2$ obligations can be marked. Every marked pair on one label has the required same-phase visits: the small-difference case was selected only for equal phases, and the other case corrected the phases. For the final trial take any drift in (16). Every remaining pair has a small difference and unequal phases. Use the pre-carry estimate simultaneously for them, giving the first assertion. Partition each label by the actual phases at this final entrance. Any two starts in a part either supplied the same initial offset and hence have identical tails, or their pair was already marked because an unmarked pair has different phases here. This proves (15) as well. The relative drift loss per trial is only $O(1/B_1)$, which makes separate treatment affordable. $\square$

The distinction between the two cases is essential for prescribed pairs. Long pre-carry stretches with different phases are compatible with an arbitrarily late failure of same-phase coalescence. Even for the matching pairs in (15) the absolute gaps in the proof can tend to infinity. No upper bound on a meeting time follows.

The [exact finite checks](verify_spacing.py) test the reciprocal-drift approximation, prefix placement, first-exit rank descent, phase correction and both sides of the carry in Theorem 3. They do not establish an asymptotic lower bound for a hypothetical counterexample.
