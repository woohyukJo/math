# Sparse local tests and a nested chain of tiles

Fix a sufficiently large base $b$, a nonzero doubling label of period $\ell$ and the cyclic group $G=\mathbb Z/\ell\mathbb Z$ of phase indices. Use the experiments and compatibility condition of [SharedColors, Section 1](SharedColors.md) with any fixed $\eta,M,l$. An experiment can specify meetings among representatives of several origins at the same local drift. Compatibility with $T$ requires one coloring in $|T|$ colors respecting the meetings and assigning distinct colors to each translate of $T$ at each origin.

Let $r_*$ be the constrained minimum rank in [TileRanks](TileRanks.md). It bounds the number of permanent classes throughout this label for all external drifts. Its divisibility by $\ell$ now holds by [DenseTables](DenseTables.md).

**Theorem.** There is a fixed $K$ such that for every sufficiently large integer $n$ the exponents
$$
                           n\le p\le b^n                            \tag{1}
$$
can be assigned tiles $T_p$ with the following properties after deleting at most $K$ exponents.

* The tiles are nested in increasing order of $p$. In particular there are at most $\ell-r_*+1$ consecutive pieces of constant tile in the retained order.
* Each has size at least $r_*$. They contain a common independent set in the graph at $C$ of [LeadGraph](LeadGraph.md) of size at least $\sup_e N_e(\mathcal R)$.
* Every experiment at each retained $p$ is compatible with $T_p$.

The tiles can vary between the windows (1). The theorem does not assert they are the particular tile of size $r^\dagger$ in SharedColors. Its advantage is the bounded deletion count in **every** window and the allowance for experiments supported on sparse sequences of powers.

## 1. How to apply the theorem

At each exponent mark as impossible each proposed tile failing at least one experiment or one of the necessary conditions in [CyclotomicRanks](CyclotomicRanks.md). The theorem requires a nondecreasing chain under inclusion through the remaining possibilities, at a cost of at most $K$ skips. This is a finite test for any given window and list of experiments.

For example suppose at an unbounded collection of windows one can find $\ell$ successive disjoint groups of exponents, with a number of occurrences tending to infinity **in each group** of the following tests: for each prime power $\pi^j\mid\ell$, a collision of two indices at one origin whose difference has additive order $\pi^j$. The occurrences may have different parameters within fixed bounds. Then $r_*=1$ and there is one class at all drifts. Indeed if $r_*\ge2$, at most $\ell-2$ changes of tile are possible. Some group retains a constant tile and includes all the tests after the deletions. By (3) of CyclotomicRanks that tile has size one, a contradiction.

The same conclusion follows if for each required prime power there is a sequence of realizing exponents of bounded multiplicative gaps. For a common bound $A$ on the ratios of consecutive terms, split (1) into $\ell$ consecutive groups of comparable logarithmic length. Each contains at least $\log(b^n/n)/(\ell\log A)-O(1)$ terms of each sequence, taking $A>1$. These sequences need not have positive density.

There is also a converse sparsity bound. If at each exponent in a set $S$ all compatible tiles have size at most $s<r_*$, then
$$
                 |S\cap[1,X]|=O_b(1+\log_b^* X),                    \tag{2}
$$
with dependence on the fixed experiment parameters. Indeed each interval (1) contains at most $K$ such exponents. In particular a test that forces only a singleton tile on a set growing faster than (2) proves the meeting criterion. This applies to conditions on the colors of several origins, even when no single origin directly exhibits every phase difference.

## 2. The common natural images

Put $D=b-1$, $H=Dh$, $J_h=b^h+H-C$ with $C$ the raised coefficient. Take
$$
                        X=b^{4b^n},\qquad \lambda X/4\le h\le X
$$
where $0<\lambda<1$ is a strict lower bound on the lower density of regular heights. At such a regular height the natural images
$$
       V_h(a)=A_{\mathcal R}\big(a,(J_h-a)/D\big),\qquad
                       a\equiv 1-C\bmod D
$$
for $1\le a\le\sqrt X$ are nested increasingly with $a$ by the last-subblock inclusion of [ExitTiles](ExitTiles.md). All offsets are $H+O_b(\log X)$, with distinct phases $x+2-C$ indexed by $G$. These facts follow from the coverage at $C$ and the first-offset formula in LeadGraph. Throughout
$$
                      c_0\log_b(2X)\le a\le\sqrt X
$$
all these ranks are at least $r_*$ by the defining lower bound of TileRanks with its fixed $c_0$. At a fixed smaller compatible $a$ greater than a drift attaining the maximum permanent count, the phases contain the independent set in the statement, except on $o_b(X)$ heights by LeadGraph and [ExitCertificate](ExitCertificate.md).

Discard another $o_b(X)$ heights so that simultaneously for all $2\le d\le\sqrt X$, $d\equiv2-C\bmod D$, the exit at
$$
                    b^k,\qquad k=(J_h-d+1)/D
$$
under $T_d$ acts injectively on $V_h(d-1)$. This is the fixed-domain argument of [PhaseRouteSampling, Section 3](PhaseRouteSampling.md), also valid with $d-1$ itself as the lower drift: at drift $d-1$ use the domain below $b^{3X}$, including its natural inputs at the tested exponent, and count strict drops of rank from $k$ to $k+1$. There are only boundedly many per drift. The upper bound on colors in ExitTiles, Section 2, uses $V_h(d+D-1)$ to bound the number of distinct exits at drift $d$ on the whole label below $b^{k-1}$. Take the natural images up to $\sqrt X+D$ if needed for this upper bound.

For $P=b^p$ use the drift interval
$$
                            P/(4M)\le a\le4MP .                     \tag{3}
$$
We may increase $M,l$ and decrease $\eta$ so a one-origin example exists at every large $p$, for instance [LinearRows](LinearRows.md) with coefficient $b$ and origin zero. This strengthens the conclusion. Discard the first $k_0=O_{b,\eta,M,l}(1)$ exponents of (1) so that (3) lies in the lower rank range, every offset error is at most $\eta P/8$, and the prefix adjustments below fit. This works since $\log_b X=4b^n$, $P\le X^{1/4}$.

Label each remaining $p$ by the phase set at the first compatible $a$ in (3). This is a nested chain of subsets of $G$. Call a scale irregular if the natural image changes **within** (3). For any one height there are at most $J_0=O_{b,M,\ell}(1)$ irregular scales: each of at most $\ell-1$ increases can lie in only $O_{b,M}(1)$ of the intervals (3). At a regular scale with subset $T$, taking $d-1,d+D-1$ both in (3) gives injectivity on that image and at most $|T|$ colors on all the representatives.

## 3. Excluding a whole block of bad scales

For a nonempty candidate $T$ set $r=|T|$. A bad exponent for $T$ has some experiment not compatible with it. This includes every exponent for a nontile since a compatible coloring even at one origin would give a tiling complement. Choose a witnessing experiment at each bad exponent, independently of $h$.

At one selected bad exponent, use the two sets of digits of [SharedColors, Sections 4–5](SharedColors.md). For clarity we check why the digit choices still work without a prescribed common upper rank. Put $W=b^lP^2$, $W'=b^r W$, $U=\lfloor H/W'\rfloor$. Use copies placed at $UW'+vW$ with $v=1,b,\ldots,b^{r-1}$. For the experiment's drift $d_0$ take
$$
                          d=d_0-1-s_b(U).
$$
Prescribe the lowest digit of $U$ to ensure $d\equiv2-C\bmod D$. The bounds $P/M\le d_0\le MP$ and $s_b(U)=O_b(\log X)$ ensure $d-1,d+D-1$ are in (3), by the choice of $k_0$. All these locations and copies are below $b^{k-1}$.

For fixed $U$ the partition by the exits of all representatives in all copies can only coarsen as $h$ increases. Restrict attention to heights eligible for this $T$ at this regular scale, including the preceding exclusions. At each there are at most $r$ parts. The restricted partition thus changes at most $r-1$ times, even if the eligible heights are not consecutive. At least one copy has no change between any of its eligible heights. If it contains none, its interval gives a direct exclusion. Otherwise choose an origin $Z$ in it and a residue $j_0\bmod\ell$ witnessing that $T-j_0$ does not have distinct colors.

Now prescribe a fixed number of high digits below $U$ to place $H-UW'-vW$ in $Z+[\eta P^2/4,\eta P^2/2]$, and a fixed number around place $p$ to choose the row $j\equiv j_0\bmod\ell$ and the remainder in $[\eta P/4,\eta P/2]$, as in SharedColors. If this choice succeeds, the row condition forces two members of $V_h(d-1)$ to have the same exit. Thus it excludes $T$ at every eligible regular scale. Choices depend only on the high digits already seen. All digit positions fit in the full interval $0\le H<b^{\lceil\log_b(DX+1)\rceil}$.

For any predetermined set of $s$ bad exponents for $T$ retain $\gg_{b,\eta,M,l,\ell}s$ with disjoint digit positions. Under independent uniform digits on that full interval each exact word has a fixed positive conditional probability given the higher digits, including when prescribed arbitrarily after an earlier mismatch. Both words of a test have to match. As in SharedColors the success indicators on the retained exponents are independent. Hence the number of eligible heights on which **all** the selected scales carry subset $T$, allowing up to $J_0$ irregular scales, is
$$
                         O(X)\exp(-\epsilon s)                      \tag{4}
$$
for some fixed $\epsilon>0$. Indeed there can be at most $J_0$ successes among the retained tests, and the binomial tail with this fixed cutoff satisfies the stated bound. The constants are uniform in the predetermined set and the finitely many candidate subsets. The counting uses an upper bound on all words, so there is no assertion of independence after restricting to the progression $D\mid H$.

## 4. Choosing intervals without paying for their locations

There are finitely many strictly increasing chains of nonempty subsets of $G$, regardless of the number of exponents in (1). Some chain $T_1\subsetneq\cdots\subsetneq T_t$, with the endpoints of its pieces unspecified, occurs on at least $cX$ eligible heights for a fixed $c>0$. Here we have removed only $o_b(X)$ from at least $\lambda X/2$ regular heights. All its subsets contain a common independent set of the claimed size, using any one of the realizing heights.

Starting at the first retained exponent of (1), cut just after the $s$th bad exponent for $T_1$. From the following exponent cut just after the $s$th bad one for $T_2$, and continue. Stop if a cut is impossible. The proposed cut positions are deterministic functions of the chain, not of a particular realizing height.

If all $t$ cuts exist, every realizing height has some stage $i$ for which its actual $i$th piece lasts at least through the proposed $i$th cut. Indeed the last piece ends at the far end of the whole window. At the **first** such stage, the preceding piece ended before its proposed cut, if there was a preceding piece. Thus every exponent in this proposed block carries $T_i$ at that height. Apply (4) and sum over at most $t$ choices. For $s$ fixed sufficiently large this contradicts the $cX$ heights.

Hence a cut is impossible. Assign the preceding proposed blocks their stated subsets and the full remainder the subset of the first impossible cut. At most $ts$ bad exponents must be deleted. Every retained subset is then a tile. Including the first $k_0$ deletions proves the theorem. If the last possible cut leaves no remaining exponents the same prescription just omits the empty piece. $\square$

The [integer checks](verify_sparse_colors.py) include the deterministic cutting argument for different actual endpoints, applications of the prime-power test, and the count of irregular scales. The theorem supplies necessary restrictions. An unbounded supply of incompatible experiments remains to be proved.
