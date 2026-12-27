# Many independently assignable sites in a single interval

Keep [ParallelWords](ParallelWords.md). Fix a sufficiently large base $b$, a drift $e\ge0$, and a progression $a+D\mathbb Z$ with $D=b-1$ giving one phase on a nonzero label $\mathcal R$ of length $\ell$. Use arbitrary future meeting times. Write $p(L)$ for the number of distinct consecutive words of length $L$ of a finite-valued invariant restricted to this progression.

**Theorem (hand proof candidate).** For every sufficiently large $L$ there is a set of sites $S\subset[0,L)\cap\mathbb Z$ with
$$
                |S|\gg_b\frac{L}{\sqrt{\log L\,\log\log L}}         \tag{1}
$$
such that every assignment of meeting classes on the label to these sites is realized by $x+Di$, $i\in S$, at arbitrarily large $x\equiv a\bmod D$. In particular, if an invariant is nonconstant on the label, then
$$
              \boxed{\qquad
        \frac{L}{\sqrt{\log L\,\log\log L}}\ll_b
                       \log p(L)=o_{b,e}(L).
                     \qquad}                                       \tag{2}
$$
In contrast to the squared logarithmic spacing of ParallelWords, (1) need not give an arithmetic progression inside the set of indices. The site set is fixed **before** assigning the classes. The upper bound in (2) is from [PhaseWords](PhaseWords.md) and is consistent with the lower bound.

We group many sites together during the initial carries of ParallelWords. An auxiliary random choice of the translations, common to all sites, controls the loss of distinctions within each group. It will be made deterministic before any assignments are programmed. No distribution hypothesis is made on iterates of a digital river.

## 1. A variance estimate for the random addition

For an integer $g>0$ let $\xi_g$ be the change of digit sum on adding $g$ to independent uniform digits, as in [CarryProcess](CarryProcess.md). Its expectation is zero. We will use
$$
                         \mathbb E\xi_g^2\ll_b\log(2+g).             \tag{3}
$$
Indeed $\xi_g=s_b(g)-D\sum_{i\ge1}I_i$, where $I_i$ indicates a carry into position $i$. For $j>i$, the dependence of $I_j$ on the digits below $i$ factors through $I_i$. Changing that one incoming carry can affect $I_j$ only if it propagates through all $j-i$ digits, an event of probability $b^{-(j-i)}$. Thus $|\operatorname{Cov}(I_i,I_j)|\le b^{-(j-i)}\operatorname{Var}(I_i)$. The sum of the individual variances is $O_b(\log(2+g))$ since there is a geometric tail above the highest digit of $g$. Summing proves (3).

Start a signed gap at $g>0$, using fresh independent digit sequences at each step, and stop at the first deviation of at least $g/2$ from its initial value. This stopped process is a martingale. Before stopping its conditional increment variance is $O_b(\log(2+g))$. The second moment of its total change over $l$ steps is the sum of expected conditional variances. Hence
$$
     \Pr(\text{stop by step } l)\ll_b l\log(2+g)/g^2 .               \tag{4}
$$

## 2. The initial groups

Let $r$ be a large integer. Use powers and lengths
$$
 B=b^{\lceil30\log_b r\rceil},\qquad
 G=2D b^{\lceil48\log_b r\rceil},\qquad
 g=D\lceil C_b\sqrt{r\log r}\rceil
$$
with $C_b$ sufficiently large. There are $2^r$ groups, numbered $0\le i<2^r$. In each place the initial residuals for (3) of ParallelWords at
$$
                  (i+1)G+c_0+v g+D U_0 ,
        \quad 0\le v<\lfloor G/(10g)\rfloor,\quad
                       U_0\in[0,B)\cap\mathbb Z .                    \tag{5}
$$
Here $0\le c_0<D$ gives the required residue. Unused groups may later be discarded. All physical positions have the prescribed residue when the residuals in (5) are used as $R-1$ in LocalTargets.

We use consecutive translation pairs **starting with** the top index $N=b^{q+1}-1$ of [LocalTargets](LocalTargets.md). They need not avoid multiples of $b$. In fact no two integers strictly above $b^q+1$ have the same result on deleting whole trailing zero digits, since multiplying either by $b$ exceeds $N$. Their prescribed translations can be copied to the smaller indices in their families. None is a power of $b$ and none belongs to the family of $b^q+1$. We use this permission only for preliminary translations fixed independently of the growing inner drift. After all preliminary work, use free pairs avoiding multiples of $b$ for the final assignments, before the credit at $b^q+1$. Any copied translations later have total cost bounded at fixed $r,b$ and are absorbed in the $O(\log d)$ errors there as $d\to\infty$. They cannot exhaust a positive-index residual with a fixed positive multiple of $d$ remaining. We may take $N=O_b(2^r G)$, with a sufficiently large implied constant, independent of all phase choices.

### Storing each bit with the same digit sum

Make $r$ splits by (5) of ParallelWords with its width parameter now $G$ and its number of groups $2^r$. Make the following modifications. Use one high digit at either position $p_j$ or $p_j+1$ to store bit $\sigma_j$ at level $j$, with value $b^{p_j+\sigma_j}$. All earlier letters have weight one each. In the splitting pair first apply the formula of ParallelWords, which inserts $\sigma_j D b^{p_j}$. Add $b^{p_j}-1$ to the second translation. This changes the new letter to $b^{p_j+\sigma_j}$ and subtracts one on the low part. Before the pair, with $j-1$ earlier letters, subtract $D\lfloor(j-1+\delta)/D\rfloor$ in both translations, so that their total digit contribution $j-1+\delta$ per step reduces to a common number in $[0,D)$. These changes preserve the translation congruences.

In addition to these deterministic shifts add $D U_l$ to the translation at the end of step $l$ for $1\le l\le2r$. All $U_l$ including $U_0$ are independent uniforms in $[0,B)\cap\mathbb Z$, used simultaneously at every site. They are independent of the intended word. The first perturbation in a pair changes the intermediate test value $u$ in (5) of ParallelWords by $D U_l$. The second changes its final low value by $D U_{l+1}$. The threshold and high exponent are kept fixed. Both changes together and the ordinary digit sums cost $O_b(B+r)$ in the error of the group center per pair, since $s_b(x)=O_b(r)$ for the low parts of size $O(2^r G)$. Including the within-group offsets in (5), the total error is at most
$$
                         G/10+O_b(rB+r^2)<G/4 .
$$
The proof by induction on the successive tests in ParallelWords applies. In particular the high bits are fixed by $i$ and are common to its entire group. At the end all low parts lie within $G/4$ of $2^r G$.

## 3. Distinctions retained within groups

For two sites of the same group with current gap $z$, their difference after the next step is the previous difference plus the difference of their digit sums. At each of the first $2r$ inputs, the smaller site's last digits modulo $B$ are uniform conditional on the history **before the most recent common addition** $D U_l$. This holds even if that addition was at the first update of a splitting pair. Indeed it is an actual translation by $D U_l$, the current gap does not depend on $U_l$, and $D$ is prime to $B$. The history in this assertion need not include the current positions after translation.

Deterministically the change in any gap inside a group over this whole part is $O_b(r^2)$. The ordinary low digit sums are $O_b(r)$; at an intermediate large power both sites are on the same side and the common high terms cancel by the two identities of (5) in ParallelWords. Thus a gap initially exceeding $C'_b r^2$ never deviates by half, for a large fixed $C'_b$.

For an initial gap $z\le C'_b r^2$, couple it until its first deviation by half to (4). Use the uniform residue of the smaller site for the low digits and extend it independently upwards. There is agreement unless the current gap causes a carry above the residue interval of length $B$. Up to the stopping event its conditional probability per step is at most $2z/B$. Consequently the probability of a deviation by half is at most
$$
                    C''_b\,r\log(2+z)/z^2+4rz/B.                   \tag{6}
$$
This argument is for one pair at a time. Joint independence of different pairs is unnecessary.

Delete a site if any of its gaps in the group has deviated by half. For each site sum (6) over $z=jg\le C'_b r^2$ with at most two partners per $j$. The first terms sum to $O_b(r\log r/g^2)$, and the sum of the second terms is $O_b(r^5/B)$. Make the deletion probability smaller than $1/(100\ell^\ell)$ by choosing $C_b$ large and then $r$ large. In particular, all retained sites in a group have low parts separated by at least $g/2$. We will use several copies of the same site set. Choose one deterministic realization with the total deleted fraction below this same bound, possible by the expectation estimate.

## 4. A second set of splits

To preserve the gap estimate, subtract $2^rG-2G$ **in the second translation of the very last pair of Section 2**. This brings the entire set of low parts back near $2G$. It changes none of the differences or the high letters, as the preceding bounds verify positivity and room below $b^{p_r}$. Thus the low parts are between $G$ and $4G$ without a further update.

Choose a positive multiple $g'$ of $2D$ between $g/10$ and $g/8$. Take a grid of step $g'$ and $2^{r'}$ bins, where $r'=O(\log r)$ is least with $2^{r'}g'\ge 8G$. Translate the low coordinates by a common multiple of $D$ in $[0,g')$, again incorporated in the last translation of Section 2. No bin contains two retained sites of a given group. The intended thresholds will be at integer multiples of $g'$, so discard sites within $C'''_b(\log r)^2$ of any bin boundary. Averaging over the common shift gives an additional deleted fraction $O_b((\log r)^2/g')=o_b(1)$. Fix a shift with at most this loss.

Use another $r'$ splitting pairs. For a current range of $2^l$ bins divide it at the middle grid boundary. As before add $w=2^{l-1}g'$ to the lower half, by taking $\lambda=b^{p_j}+w/D$ at the new digit position $p_j$. The common upper endpoint of the range is always $2^{r'}g'$ and the threshold for this pair is $2^{r'}g'-w$. Store the new bit at $p_j$ or $p_j+1$ as in Section 2. The translations again reduce the common digit weight to $[0,D)$ at each step. No random additions are needed here. Every low number and every small difference entering a digit sum in the split is $O_b(G)$ and hence has digit sum $O_b(\log r)$. The accumulated error, including the tests, is at most $C'''_b(\log r)^2$ for sufficiently large fixed $C'''_b$. Thus each retained item stays in its assigned half through all divisions. At the end the $r+r'$ high letters distinguish **every** retained site.

### Reading and removing the letters

Write $n'=2^{r+r'}$, choose $M'=D(n'+1)^{10}$ and choose the digit positions as in ParallelWords, Section 1, with $n',M'$ in place of $n,M$. These choices can be made before the random steps. They give room for the additional grid shifts and the following mask. With $h_j=(M'/D)2^{r+r'-j}$ use
$$
        A=\sum_j(b^{h_j+1}-b)b^{p_j},\qquad
                    B_0=\sum_j b^{p_j}.
$$
At position $p_j$ adding the mask to the stored digit gives weight $D h_j+1$ when $\sigma_j=0$, and weight one when $\sigma_j=1$. Use translations $A,-A+M'-(B_0-(r+r'))$. Both are multiples of $D$. The harmless $r+r'$ restores the required congruence. After these steps the letters are $\sigma_j D b^{p_j}$ and the low part is $(i'+1)M'+O_b(G+r)$, where $i'$ is the integer read from the complementary bits as in (6) of ParallelWords. The error includes the previous low part. Remove the letters by (8) there. Each removal costs $O_b(r+\log r)$, so the final errors are $O_b(G+r^2)=o(M')$. The distinct sites can now be assigned one by one by LocalTargets. The remaining $O_b(2^rG)$ steps incur a total of $O_b(2^rG\log(n'M'))=o(M')$ on the still unassigned items. This gives the same noncollision guarantee as in PhaseWords.

## 5. The same sites for every word

Take $\ell^\ell$ copies using disjoint consecutive batches of $\lfloor 2^r/\ell^\ell\rfloor$ groups each, ignoring unused groups. In each copy use the same relative indices $(i,v)$ from (5). Keep only sites retained in **all** copies. The union of the two deletion estimates, with the first fraction below $1/(100\ell^\ell)$ and the second arbitrarily small at this fixed base, leaves at least half the sites of one batch. All this was chosen independently of the prescribed word. The spacing of the initial positions in the physical interval is exactly that in (5) up to reversal, and their common shift makes no difference to the site set.

Use one fixed target for each permanent class, and allocate the copies to every assignment of inner representative phases to the targets as in PhaseWords. The previous section lets us give each retained site its own correction. All the preliminary translations are bounded independently of the large inner drift at fixed $r$. [LocalTargets](LocalTargets.md) now realizes the word in one of the prepared copies, arbitrarily far out.

The span in units of step $D$ is at most $L_r=2^{r+1}G/D$ and the number of retained sites is $\gg_b 2^r G/g$. Since $\log L_r\asymp_b r$ and $L_{r+1}/L_r$ is bounded at the fixed base, choosing the last $r$ with $L_r\le L$ proves (1). The two binary choices at every retained site give the lower bound of (2). The upper bound is the local meeting argument of PhaseWords. $\square$

The [tests](verify_dense_sites.py) use exact finite additions for the variance formula and the change to equal-weight letters, and symbolic positions for the simultaneous splits.
