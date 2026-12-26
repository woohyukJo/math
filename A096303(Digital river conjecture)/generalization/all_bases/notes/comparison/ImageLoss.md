# Counting successors instead of all high records

Use [LayerCounts](LayerCounts.md) and [LogStarBound](../rivers/LogStarBound.md) at a sufficiently large base $b$. Fix the minimal rotation orbit under consideration and write $c$ for its first exact unit-speed coefficient, $u$ for the size of the orbit, $v=C-c$ and $J=J_*$ for the simultaneous allowance. Use $B=b^n$. The coefficients of interest are $c+k$, $0\le k\le\min(2,v)$. All constants in estimates as $n\to\infty$ may depend on the base.

**Theorem.** At $k=2$ there is a fixed positive integer $p_b$ such that, uniformly for $b-2J\le d\le b$,
$$
                  \sum_{n\le H}M_{2,n}(d)
                    \ll_b H(1+\log H)^{p_b} . \tag{1}
$$
Here $M_{k,n}(d)$ counts the intermediate terminal positions in $[JB,(d-J)B]$ at time $dB$, from nonnegative exact paths starting at any time with height at most $(n+1)^{12}$ and remaining below $dB$.

In particular, for the original river at drift $e\ge0$, put
$$
 H_X=1+\log(2+e+\log_b^* X).
$$
For every sufficiently large base the number of meeting classes represented by permitted starts up to $X\ge1$ satisfies
$$
             \boxed{\quad R_b(e;X)\ll_b (1+\log H_X)^{p_b} .\quad} \tag{2}
$$
There is no exit assumption. This improves the bound $O_b(H_X)$ of LogStarBound when $H_X$ is sufficiently large. The power $p_b$ in this proof can be large. The estimate does not establish finiteness.

We will use the following conventions from LayerCounts. At the cut $jB$ of a longer path at $c+k$, a high record is a first hit by the deadline, or a miss with $x(jB)\ge(j-1)B+JB/b$. A low cut includes an initial entry later than the cut. With starting height at most $JB/b$, high records at $j\ge2$ project to the set $\mathcal H_{k,n}$ of single-cell records from entries of height at most $n^{12}$. Projection includes the final cut, by taking the last nonnegative portion above $(j-1)B$. Each projected record fixes the rest of the path once the index is given. Hits have bounded lead and overshoot. A recorded hit and the actual position at the deadline are distinguished throughout.

## 1. Only a bounded average number of large misses at $c+1$

Take $k=1$ and write $L_{1,n}$ for the number of predecessor records in LayerCounts, (6), which occur before a low cut at this mesh. Include the transition to the last cut if that is low. The proof of that inequality still applies, since a high-to-low transition at any regular cut cannot be high-to-high when used at cut two. In particular $\sum_{n\le H}L_{1,n}=O_b(H)$.

For each fixed $\epsilon>0$, the number $A_n(\epsilon)$ of misses $[e]\in\mathcal H_{1,n}$ with $e\ge\epsilon B$ satisfies
$$
                        \sum_{n\le H} A_n(\epsilon)\ll_{b,\epsilon} H . \tag{3}
$$
In fact
$$
              A_{n+1}(\epsilon)\le u+b L_{1,n}+ A_n(b\epsilon).
$$
The larger target is $bB$, and a high endpoint there has height at least $JB$. If cut two is low, reducing the coefficient at that cut gives at most $u$ outcomes by LayerCounts, Section 2. If cut two is high and there is a subsequent low cut, charge the last high record before the first low cut and its index. Otherwise the final cut is high at the smaller mesh as well. Its projection is a miss with the **same** deficit, which is at least $b\epsilon B$. The recursion proves (3) after a fixed number of iterations, since $A_n(\epsilon)=0$ at $\epsilon\ge1$.

We need a version for a longer path at $c+1$ with initial height at most $JB/b$. Take $b-2J-4\le d'\le b$ and consider endpoints at $d'B$ of height at least $(J-3)B$. A first hit of $d'B$ by its clock has only a bounded number of pairs, hence also a bounded number of actual values at that clock. For the other outcomes, apart from at most
$$
                    u+bL_{1,n}+A_n(\epsilon) \tag{4}
$$
distinct values, the endpoint differs from $d'B$ by at most $\epsilon B+1$. Indeed the preceding argument works verbatim, using a projection only in the final high case. In the cut-two low case the terminal requirement after reduction exceeds $(2+3(c-a_0))B+O_b(n)$, and at least two cells remain. This explains the same bound $u$ even with the reduced horizon. The contribution of hits is bounded independently of (4).

## 2. Taking one image at $c+2$

Suppose $v\ge2$. At $k=2$ let $G_n$ be the partial function on $\mathcal H_{2,n}$ given by a regular signed transfer, defined when the next record is high. It suffices to keep edges realized between successive high cuts at indices $j,j+1$, $j\ge2$, of paths as above, including the final high cut. The local formula in LayerCounts, Section 1, gives the same function at each index and rules out an edge from any record realized immediately before a low cut. Write
$$
 \rho_n=|\operatorname{im}G_n|,\qquad
 Z_n=\rho_n-|\operatorname{im}G_n^2|\ge0.
$$
There are at most $Z_n$ elements in $\operatorname{im}G_n$ without a successor. Indeed the second image is obtained from the first by applying $G_n$ to its elements in the domain.

We claim that for the power in [BoostedShift](BoostedShift.md),
$$
 \rho_{n+1}\le |\operatorname{im}G_n^2|+C_b(1+\log n)^{p_b}+C_b E_n,
 \qquad E_n=1+L_{1,n}+A_n(\epsilon), \tag{5}
$$
where $\epsilon$ is half the constant $\epsilon_b$ in that note. The crucial point is to count the images of the larger-scale records, not their number before the next transfer.

Take witnesses for all records in $\mathcal H_{2,n+1}$. On dividing the interval into cells of length $B$, first consider those high at all three cuts $2,3,4$. Their records at four belong to $\operatorname{im}G_n^2$, so there are at most $|\operatorname{im}G_n^2|$ different final records in this case. Applying the partial function $G_{n+1}$ to them cannot increase their count.

Otherwise choose a low cut $j\in\{2,3,4\}$. Remove $jB$ from time and $(j-1)B$ from position on the last nonnegative portion in the new coordinates. The coefficient is $c+1$ and the remaining horizon is $d'B=(b-j)B$. The proof in LayerCounts, Section 2, uses only the low condition, the digit translations and the number of remaining cells, all of which also hold for $j=4$. In particular a hit of the original target is excluded because the shifted height stays at most $d'B+O_b(n)$. The terminal requirement in the new coordinates is at least $(J-3)B$, so (4) applies.

All but $O_b(E_n)$ of the larger records from these cases are therefore misses at $bB$ with
$$
                     |x(bB)-(b-1)B|\le\epsilon B+1 .
$$
At the next transfer their local time is zero and their position is $z=x(bB)-bB$. This satisfies $|z+B|\le\epsilon_b B$ for sufficiently large $n$. Their signed order is $n+1$, the clock and coefficient are exactly those of BoostedShift, and the rotation belongs to the indicated full stable cycle. By that theorem the entire set has at most $O_b((1+\log n)^{p_b})$ images, even if it contained many more distinct misses. This proves (5).

Combining (3) and (5) and telescoping over all sufficiently large $n\le H$ gives
$$
                         \sum_{n\le H} Z_n
                           \ll_b H(1+\log H)^{p_b} . \tag{6}
$$
Only a fixed first value of $\rho_n$ enters the bound.

## 3. Counting the losses that can give intermediate endpoints

Take a path counted by $M_{2,n}(d)$. If one of the cuts two or three is low, apply the same prefix reduction at that cut $j$ with $d'=d-j$. The translated endpoint is between $(J-2)B$ and $(d'-J+1)B$. Thus for large $n$ it cannot be one of the near endpoints of Section 1. This costs $O_b(E_n)$ possibilities, including the bounded contribution for a translated hit.

If both cuts are high, there is a subsequent first low cut by index $d-J+2$. In fact a high cut there would entail a drop of at least $B$ to the terminal interval, contrary to the reverse bound by complementation below $bB$. The last high record before the first low cut belongs to $\operatorname{im}G_n$ and has no successor. There are at most $Z_n$ such records, with fewer than $b$ choices of index. Consequently
$$
                         M_{2,n}(d)\le b Z_n+O_b(E_n).
$$
Summing proves (1).

Use LogStarBound, Sections 1–2, with its same physical tests. Only $k=1,2$ need counting. For $k=1$ use (8) of LayerCounts. For $k=2$ use (1). For each label there is therefore an exponent $H\le h-1\le2H$ with at most $O_b((1+\log H)^{p_b})$ exceptional positions. All other paths give a bounded number of early positions. The choice $H=O_b(H_X)$ and the natural rank transfer in LayerCounts, Section 4, yield (2) by summing over the fixed finite list of labels. The zero label contributes one class. $\square$

**What would suffice for finiteness.** It would be enough in (5) for the number of images of just the indicated one-cell displacements to have bounded average in $n$. A bound for every input of the unit comparison at $c+1$ would be stronger than needed here. The [finite checks](verify_boosted_shift.py) include the image-loss inequality on small partial functions. The asymptotic conclusions use the arguments above.
