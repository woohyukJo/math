# The bounded side for almost all phases

Take the phase lists of [TypicalCycles.md](TypicalCycles.md). The discrepancy cutoff in that note may be decreased by an absolute factor. The power saving for the number of exceptions and the long-period criterion continue to hold with adjusted constants. Put $M=b^2$ and $D=b-1$.

**Theorem.** For all these lists and every integer $\delta\ge b/20$, the comparison
$$
 x_{i+1}\le F(x_i)+1-\delta-s_b(i),\qquad x_i-i-\delta\equiv d_i\pmod D
$$
has peak below $b^3$ and return at clock multiples of $M$ from arbitrary entries at most $100D$. For entry height $b^r$, $r\ge2$, the peak is at most $b^{3r}$ and the value at $b^n$ is at most $b^r$ for $n\ge6r+1$, if present.

Combining the two notes, on the same set of phases an exact run from the canonical input $\delta+d_0$ passes every single-digit target $d b^n$ by its own clock for $0\le\delta\le b/400$, whereas at $\lceil b/20\rceil\le\delta\le b$ it stays below $b^3$ as long as it is nonnegative. In particular this leaves a numerical interval for the change of behavior. We do not assume that the exact paths are monotone in $\delta$.

## 1. Three local estimates

As in the proof of the deterministic criterion in the preceding note it suffices to work with $b\to\infty$, $\mathcal D_b\to0$. Write $A$ for the local total cost on a units block. In the representation $x=t+A+d_i+Dn$, $Z=t+A-n$ we have a lower bound on $Z$ from the equality scalar walk. In scaled units the equality walk is
$$
 z(\tau)=(z_0+1/2)e^\tau-1/2+o(1) \tag{1}
$$
uniformly over a block or any part thereof. The comparison on $n$ is nonincreasing in $A$ and nondecreasing in $n$ at its input, by Section 1 of [FourCycleFamilies.md](FourCycleFamilies.md). We use reference costs rounded down when taking an upper bound for $n$.

**Short runs from a small entry.** The following numbers of successive units blocks stay below $M$ from arbitrary fresh entries at most $100D$, even if the first block is incomplete.

| Lower bound on each cost $A$ | Number of blocks |
|---:|---:|
| $0.05b$ | 3 |
| $0.064b$ | 4 |

In both rows assume $A\le2b$ and successive costs differ by one upwards. Let $a$ be the stated lower coefficient. For comparison take a starting count of 100 and initial cost $\lfloor ab\rfloor$. On a first part from $t_0/b=\tau_0$ to $t/b=\tau$ the upper bound for $n/b$ from (1) is
$$
 a+\tau+1/2-(a+\tau_0+1/2)e^{\tau-\tau_0}+o(1).
$$
For fixed $\tau$ the maximum over $\tau_0$ is at zero or $\tau$, by differentiation. A new entry later in the first block thus contributes no more than the larger of zero and the estimate from the full first block. Each seam adds only one to the count. The corresponding endpoint ceilings after $j$ blocks are
$$
 h_j=(\theta-a)(e^j-1),\qquad \theta=1/(e-1)-1/2 .
$$
Indeed the recurrence is $h_{j+1}=e h_j+1+a+1/2-e(a+1/2)$, $h_0=0$. Both $a$ are below $\theta$, so the endpoints increase. The final ceilings in the two rows are less than $0.611$ and $0.964$. Intermediate peaks are bounded by the greater of the endpoint bound and $a+1/2$ since at an interior maximum the exponential term in the expression for the count must equal 1. All bounds here allow an $o(1)$ error in scaled units. Since $x/M=n/b+O(1/b)$ this proves the claim.

**Single-block return.** If $A\ge0.0825b$, an entry at most $100D$ has peak below $M$ and returns to $100D$. We may reduce $A$ by multiples of $D$ to lie between $0.0825b$ and $2b$. Use $a=0.0825$ in the first-block calculation. The endpoint estimate from $\tau_0=0$ is strictly negative since $a>\theta$. For $\tau_0\le0.97$ the only other endpoint to try is $0.97$, again giving a strictly negative scaled bound at time 1. Thus such an uninterrupted portion cannot survive. For $\tau_0>0.97$ every small input decreases because $s_b(x)\le D+100$ and $A+t\ge1.0525b$. The short-run calculation gives the peak.

**Dropping one level.** Suppose $0.97b\le A\le2b$ on five consecutive units blocks, increasing by one per seam. From an initial ceiling $M+100D$ there is return to $100D$ by their end. Later fresh entries at most $100D$ are allowed by the single-block estimate.

Here are details at the upper edge. During the first block $n\le b+110$ and hence $x\le M+O(b)$. Indeed on $x<M$ we have $n\le b+2$, with gain at most two at an update crossing $M$ by the digit bound. For $x\ge M$ and $n\le b+110$, $Z\ge-0.03b-110$. Then the ordinary increment in the scalar walk is nonnegative, since for $\epsilon_i=1$ we have $d_i\ge b/2$ and for $\epsilon_i=0$ the floor is at least $-1$. The additional floor $\lfloor x/M\rfloor\ge1$ gives $Z'\ge Z+1$, so $n$ cannot increase.

Start comparing at $t=\lceil0.53b\rceil$ with ceiling $b+110$ and reference cost $\lfloor0.97b\rfloor$. The initial comparison scalar is $b/2+O(1)$. With $u=-0.03$ put
$$
 H_1=e^{1/2+u}-3/2-u,\qquad H_{i+1}=e(1/2+u+H_i)-3/2-u .
$$
Using (1) from that point and across the next four blocks gives endpoint ceilings $1-H_i+o(1)$ for $n/b$. Indeed the remaining first time is $1/2+u$ and the next scaled scalar starts at least at $u+H_1+o(1)$, with the same formula in subsequent blocks. The five $H_i$ lie in
$$
 (0.129,0.131),\ (0.160,0.162),\ (0.245,0.246),\
 (0.473,0.475),\ (1.095,1.096).
$$
Thus a run without a further entry cannot remain nonnegative until the end. The decimal inequalities above follow from the exponential series with the remainder bound in the preceding note.

## 2. Assembly

Subtract higher clock prefixes on each interval of length $M$, which can only increase $\delta$ and rotate the phase. If $\delta\ge0.0825b$, the single-block result already suffices. Assume henceforth $0.05b\le\delta<0.0825b$. Throughout this interval write $i=qb+t$. For $r<b$, the excess over $rM$ has effective cost $\delta+q-r$, the correct phase, and upward entries of size at most $3D$ as in [ThresholdBand.md](ThresholdBand.md).

Start with $r=0$ and make the following increases of the upper pivot.

* Use $\lceil0.007 b\rceil$ groups of three units blocks. Each has initial cost at least $0.05b$, so the short-run estimate permits an increase by one level $M$.
* Then use $\lceil0.0062 b\rceil$ groups of four blocks, each time increasing by one level. The first cost is at least $0.064b$.

Write $R$ for the total number of increases, $R=0.0132b+O(1)$. At the end of these groups the cost relative to $RM$ is at least $0.0826b$. Keep the same pivot until $5R$ blocks remain, applying the single-block return to its excess.

Finally decrease the pivot by one level per group of five blocks. At the new lower pivot the initial excess is at most $M+100D$, and every cost is at least
$$
 0.05b+b-6R=0.9708b-O(1)>0.97b .
$$
Thus the third estimate gives the necessary return. An initial entry in a later group is also covered by the corresponding small-entry estimate. The peak throughout is below $(R+2)M<b^3$. We have returned to the small ceiling.

The passage to arbitrary floors is now the power induction in Section 4 of [ThresholdReturn.md](ThresholdReturn.md). It uses just the small peak, the return at $M$, and stability when the cost is increased or the initial phase rotated. $\square$
