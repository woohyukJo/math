# Moving neighboring pairs cannot follow an affine rule

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_d(x)=F(x)+d$. Call $x,x+m$ a rising edge when $F(x+m)>F(x)$. Its first gap is either $m$ or $2m$ by [RisingEdges](RisingEdges.md).

The [test of a single neighboring pair per drift](RankDensity.md) selects a rising edge whose location may depend on $d$. We give a restriction on **all** such choices, including the least one. A counterexample would require the selected locations to avoid even small neighborhoods of rational affine functions, with either sign of slope. [DigitRules](DigitRules.md) and [DigitSpace](DigitSpace.md) extend the restriction to formulas involving nested digit sums. This does not yet control an arbitrary selection.

## 1. Moving a starting point and a drift together

Let $u$ range over $L$ consecutive integers. Suppose
$$
 x=x_0+c u,\qquad d=d_0+r u,\qquad r\ge1,\quad x,d\ge0,
$$
with integer coefficients and intercepts. Set
$$
 l=\lfloor(\log_b L)/2\rfloor,\qquad w=\lfloor(\log_b l)/8\rfloor,\qquad
 n=n(L)=\lfloor w^{1/8}\rfloor,\qquad H=1+|c|+r .
$$

**Theorem.** Assume $H\le n^{1/8}$. For $c\ne0$ and any fixed positive $g$ divisible by $m$, the fraction of parameters with
$$
 T_d^{n+1}(x)\ne T_d^{n+1}(x+g)
$$
is at most
$$
 O_b\left(\frac{1+g+H^2\log(2n)}{\sqrt n}\right). \tag{1}
$$
The estimate is uniform in the intercepts, even when the location is much larger than $L$. The same estimate for $c=0$ holds with $|F(x+g)-F(x)|$ in place of $g$. In particular for **either** sign of slope or zero slope, the fraction of parameters with a rising edge still separate after $n+1$ steps is $O_b(H^2\log(2n)/\sqrt n)$.

**Proof.** Translate the parameter interval to $[0,L)$, changing only the intercepts. For $c\ne0$ the inputs from $x$ have the exact form
$$
 Y_i=T_d^i(x)=x_0+i d_0+(c+ir)u+\sum_{j<i}s_b(Y_j).
$$
Apply the [mixing lemma](AffineMixing.md), with initial segment length $t=O_b(H^2)$ and moduli $S=b^{\lceil24\log_b n\rceil}$ and $B=b^{\lceil2\log_b n\rceil}$. It is enough to consider $g\le\sqrt n$.

At each of the first $t$ inputs the reference residue modulo $S$ is more than $n$ from the ends except on the small exceptional event of that lemma. From a signed gap $z$ the next gap equals
$$
 z+s_b(Y_i+z)-s_b(Y_i).
$$
As long as $|z|\le n$ this is determined by the low residue and the gap alone, with absolute change at most $D\log_b S$. Thus at time $t$ the signed gap is determined by the initial residues and has absolute value at most $g+tD\log_b S<n$ for large $n$. This proves the provisional bound by induction. Its residue modulo $m$ is zero because differences double.

For the last $n-t$ steps use a test on low residues only. Starting at this signed gap, declare failure if an input residue plus the current signed gap leaves $[0,B)$, or if the gap is still nonzero at the end. Until a failure the recurrence uses the low digit sums exactly. Under independent uniform residues the [finite-window coupling](LocalMeeting.md), including its bound on failure of agreement, gives failure probability $O_b((1+|z|)/\sqrt{n-t})$ from a given signed gap $z$ divisible by $m$. It applies to either sign by translation of uniform residues. Here $B\ge(n-t)^2$. Each of the at most eight laws dominating the probability in AffineMixing has independent uniform residues after time $t$, independently of the initial ones. Averaging the test bound and adding the stated errors proves (1), since agreement at time $n$ persists.

If $c=0$, start instead at time 1 with $F(x)+d$ and $F(x+g)+d$. Both slopes are now $r$, and the difference is constant and divisible by $m$. Use the preceding argument for $n$ more updates with the smaller of these two positions as the reference. The new parameter $1+2r\le2n^{1/8}$ fits the mixing lemma and is at most $2H$. A zero difference already gives a meeting. $\square$

## 2. A uniform restriction on rising witnesses

Let the drift interval have length $X$, and set $N=n(X)$. Choose a rational slope $p/q$ with integer $q\ge1$ and $1+|p|+q\le N^{1/8}/2$. Allow any real intercept $\theta$. Use only rising pairs satisfying
$$
 |x-\lfloor\theta+(p/q)d\rfloor|\le W,\quad x\ge0,\quad d\ge0
 \tag{2}
$$
for some $W\ge0$. Then the fraction of drifts admitting even one such pair that remains separate through $N+1$ steps is
$$
 \ll_b \frac{(1+W)(1+|p|+q)^2\log(2N)}{\sqrt N} +\frac{q}{\sqrt X}. \tag{3}
$$
This holds also when only a subset of drifts is tested, counting the fraction relative to the original interval.

Indeed split into drift residues modulo $q$. Along each progression the central position is affine in the new parameter with slope $p$. Where the center is at least $-W$, all possible nonnegative inputs in (2) are covered by at most $2\lfloor W\rfloor+1$ affine functions, each restricted to the subinterval where it is nonnegative. For each such function a short subinterval of length below $\sqrt X$ contributes trivially. In fact within a progression all those short subintervals are nested, being cut by the same one-sided condition. Their union has length at most $\sqrt X$. On the others $n(L)\sim N$ uniformly and $n(L)\le N$, so Section 1 and the union bound prove (3).

For instance, any one such function with $W\le N^{1/8}$ has upper fraction $O_b(N^{-1/8}\log(2N))$. A union of $o(N^{1/8}/\log(2N))$ such neighborhoods still covers only a vanishing fraction of drifts with a surviving rising pair. Both the slopes and the intercepts can change with the interval.

## 3. Consequences for the exit test

Fix a label $\mathcal R$. In [RankDensity, Section 5](RankDensity.md) take $X=2^v$, $X\le d<2X$, $k=8bX+6\lfloor(2X-d)/2\rfloor$. Choose the least rising pair $x_d,x_d+m$ with distinct exits at $b^k$ in the stated input domain whenever one exists. The conclusions below hold even for an arbitrary choice among the qualifying pairs. The rank test bounds $x_d=O_b(X)$. Both trajectories stay below $b^k$ through $N+1$ steps by the bound $d+Dk$ on each step before crossing. Thus each selected pair must survive (1).

If the conjecture fails for this label at any fixed drift, such a pair exists for a fraction $1-o(1)$ of the drifts in each dyadic interval, by [NaturalRanks](NaturalRanks.md), [ExitCertificate](ExitCertificate.md) and RankDensity. More generally this follows if $\rho(d_*)>1$ for any $d_*$. By (3) **every** choice of witnesses then lies outside the indicated union of neighborhoods for a fraction $1-o(1)$ of the drifts.

A local form is useful. Partition $[X,2X)$ into $o(X)$ consecutive subintervals. In each allow a fixed number of rational slopes of bounded numerator and denominator with arbitrary intercepts and a fixed width. All these choices may be made after seeing the exits. The fraction covered by these local descriptions is still $o(1)$. Indeed subintervals of any bounded length have negligible total size. On longer subintervals use (3) with the local length and the same upper time $N+1$. The bound goes to zero uniformly as the minimum retained length tends to infinity.

For a numerical measure of the obstruction, extend $x_d$ arbitrarily to the missing drifts. Write
$$
 V_X=\sum_{d=X}^{2X-2}|x_{d+1}-x_d|,\qquad
 C_X=\#\{X<d<2X-1:x_{d+1}-2x_d+x_{d-1}\ne0\}.
$$
If $\rho(d_*)>1$, no subsequence can have **both** $V_X=O(X)$ and $C_X=o(X)$. Otherwise the runs of constant first difference give $o(X)$ affine pieces. Discard the runs whose absolute slope exceeds a sufficiently large fixed bound. By the variation bound they account for less than half the indices, allowing $o(X)$ endpoints. The remaining runs contradict the local form above. In particular the total variation cannot be $o(X)$, since integer first differences would then be nonzero only $o(X)$ times.

This gives a sufficient condition for rank one at all drifts on a label. It would suffice to show that on some dyadic subsequence the least-witness function, with a suitable completion, has the two regularity bounds above. No such regularity is known here. The argument leaves irregular selections and long-time separation open.

## 4. Neighborhoods of moving orbits

The restriction persists after a growing number of steps. With the hypotheses of Section 1 put
$$
 J=\lfloor n^{1/3}\rfloor,\qquad x_i=T_d^i(x),\qquad
 i_0=\begin{cases}0&c\ne0,\\1&c=0.\end{cases}
$$
For a fraction $1-O_b(n^{-1/6}\log(2n))$ of the parameters, the following holds **simultaneously** for every $i_0\le i,j\le J$ and every $|v|,|v'|\le J$ giving nonnegative inputs:
$$
 T_d^{n+1-i}(x_i+v)=T_d^{n+1-j}(x_j+v')
 \quad\Longleftrightarrow\quad
 2^{J-i}(x_i+v+d)\equiv 2^{J-j}(x_j+v'+d)\pmod m . \tag{4}
$$
More generally one can introduce arbitrary integer errors in the positions at times $i_0$ through $J$ with sum of absolute values at most $J$, keeping only paths with nonnegative inputs and outputs. The final values agree exactly for paths in the same phase at time $J$.

**Proof.** Use the mixing lemma starting at $x_{i_0}$. Its moving slope is nonzero in either case. Run it with $B=b^{\lceil(7/3)\log_b n\rceil}$ instead. The exponent saving at the end of [AffineMixing](AffineMixing.md) is now at least a constant times $n^{29/24}/\log(2n)$ since $8-1-9/8-14/3=29/24$. This still dominates $n\log w$. All modulus divisibility and other size requirements hold.

As in [FrequentIntervals, Section 1](FrequentIntervals.md), it suffices to bound a failure event expressed solely in terms of the reference residues. Use each dominating law from the mixing lemma separately. Its initial residues modulo $S$ stay more than $n$ from either end except for probability $o_b(n^{-2})$. Put
$$
 W=J+JD\log_b S,\qquad R=W+nD\log_b B.
$$
Require all uniform tail residues to have distance greater than $R$ from the ends of $[0,B)$. The probability cost is $O(n(R+1)/B)=O_b(n^{-1/3}\log(2n))$. The tail begins before time $J$ for large $L$. Through time $J$ all errors together produce displacements bounded by $W<n$, by induction using digit changes at most $D\log_b S$ at the early steps and at most $D\log_b B$ thereafter. It is therefore enough to consider every offset in $[-W,W]$ from $x_J$.

Use the remaining $n+i_0-J$ updates up to time $n+i_0$. For each offset $z$ at time $J$ define $e_J=z$ and, with $R_i$ the uniform reference residues, set
$$
 e_{i+1}=e_i+s_b((R_i+e_i)\bmod B)-s_b(R_i).
$$
No displacement exceeds $R$, so on the retained event this agrees with the actual displacement whenever the offset gives a valid start. Before conditioning on that event, the residues $(R_i+e_i)\bmod B$ are independent uniforms because each shift uses only previous residues.

Compare each $z,z+m$ in the offset interval. Extend the shifted independent digits on their high side as in [LocalMeeting](LocalMeeting.md). On the retained event both displacements stay in the reference block at each input, so the independent carry process started at $m$ agrees with their signed difference. Its unconditional chance of nonabsorption is $O_b(n^{-1/2})$. The union bound over $O(W)$ pairs costs $O_b(n^{-1/6}\log(2n))$. This argument tests for agreement of the offset recursions on the retained residues. If a formal offset would give a negative start, it need not be used in a chain between two nonnegative ones.

Chaining in each phase and using invertibility of doubling modulo $m$ gives the claim. All discarded events and the offset recursion test are measurable in the residue vector, so the bound transfers by the mixing lemma. An extra step in the case $i_0=0$ preserves equality. Formula (4) is obtained by introducing just one error on each path. $\square$

**Application to the diagonal.** In Section 3 let $N=n(X)$, $J_*=\lfloor N^{1/3}/2\rfloor$. Each nonnegative center
$$
 z(d)=\lfloor\theta+(p/q)d\rfloor,\qquad
 1+|p|+q\le N^{1/8}/2,
$$
gives a family of moving neighborhoods centered at $T_d^i(z(d))$ for $0\le i\le J_*$. Take all integer points within distance $J_*/2$ of each center. For a fraction $1-O_b(N^{-1/6}\log(2N))$ of the drifts, no qualifying pair in the diagonal test can have its left endpoint in this family.

To prove this, split by the drift residue modulo $q$ and retain only the parameter intervals with nonnegative centers. As in Section 2, the intervals shorter than $\sqrt X$ cost at most $q/\sqrt X$. On all others apply (4) at the local interval length, which gives at least $J_*$ allowed times and more than $J_*/2+m$ allowed displacement. The entire pair then merges in at most $N+1$ steps from its chosen positions. Any pair in the test is below the test boundary through all these steps, independently of the size of the reference center. If $p=0$ and $i=0$, use (1) for each possible left endpoint with a rising edge. This adds at most $O_b(J_*\log(2N)/\sqrt N)$ since the center is constant and we can use unit drift spacing.

Thus the selection of the time $i$, the displacement and even the choice among $o(N^{1/6}/\log(2N))$ such families can be made after seeing all the exit maps. Their union can still account for only $o(X)$ of the required witnesses. The size of the union of points inside a single family need not be bounded. This is a restriction on potential counterexamples. It does not prove that every possible witness belongs to a family of this kind.

The [nested-cut examples](verify_affine_windows.py) compare signed recurrences with direct orbits, including cases where an intermediate slope vanishes.
