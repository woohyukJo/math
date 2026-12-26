# Predicting a change with a growing amount of future information

Let $b\ge3$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $L(x)=s(x)+e$ and $T_e(x)=F(x)+e$ for fixed $e\ge0$. Take the binary invariant, label, stable edges and sets $J(x)$ of [CausalEdges](CausalEdges.md). An active edge from $x$ to $x+D$ has differently colored endpoints. The set $J(x)$ lists the changing subedges between their two images, in increasing spatial order.

## 1. The result

Use $H,h,a,K$ of CausalEdges, namely
$$
 H=2+e+D\lceil\log_b(M+2)\rceil,\quad h=\log_b H,\quad
 a=\lfloor H b^{-20h^{3/4}}\rfloor,\quad K=\lfloor H b^{-h^{1/2000}}\rfloor .
$$
Set $q=\lfloor h/(\log h)^2\rfloor$ with natural logarithm in the denominator. Allow the observation
$$
 O^+(x)=\left(x\bmod b^a,\quad
 (L(x+u))_{-b^a\le u\le q(L(x)+\lceil h^2\rceil)}\right). \tag{1}
$$
This includes the displacements on the next $\lfloor q/2\rfloor$ steps of the trajectories from every $x+t$, $0\le t\le\lfloor q/2\rfloor$. Indeed, throughout this forward window $L(x+u)\le L(x)+s(u)\le L(x)+O_b(h)$ by subadditivity. Induction keeps the requested steps inside it.

**Theorem.** If two permitted starts on the label have different colors, then for every sufficiently large $M$ there is one value of (1) attained by stable active parents on this label in
$$
 M<x<M+b^{2K} \tag{2}
$$
for which the intersection of all the sets $J(x)$ is empty.

Thus a rule using the full observation and free to select **any** index at a fall cannot always choose a changing child. This removes the fixed bound on menus from [ActiveEdges](ActiveEdges.md) even with growing look ahead. The price is the larger interval (2). As in CausalEdges this is a necessary condition for separation. The argument does not construct a rule that succeeds for actual meeting classes.

The main point is to stop calculations **before** a controller sees a new block. At that stop, we use the ordinary trajectories of its two endpoints, regardless of intermediate choices. When a high carry occurs before the new block, the step bound at the junction is arranged so that the next step often crosses a second, shorter carry. The exceptional prefixes are sparse enough to pay for a longer search. At a high carry in the new block we instead use [DoubleFold](DoubleFold.md).

## 2. Placing the tests and padding the count

Use the blocks and parameters $A,E,P,p,d_*,X,J_0,k_0$ of [CausalEdges, Sections 2 and 5](CausalEdges.md), without changing the last drift. In particular $p=\lfloor\log_b P\rfloor=h-o(h)$, $P=H^{1-o(1)}$, $P^{1-\epsilon}=o(a)$ for every fixed $\epsilon>0$, $a=o(X)$, and the next regular choice has
$$
 d_{i+1}=d_i+1-D\tau,\qquad k_{i+1}=k_i+\tau,\qquad
 J_i=d_i+D k_i=J_0+i,\qquad J_0=d_*+\lfloor X/2\rfloor . \tag{3}
$$
Here $J_i$ is the maximum step bound in block $i$, not a set of indices. Work provisionally with total regular cost $\sum\tau\le a/2$. Then $P/2<d_i\le J_i<2P$ and $k_i\ge a+2$. All block widths exceed $b^a$.

Put $l=\lfloor p/4\rfloor$, $\delta=\lfloor Dp/2\rfloor$. Only test junctions following blocks $i$ with
$$
 J_i\equiv b^l+\delta\pmod{b^{l+1}},\qquad
 J_i+1\equiv d_*\pmod D. \tag{4}
$$
From any index we can reach such a block by adding at most $D b^{l+1}$ blocks with $\tau=1$, by coprimality. We are free to take at least one padding block. These extra blocks require no deletion and cannot increase the number of deterministic paths. The second condition makes the reserved drift immediately available at each test. Section 6 pays for all padding, including the initial padding.

We allow up to $S=\lfloor H^\sigma\rfloor$ states for the controller, with
$$
 \sigma=1/(2000(1+\log b)).
$$
It selects an index and updates its state deterministically from its state and (1). A path stops at a parent with equal images. It suffices to prevent paths staying active throughout the construction. For the theorem itself one state is enough.

Write $Y$ for the right boundary of the current test block. Starting with the list of all offsets up to $2H$ and all states in the first block, propagate each path up to its first left endpoint
$$
 x\ge Y-5qP .
$$
It lies below $Y-5qP+2P$ by the step bound. Until this stop its whole observation is known independently of the next drift, because the forward extent is at most $3qP$ and the preceding block covers any missing part of the past. Between tests every intervening block is fixed before propagation. After choosing a new drift the postponed observations are therefore available until the next stop. All of this uses ordinary digit sums on the blocks placed by (3). In particular the stopping rule is the same for all choices of the next drift.

Discard paths already stopped and merge duplicate position and state pairs. With $n$ remaining pairs, we must arrange a deletion, or finish all of them together.

## 3. Following two ordinary endpoints

For each such parent follow its two original endpoints at equal times until the first time one reaches or exceeds $Y$. Both trajectories up to this test are determined. At a position $Y-r$ with $1\le r\le5qP$ the exact step is
$$
 L(Y-r)=J_i-s(r-1)=J_i+O_b(p). \tag{5}
$$
This is complementation in the old block. The first crossing occurs in $O(q)$ steps and the distance between the endpoints until then is $O_b(qp)$. In particular both positions at any such time $j$, including the crossing time, lie within $O_b(p^2)$ of $x+jJ_i$.

**Split.** If only one endpoint crosses, both are within $O_b(p^2)$ of $Y$. One further step from each in a block with the reserved drift $d_*$ puts both within $X$ of $Y+d_*$. This follows from (5) below the boundary, from $T_{d_*}$ above, and from $J_i=d_*+X/2+o(X)$. Their difference is divisible by $D$ by equal-time iteration. They meet by SingleDrift within the reserved block. This also covers a split with the upper endpoint exactly at $Y$. For each of the $O(q)$ possible crossing times, a split forces $|x+jJ_i-Y|=O_b(p^2)$, giving only $S p^{O_b(1)}$ possible list entries in total.

**Ordinary.** Otherwise write the two crossing offsets as $v,w\in[0,2P)$. One more step in the new block has difference
$$
 G=|F(v)-F(w)|.
$$
Its common translation $d_{i+1}$ is still free. If $G=0$ we may delete the path for every option. Otherwise $D\mid G$ and one can make the next step a meeting by spending at most
$$
 b^{(G+1+s(G-1))/D+1} \tag{6}
$$
in $\tau$, by the single fold of [DigitSteering, Section 5](DigitSteering.md). This includes choosing the lower of $F(v),F(w)$ in either order. We will save a fixed power in this cost at large heights or use a different construction.

The path of selected children need not follow these two ordinary trajectories. A meeting between the endpoints rules out activity of their parent at the **stop**, which suffices to discard the entire path.

## 4. Only one very high crossing

For an ordinary test let $g_j$ denote the unsigned distance at time $j$ and include the last update from $v,w$ to the translated first images. We may omit a parent whose endpoints have already met. At every input time let $k_j$ be the largest height of a boundary in the interval from the smaller position (excluded) to the larger (included). A height is the number of trailing zeros in base $b$. At the last input use offsets from $Y$, which give the same height since the offsets are less than $2P$ and $Y$ has height at least $a$. No tested interval contains $Y$.

Uniformly over all these steps,
$$
 g_{j+1}=\left|g_j-D k_j+O_b(\log p)\right|. \tag{7}
$$
For $b^{k_j}>g_j$ there is just one multiple of that power in the interval. At distances $u\ge1$ below and $v'\ge0$ above it, $u+v'=g_j$, the signed image difference is $g_j+1+s(u-1)+s(v')-D k_j$. Otherwise $k_j=O_b(\log p)$, and both inputs lie in one block of width $b^{k_j+1}$, so their step lengths differ by $O_b(\log p)$. Here $g_j=O_b(p^2)$ and the terminal step uses the same bound. The total error in the upper estimate $g_{j+1}\le\max(g_j,Dk_j)+O_b(\log p)$ is $o(p)$ since $q\log p=o(p)$.

There is **at most one** input height above $l+O_b(\log p)$. Indeed the two corresponding boundaries, if present at times $j<j'$, would imply
$$
 (j'-j)J_i+O_b(p^2)\equiv0\pmod{b^{\min(k_j,k_{j'})}}.
$$
Modulo $b^l$ the small error plus $(j'-j)\delta$ must vanish exactly, by (4). The remaining integer is $(j'-j)(J_i-\delta)$ of height $l+\nu_b(j'-j)\le l+O_b(\log p)$, a contradiction for a sufficiently large implied constant. This uses only that $(J_i-\delta)/b^l$ is a unit modulo $b$, even when $b$ is composite.

Put $k=\max_j k_j$. All heights are at most $p+O_b(\log p)$, because the boundary is different from $Y$ and within $O_b(qP)$ of it. For each fixed $k\ge0.48p$, the number of possible position and state pairs in a test list with this maximum is at most
$$
 S p^{O_b(1)} P b^{-k}. \tag{8}
$$
In fact the high boundary is within $O_b(p^2)$ of $x+jJ_i$ for some $j=O(q)$. There are $O_b(qP/b^k)$ such multiples other than $Y$, on both sides combined.

## 5. Paying less at a high crossing

Suppose $k\ge0.48p$. At that input the distance $g$ is at most $D l+o(p)$ by uniqueness and (7). Let $j$ be its time.

**A substantial incoming distance.** If $g\ge Dp/300$, (7) at this step and at all later steps gives
$$
 G\le D(k-p/400) \tag{9}
$$
for all sufficiently large $p$. Indeed $g<Dk$ and later heights are at most $l+O_b(\log p)$. The cost in (6) is at most $b^{k-p/500}$ eventually.

It remains to treat $0<g<Dp/300$.

**High crossing at the last input.** The offsets $v,w$ straddle a multiple $B$ of exact height $k$ at distances $u\ge1$ and $v'\ge0$. The lower of their first images before translation is
$$
 B+c,\qquad c=s(B)+v'+s(v'),
$$
coming from the higher input. Write $k'=G/D$. We have
$$
 k'=k-(g+1+s(u-1)+s(v'))/D\ge19p/40,\qquad
 0\le c\le D(p-k')+O_b(\log p).
$$
Here $B\le2P$, so $k'\le p+O_b(1)$. Apply the other-input version of [DoubleFold, Section 4](DoubleFold.md) with $k'$ and the same $B$. Its required divisibility holds since $k'\le k$. We can eliminate this parent at cost $O_b(b^{0.95k})$ using the prescribed class of the next drift.

**High crossing at an earlier input.** Its boundary has the form $Y-Z$, where $Z>0$ has exact height $k$. Write the two positions as $Y-Z-u,Y-Z+v'$ as above. Their next positions relative to $Y-Z+J_i-\delta$ are, respectively,
$$
 \begin{aligned}
 &\delta-s(Z)-u-s(u-1),\\
 &\delta-s(Z)-Dk+1+v'+s(v').
 \end{aligned} \tag{10}
$$
Indeed $s(Z+u-1)=s(Z)+s(u-1)$ and $s(Z-1-v')=s(Z)-1+Dk-s(v')$ in (5). The new reference point has exact height $l$ by (4), since $k>l$. Both numbers in (10) are $O_b(p)$.

If $k\ge0.52p$, then $0\le s(Z)\le D(p-k)+O_b(\log p)$ makes the first number positive and the second negative. The same holds for $0.48p\le k<0.52p$ provided
$$
 0.04Dp\le s(Z)\le0.46Dp. \tag{11}
$$
The subsequent input thus crosses exactly height $l$. This includes the case when this input is the final pair of offsets. By (7) applied twice the distance after this second crossing is at most $D(k-l)+o(p)$, since $g<Dp/300$ and $k-l>0.22p$ eventually. All further heights are at most $l+O_b(\log p)$, so again (9) holds.

**Cost of the exceptions.** For each $0.48p\le k<0.52p$, failure of (11) reduces the count (8) by an additional factor $O_b(\exp(-p/10))$. To see this, write $Z=U b^k$, $0<U\le5qP/b^k$. Allow every word of length $N=p-k+O_b(\log p)$ with leading zeros, chosen just long enough to include this range. The average digit sum of such a word is $DN/2$. Either exceptional tail deviates from this by at least $0.18Dp$ for large $p$ and $N\le0.53p$. For completeness, a uniform digit $V$ in $[0,D]$ has
$$
 \mathbb E\exp(t(V/D-1/2))\le\cosh(t/2)\le\exp(t^2/8)
$$
by the chord bound for a convex function and the power series. Multiplication for independent digits and the exponential Markov inequality at $t=4(0.18p)/N$ give a fraction at most $2\exp(-2(0.18p)^2/N)=O(\exp(-p/10))$. This is a count of **all possible prefixes**, with no randomness assumption on an orbit. For each such $Z$ the number of possible parents per state is polynomial in $p$ as in (8). In the exceptional case (7) still gives $G\le Dk+o(p)$, so (6) costs at most $b^{k+o(p)}$.

## 6. Total budget

If all entries are splits, finish with the reserved drift by (4) and Section 3. If not, use regular choices to remove ordinary entries as follows.

* When $n$ is greater than twice the upper bound on the number of splits in Section 3, at least half the list is ordinary. If at least $n/4$ have $k<0.48p$ or are already merged, each can be removed by one of the first $L_0=\lceil P^{0.49}\rceil$ choices by (7) and (6). Average to remove at least $n/(4L_0)$ at a cost of $L_0$.
* Otherwise at least $n/4$ are ordinary high entries, assuming still that $n$ exceeds twice the split bound. Group them by height and by the cases of Section 5. There are $O_b(p)$ groups, so some group has size at least $n/O_b(p)$. Remove one entry of this group. By (8), in the cases of (9) and the last-input application of DoubleFold, the cost is at most
$$
 \frac{S p^{O_b(1)} P}{n}\ b^{-p/500}.
$$
Indeed $0.95k\le k-p/500$ for these heights. In the exceptional group its improved count gives the bound
$$
 \frac{S p^{O_b(1)} P}{n}\ \exp(-p/10)b^{o(p)}.
$$
* When $n$ is at most twice the split bound and an ordinary entry exists, remove any one ordinary entry. Its cost is at most $P^{1-1/600}$ for large $p$, by the preceding individual bounds, since in the exceptional case $k<0.52p$. There are at most $S p^{O_b(1)}$ such deletions.

The first kind of trial occurs $O_b(L_0\log H)$ times. Its total cost is $O_b(P^{0.98}\log H)$. For the second kind, sum the bounds over distinct values of $n\le (2H+1)S$. The harmonic sum costs only $O_b(\log H)$. Since $S\le H^\sigma$, $p=h-o(h)$, $\sigma<1/600$ and $\sigma\log b<1/10$, each total is $O_b(H^{1-\epsilon_b})$ for some fixed $\epsilon_b>0$. The same holds for the third kind. There are at most $S p^{O_b(1)}P^{0.52}$ trials of the second kind, by (8) and the group size. Including the first and third kinds and the final trial, padding costs at most
$$
 O_b(P^{1/4})\big(O_b(P^{0.49}\log H)+S p^{O_b(1)}P^{0.52}\big)=o(a).
$$

Consequently all regular costs sum to $o(a)$. The bound applies to every prefix of the procedure and the next proposed regular choice, so the provisional allowance $a/2$ is never exhausted. Each deletion is valid inside the chosen block, whose width is much larger than $P^2$.

Place the string of blocks by [CausalEdges, Section 5](CausalEdges.md). Every observation used at a stop or in a padded block is evaluated once its relevant blocks have been fixed. Any path crossing from the left enters the initial list. The construction rules out a path of the stated controller that remains active throughout. If every observation had a common changing child, a one-state rule would propagate an active parent from before the first block through every test, just as in that section. The initial active edge comes from the two differently colored starts by alignment on a stable phase. This contradiction proves the theorem. $\square$

The same argument allows a two-state rule tracking the sign of the color difference, provided it always selects a child whose sign is that of the parent multiplied by $\operatorname{sgn}(2-k(x))$. It does not imply that two active parents of identical observation must have disjoint sets of choices. More than two sets may be needed to witness the empty intersection at a fall.

The [integer examples](verify_future_edges.py) test the two alignments in (4), the heights and offsets in (10), and the use of the next drift for a last fold. The estimates for the exceptional list and the full length of the procedure are asymptotic.
