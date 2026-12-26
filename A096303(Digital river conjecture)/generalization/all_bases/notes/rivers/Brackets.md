# A short interval with equal colors at the ends

Let $b\ge2$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and $T_e=F+e$ for $e\ge0$. Let $g$ be any positive integer with $m\mid g\mid D$. Fix a multiple $p$ of $g$ with $p\ge2g$. Assume the finite condition
$$
 \max_{g\mid u,\ 0<u<p} F(u)\le p. \tag{1}
$$
A color is any function on the permitted points $x+e>0$ satisfying $c(x)=c(T_e(x))$. A label is the doubling cycle of $x+e\bmod m$.

**Theorem.** If two points of the same label at most $M$ have different colors then with $H=2+e+D\lceil\log_b(M+2)\rceil$, for all sufficiently large $H$, some $x$ of that label satisfies
$$
 M<x<M+H^C,\qquad c(T_e(x))\ne c(T_e(x)+p), \tag{2}
$$
for $C=C(b,g,p)$. In particular simultaneous invariance at drifts $e$ and $e+p$, even when the second identity is assumed only on a tail, forces constancy on every label.

Condition (1) holds for every $p=2g$, since $F(g)\le2g$. It also holds for $g=D$ and $p=kD$ with $2\le k\le b+1$. Indeed $s(jD)=D$ for $1\le j\le b$, by writing $jD=(j-1)b+(b-j)$. For $p=g$ one can use [MinimalShift](MinimalShift.md) directly on the stable residues modulo $g$. In its crossing argument replace $m$ by $g$ everywhere. Both output residues then agree modulo $g$ since $g\mid D$, and the only possible positive gaps are $g,2g$. In choosing the final change, first spend $\alpha$ steps reaching stable phases, then at most $g$ steps aligning them, increasing the final margin if needed. All these conclusions concern a common invariant. No second invariance is known for a meeting class of $T_e$ in general.

## 1. Starting a bracket

Call a point stable when its shifted residue modulo $g$ is a multiple of $g/m$. The stable residues map bijectively onto residues modulo $m$, and doubling permutes them. After $\alpha$ iterations every point is stable. If invariance holds at both drifts, a point and either of its two images have the same color. The two images are separated by $p$ and have the same shifted residue modulo $g$.

A bracket consists of $a<y<a+p$ in one stable phase, where
$$
 c(a)=c(a+p)\ne c(y).
$$
Its state is $u=y-a\in\{g,2g,\ldots,p-g\}$. We track its middle $y$.

Assume (2) fails on the stated interval. First follow the two original orbits past $M+10H$ into the same stable phase, using at most $\alpha+g$ additional steps. The positions are at most $M+C_b' H$ for a fixed $C_b'$ because steps below the proposed upper endpoint have size at most $H+O_{b,C}(\log H)$. On the progression between the two points there is a change $w,w+g$. On the unique preceding stable phase take two consecutive inputs $x,x+g$ of the first crossing
$$
 T_e(x)\le w<T_e(x+g).
$$
The first permitted point has image at most $e+2g$ and $T_e$ advances strictly, so the crossing exists. The image increment is at most $2g$ by subadditivity. Hence $a=T_e(x)$ is $w$ or $w-g$. Both $w,w+g$ belong to $[a,a+p]$. The predecessor is above $M$ by the step bound. The endpoints have equal colors by the assumed failure of (2). One of $w,w+g$ therefore gives a different-colored interior point, as required.

## 2. A deterministic continuation with only bounded digit information

For each endpoint $z\in\{a,a+p\}$ consider the two images $T_e(z)$ and $T_e(y)$. If their difference is zero or has magnitude $p$, comparison with the shifted images contradicts the colors immediately. If its absolute value $v$ is strictly between zero and $p$, we obtain a new bracket. Use the smaller image and its translate by $p$ as endpoints and the larger image as middle. The new state is $v$, a multiple of $g$, and the new middle is
$$
 T_e(y)+\max(0,F(z)-F(y)).
$$

We must be able to choose an endpoint from bounded suffix information alone. Fix a power $B=b^k>p$. For any endpoint in the same $B$-block as $y$, the difference of the images is known from $y\bmod B$ and the state. We claim that for sufficiently large fixed $k$ at least one such endpoint has absolute difference at most $p$.

For any $x<x'$ with $x'-x$ one of the distances under consideration, subadditivity gives $F(x')-F(x)\le p$ by (1). If $F(x)-F(x')>p$, let $j$ be their highest differing digit. Then $Dj-1\ge s(x)-s(x')>p$, and $(x,x']$ contains a multiple of $b^j$. Since $b^j\ge1+Dj>p$, two disjoint subintervals of $(a,a+p]$ cannot both have such a fall. More precisely all these multiples lie on the same grid of the least order $j_0$ with $Dj_0>p$. Choose $k\ge j_0$. If a $B$-boundary separates one endpoint from the middle, the other side cannot contain a multiple of $b^{j_0}$. If no such boundary occurs, at least one side is free of those multiples. This proves the claim.

Among the endpoints in the same $B$-block giving an absolute difference at most $p$, choose the left one if possible and otherwise the right one. Declare a stop for difference zero or of magnitude $p$, using the update above in all other cases. This is a machine of [FeedbackWords](FeedbackWords.md), with state $u$ and correction between zero and $p$. It preserves the bracket as long as second invariance holds for the current points. The new middle advances strictly.

## 3. Stopping words

For each possible state $u$ put
$$
 R=\left\lceil\frac{u+1+s(u-1)}D\right\rceil .
$$
Then $b^R\ge 1+DR>u$. Increase $k$ so it exceeds all of these $R$ by at least two and so $b^R+p<B$ for all these choices. Supply the input residue $y\bmod B=b^R-1+u$. The left endpoint lies at $b^R-1$ in this block, giving
$$
 F(y)-F(a)=u+1+s(u-1)-DR\in(-D,0].
$$
For $p<D$ the bound by $p$ needs to be checked. In this case $u<p<D<b$, and (1) applied to $p-g$ gives $2(p-g)\le p$, hence $p=2g$. We treat this case below. When $p\ge D$, the left endpoint is chosen, with an immediate stop or with new state $v\equiv-2u\bmod D$, $0<v<D$. After at most $\max(1,\alpha)$ such letters the difference must vanish, since $m\mid u$.

For $p<D$, $p=2g$ and the only possible state is $g$. Supply a residue with $a\bmod B=0$, so that $y\bmod B=g$. Now $F(y)-F(a)=2g=p$ and the machine stops. This completes the list of stopping words.

By FeedbackWords every such path from a middle at most $M+C'_b H$ stops within the interval of (2) for a sufficiently large fixed $C$. The bound can be enlarged to leave a margin of $2p+2H$ at the right. The first bracket has both endpoints above $M+p$ for large $H$, and the middle increases, so every use of second invariance was inside the interval. A stop contradicts the colors. This proves (2). $\square$

## 4. A criterion for the original drift

Apply the theorem to actual meeting classes. To prove coalescence on a label it would suffice, for arbitrarily large $M$, to establish for each $x$ of that label in the short interval in (2) that $x$ meets $T_e(x)+p$ under $T_e$. This condition is also necessary, since $m\mid p$. Different choices such as $p=2m$ and $p=kD$ give different sufficient families of tests. No decision procedure for these unbounded meeting questions follows from the stopping argument alone.
