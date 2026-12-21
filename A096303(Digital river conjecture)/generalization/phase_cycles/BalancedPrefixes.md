# Reversing digit order with control at intermediate prefixes

Fix $b\ge2$, $D=b-1$ and let $s$ be the sum of the digits of a word. All logarithms without a subscript are natural. A cylinder of a word is the set of all its continuations. A family of words is prefix-free if no word begins with another member of the family.

**Theorem.** There is a constant $C_b$ such that for every $p\ge1$ there is a tree of encodings of the $b^p$ input words of length $p$, with
$$
 E=E(p)=\lceil C_b\sqrt{p\log(2+p)}\rceil .
$$
Start with the two empty words. At each nonterminal node append one of a list of pairs of nonempty words $(z,w)$. The input pieces $z$ give a prefix-free partition of the remaining input words. The output pieces $w$ are prefix-free and in the **opposite** lexicographic order. Every edge consumes at most $E$ input digits. Stop when all $p$ digits have been read.

At every node, including the leaves, let $x,y$ be the accumulated input and output. Then
$$
 -E\le |y|-|x|\le E,\qquad s(y)-s(x)\le E . \tag{1}
$$
In particular padding the final outputs on the right with zeros to length $p+E$ gives
$$
 b^{p+E}>d_0>d_1>\cdots>d_{b^p-1}\ge0,\qquad s(d_j)\le s(j)+E .
$$
If only the final list is needed, both occurrences of $E$ in the last display can be replaced by $\lceil C_b\sqrt p\rceil$ as shown at the end. This improves the exponent in [DigitReversal](DigitReversal.md). The intermediate control in (1) allows the entire tree to be used at once in [SquareRootReturn](SquareRootReturn.md).

The proof uses two probability distributions only to place intervals in an ordered list. All claims about the encoded words hold for every input.

## 1. A local bound for pairs of words

Let $l$ be a sufficiently large integer, $1/l\le u\le1$, $v=1-u$. We will prove that one can use pairs satisfying
$$
 1\le |z|\le l,\qquad 1\le |w|\le C_0 l,\qquad
 \max(|z|,|w|)\ge l . \tag{2}
$$
Their inputs partition the words of length $l$ by prefixes, and the outputs have the required reverse order and prefix property. With
$$
 x=|w|-|z|,\qquad y=s(w)-s(z),\qquad h=x-y ,
$$
every pair satisfies
$$
 ux+vy\le C_1-c_1\,u h^2/l \tag{3}
$$
for positive constants depending only on $b$.

### Letter probabilities

Choose $\tau>0$ so that $\pi_d=\exp(-\tau(u+vd))$ sum to one for $d=0,\ldots,D$. Existence and uniqueness follow by strict decrease. Put $\rho=\tau u$ and let $\mu$ be the mean digit. Then
$$
 \tau\ge (\log b)/D,\qquad
 0<\rho\le\log b,\qquad \mu\asymp_b\rho,\qquad
 \rho\ge \frac{\log l}{2l}. \tag{4}
$$
Indeed the greatest letter cost is at most $D$, the largest probability is $\pi_0=e^{-\rho}$, and $1-e^{-\rho}\le\mu\le D(1-e^{-\rho})$. For the last inequality note that $\rho\ge1-\pi_0\ge\pi_1=e^{-\tau}\ge e^{-l\rho}$. The claimed lower bound follows for large $l$.

### Tilting the intervals

Use independent letters with law $\pi$ on words of length $m=C_0l$. The fixed integer $C_0\ge2$ will be chosen below. For a prefix $z$ of such a word put
$$
 Z_z=s(z)-\mu |z|,\qquad f(t)=\frac{t^2}{m\mu+|t|},\qquad
 M=\max_{z\ {\rm prefix}} f(Z_z).
$$
For a small fixed $\lambda>0$ depending only on $b$ we have
$$
 \mathbb E_\pi e^{\lambda M}\le C_b' \tag{5}
$$
uniformly in $u,l,C_0$. Here and below a probability of a prefix means the probability of its cylinder.

For completeness, if $d$ has law $\pi$, then $\mathbb E(d-\mu)^2\le D\mu$ and $|d-\mu|\le D$. By Taylor's inequality,
$\mathbb E e^{t(d-\mu)}\le e^{C\mu t^2}$ for $|t|\le1$, with $C$ depending only on $b$. The process $\exp(tZ_z-C\mu t^2 |z|)$ has conditional mean at most its preceding value. Stop on first reaching $Z_z\ge r$, or at length $m$. Its expectation is at most one by summing conditional increments up to this bounded time. For $0<t\le1$ the probability of reaching $r$ is therefore at most $\exp(-tr+C\mu m t^2)$. Taking $t=\min(1,r/(2C\mu m))$ and using the same argument with the other sign gives
$$
 \Pr\!\left(\max_z |Z_z|\ge r\right)\le 2\exp(-c f(r)).
$$
Integration gives (5) for $0<\lambda<c$.

Use the two probability measures on full words obtained by multiplying the product probabilities by $e^{\lambda M}$ and $e^{-\lambda M}$ and normalizing. Call them $P_+$ and $P_-$. Since $\mathbb E e^{-\lambda M}\ge1/\mathbb E e^{\lambda M}$ by Cauchy–Schwarz, their prefix masses satisfy
$$
 P_+(z)\ge (C_b')^{-1}\pi(z)e^{\lambda f(Z_z)},\qquad
 P_-(w)\le C_b'\pi(w)e^{-\lambda f(Z_w)} . \tag{6}
$$
Also, under $P_-$ every conditional probability for the next digit $d$ is at least $e^{-\lambda D}\pi_d$. Changing just that digit changes every affected $Z_z$ by at most $D$ and changes $M$ by at most $D$ since $f$ is 1-Lipschitz. Sum over identical choices of the later letters and normalize to obtain the assertion. Thus the least conditional probability is at least $e^{-C_2\tau}$, and the greatest is at most $1-c_2\rho$ by summing the lower bounds on the other digits. These constants are independent of $C_0$.

## 2. Matching two subdivisions of an interval

Divide $[0,1)$ into half-open input cylinders in reverse lexicographic order with lengths $P_+$, and separately into output cylinders in ordinary lexicographic order with lengths $P_-$. Subdivision into children always keeps the assigned order.

Stop each input branch at the first prefix whose interval lies inside a single output cylinder of depth $l$, or at input depth $l$, whichever comes first. These input intervals form a partition. For one stopped interval $I$ let $\delta=|I|$. Follow the output intervals containing its midpoint.

* If some interval along that branch through depth $l$ has length at most $\delta/2$, choose the first one. It lies inside $I$ and has mass at least $(\delta/2)e^{-C_2\tau}$. If the input stopped before depth $l$, this case cannot occur, since the depth-$l$ cylinder containing $I$ has length at least $\delta$.
* Otherwise let $J$ be the output cylinder at depth $l$ containing the midpoint. Then $|J|>\delta/2$. A number of input intervals may have been assigned the same $J$. We separate them as follows.

For a fixed $J$ the number of such intervals is at most $2bl+2$. At most two intersect $J$ without lying inside it, since they have disjoint interiors and their midpoints are inside $J$. Each stopped interval contained in $J$ has a parent not contained in $J$. At each depth at most two such parents can overlap an endpoint of $J$ in this way, and each has at most $b$ children. Also the sum of the lengths $\delta$ of the intervals assigned to $J$ is at most $5|J|$: the contained intervals use at most $|J|$, and each of the other two has $\delta<2|J|$.

If there are $k$ assignments, partition $J$ in their left-to-right order in proportions
$$
 \frac{\delta}{2\sum\delta}+\frac1{2k} .
$$
Each piece has length at least $\delta/10$ and at least $|J|/(4bl+4)$. In each piece take the output cylinder on its midpoint branch at the first depth where its length is at most half the piece length. This cylinder lies inside the piece and has mass at least $\delta e^{-C_2\tau}/20$. The depth does not exceed $C_0l$: choose $C_0$ once so large that
$$
 (1-c_2\rho)^{(C_0-1)l}\le(8bl+8)^{-1}
$$
for large $l$, possible by (4). This choice is compatible with the estimates in Section 1, whose constants were uniform in the depth.

Different $J$ give disjoint cylinders in the correct order. A cylinder chosen in the first case cannot meet one of these $J$: if it did, it would contain $J$ and hence the midpoint of a different input interval. The first-case cylinders themselves lie in disjoint input intervals. Consequently the output words are prefix-free with the required order. They satisfy (2) and
$$
 P_-(w)\ge e^{-C_3\tau}P_+(z)
$$
by the lower bound on $\tau$.

## 3. The gain in the weighted comparison

Put $a=ux+vy$. Taking logarithms and using (6) yields
$$
 a\le C_4-\frac{\lambda}{\tau}\big(f(Z_z)+f(Z_w)\big). \tag{7}
$$
Let $\delta=Z_w-Z_z=y-\mu x$. We have
$$
 (u+v\mu)h=(1-\mu)a-\delta,\qquad u+v\mu\ge c_3\rho .
$$
For $u\le1/2$ use $\mu\asymp_b\rho$, and otherwise $u\ge1/2$ and $\rho\le\log b$. It follows that at least one of $|a|, |Z_z|, |Z_w|$ is at least $c_4\rho |h|$.

If one of the centered sums meets this bound, then
$$
 f(Z)\ge f(c_4\rho |h|)\ge c_5\,\rho h^2/l ,
$$
using $m=C_0 l$, $\mu=O_b(\rho)$ and $|h|=O_b(l)$. Since $\rho/\tau=u$, (7) gives (3). Otherwise $|a|\ge c_4\rho |h|$, so $u h^2/l\le C_5|a|$ by (4). When $a\le0$ this already gives (3), and when $a>0$ both $a$ and $u h^2/l$ are bounded by (7). This proves the local bound.

## 4. Choosing the next weight

Write $X$ for the accumulated excess of output length and $Y$ for the accumulated excess of output digit sum. Choose $T=C_6 l$ with $C_6$ a sufficiently large fixed constant. Let
$$
 g(t)=T\log(1+e^{t/T})\quad (t\ge -T\log(l-1))
$$
and continue it by its tangent line of slope $1/l$ to the left. Use
$$
 \Phi(X,Y)=Y+g(X-Y),\qquad u=g'(X-Y).
$$
We have $1/l\le u\le1$ and $0\le g''\le g'/T$ on both smooth pieces. Also
$$
 X\le\Phi(X,Y)\le\max(X,Y)+T\log2,\qquad
 \Phi(X,Y)\ge Y-(Y-X)_+/l . \tag{8}
$$
Here $r_+=\max(0,r)$. For the lower bounds use $g(t)\ge t$ and $g(t)\ge-\max(0,-t)/l$, including on the tangent line.

As long as at least $l$ input digits remain, use the list of Sections 1–3 at this $u$. The weight is determined before looking at the next input piece. Over the step of size $h=x-y$, $g'$ stays at most $2u$ since $|h|=O_b(l)$ and $C_6$ can be chosen large. Thus
$$
 \Phi(X+x,Y+y)-\Phi(X,Y)
 \le ux+(1-u)y+u h^2/T\le C_1
$$
by (3). We used only that $g'$ is continuous and bounded in derivative on the two pieces.

Set $K=\lceil2T\log l\rceil$. If $X+x<-K$, append zeros to this output piece to raise the new length difference to $-K$. The number appended is at most $l$ since the old $X$ was at least $-K$. This preserves prefix-freeness and order. If $Y+y\ge-K/2$, the padding stays on the tangent part of $g$ and increases $\Phi$ by at most 1. If $Y+y<-K/2$, the padded value of $\Phi$ is at most $-K/2+T\log2\le0$. Thus after any $j$ applications of the local rule,
$$
 \Phi(X,Y)\le T\log2+(C_1+1)j,\qquad X\ge-K . \tag{9}
$$

Each application uses at least $l$ places between input and output by (2). Hence $jl\le2p+X$. Substituting (8) and (9) and taking $l$ sufficiently large gives $j=O_b(1+p/l)$. It follows that
$$
 X\le O_b(l+p/l),\qquad Y\le O_b(l+p/l).
$$
For the second inequality, when $Y\ge X$ use $\Phi\ge(1-1/l)Y-K/l$. If fewer than $l$ input letters remain, append the digitwise complement of this final piece, with equal length. This last rule increases $Y$ by at most $Dl$ and leaves $X$ unchanged.

For $l=\lfloor\sqrt{p/\log(2+p)}\rfloor$, the lower allowance $K$ and both upper bounds are $O_b(\sqrt{p\log(2+p)})$. For bounded $p$ the full digitwise complement suffices after enlarging the constant. This proves (1) throughout the tree. Padding at the leaves preserves order because the outputs of different leaves already differ inside a pair of prefix-free pieces. $\square$

**Final list only.** Instead take $l=\lfloor\sqrt p\rfloor$. The upper bounds on $X$ and $Y$ are now $O_b(\sqrt p)$, so padding gives the sharper final list asserted above. The lower bound $X\ge-K$ is weaker with this choice. It matters in the return proof because it limits the number of clock digits left when a given spatial level has been reached.
