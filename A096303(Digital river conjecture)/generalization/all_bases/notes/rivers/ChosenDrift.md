# A constructive choice of drift for a whole interval

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. The argument works by folding an interval at a succession of carries. The positions of the folds are controlled by digit strings inside one constant $d$.

**Theorem.** Fix $0<\varepsilon<4$. Let $J$ be a sufficiently large integer, $M=\lfloor\log_b J\rfloor$, $k=\log_b M$. Suppose $E$ is a nonempty set of nonnegative integers in $[0,\sqrt J]$ and
$$
 H_0=\operatorname{diam} F(E)\le (4-\varepsilon)D k. \tag{1}
$$
For any prescribed residue of $d$ modulo $D$, one can construct $d\in[J,2J)$ in that residue and a common time $N=O_b(1+\log(2+H_0))$ such that for every $x,y\in E$,
$$
 T_d^N(x)=T_d^N(y)\quad\Longleftrightarrow\quad m\mid y-x . \tag{2}
$$
In fact at least $J^{1-o(1)}$ drifts in that residue work. The estimates are uniform over $E$ and the residue, with the threshold for $J$ depending on $b,\varepsilon$.

For example one can use $E=[A,A+H]\cap\mathbb Z$ when $A$ is a multiple of a power of $b$ greater than $H$, $A+H\le\sqrt J$, and $H\le (4-2\varepsilon)Dk$ for fixed $0<\varepsilon<2$. Then $\operatorname{diam}F(E)\le H+O_b(\log(2+H))$. The theorem permits longer intervals than the simultaneous conclusion of [RandomDrift](RandomDrift.md), which gives a different guarantee on the proportion of good drifts.

## 1. Folding near a carry

All widths here are diameters. Adding the same integer to every output does not change a width. Let $p$ be the least positive integer with $b^p>H$, where $H$ is the current width. We use two observations.

**A bound for an unchosen position.** If the inputs lie in a single aligned block $[a b^R,(a+1)b^R)$, their images under $F$ have width at most
$$
 \max(H,DR)+2Dp+2 . \tag{3}
$$
If there is no internal division between $b^p$-blocks, the variation of $s$ is at most $Dp$. Otherwise there is only one such division $C$ between the least input (excluded) and the greatest (included). Put $r=\nu_b(C)$, so $p\le r<R$. For $1\le u\le H$ and $0\le v\le H$ the identities are
$$
 \begin{aligned}
 F(C-u)-F(C)&=Dr-1-u-s(u-1),\\
 F(C+v)-F(C)&=v+s(v).
 \end{aligned} \tag{4}
$$
Indeed $s(C-b^r)=s(C)-1$ and the final $r$ digits of $b^r-u$ complement those of $u-1$. Each side alone has width at most $H+Dp$. For opposite sides one has $u+v\le H$ and (4) proves (3).

**A chosen fold.** For all sufficiently large $H$ put $r=\lfloor H/(2D)\rfloor$, so $r\ge p$. Prescribe the residue of the least input modulo $b^R$, $R=r+2$, to be $b^r-\lfloor H/2\rfloor$. All inputs then lie in the same $b^R$-block, with a division of exact valuation $r$ at distance $\lfloor H/2\rfloor$ from the least. Formula (4) puts all images in an interval of width
$$
 H/2+O_b(\log(2+H)). \tag{5}
$$
For example the left images relative to $F(C)$ range between $-D-1-Dp$ and $Dr$, and the right images between zero and $\lceil H/2\rceil+Dp$.

## 2. The constant and the available translations

Allow $n=\lceil(1+\log(2+k))^2\rceil$ steps. We will need only $O_b(1+\log(2+H_0))$ of them. Put
$$
 a=\lceil 2M/3\rceil,\quad P=b^a,\quad L=\lfloor M^{1-\varepsilon/8}\rfloor,\qquad
 d=PZ+u,\qquad 0\le u<P/(4n).
$$
Reserve the lowest $w=O_b(nL\log(2n))=o(M)$ digits of $Z$ for the choices in [MultipleSums](MultipleSums.md), Section 2, with parameters $n,L$. For the high part take any integer $U$ such that the entire interval
$$
 [U P b^w,(U+1)P b^w)
$$
lies in $[J,2J)$. Such choices exist since $P b^w=o(J)$. Use $U$ as the part of $Z$ above the reserved digits. The residue of $Z$ modulo $D$ is already fixed. Choose $u$ in the required residue modulo $D$ so that $d$ will have the prescribed residue.

Write the position at time $i$ from any $x\in E$ as $iPZ+z_i(x)$. Then
$$
 z_1=F(x)+u,\qquad z_{i+1}=F(z_i)+u+s(iZ),\qquad 1\le i<n. \tag{6}
$$
Indeed $0\le z_i<P$ throughout. The full positions up to time $n$ are at most $4nJ$ for large $J$, by induction using the digit bound $O_b(M)$ there. Thus $x+iu$ plus the accumulated digit sums is at most $\sqrt J+P/4+O_b(nM)<P$. This proves the exact separation in (6).

In choosing $u$ arrange the first fold on $z_1$ if $H_0$ is large. For bounded width place all the $z_1$ in one bounded-length block of digits by prescribing the least residue to be zero modulo a fixed power exceeding that width. The spacing $D$ is coprime to every power of $b$. Thus both the position and the required residue of $u$ can be prescribed. This fixes $u$ once and for all. The width at time 2 is at most
$$
 H_0/2+O_b(\log(2+H_0)). \tag{7}
$$

Starting at $i=2$, divide the successive inputs into groups. If $b\mid i$, group the two inputs $i,i+1$ and next take $i+2$. Otherwise use the single input $i$ and next take $i+1$. In either case $b\nmid i-1$ at the beginning of every group. At this point $s((i-1)Z)$ has a fresh choice among $L+1$ consecutive terms of a progression of step $D$, and all $s(jZ)$ for $j<i-1$ are fixed. This follows from (4) of MultipleSums. Consequently the least $z_i$ can be translated through such a progression, with all relative positions already known.

## 3. The forced step at a multiple of the base

Suppose we want to place the least $z_i$ at a specified residue $v\bmod b^R$, so the inputs will fit in one $b^R$-block. For the first step of a group this is possible provided
$$
 L\ge 4 b^{R+5}. \tag{8}
$$
In a group with two inputs we will ensure in addition that all $z_{i+1}$ lie in one $b^{R+5}$-block.

In fact there are two options for the least input,
$$
 h b^{R+5}+b^2 b^R+v,\qquad
 h b^{R+5}+b^3 b^R+v ,
$$
with the same $h\ge0$ and $0\le v<b^R$. The options differ by $D b^{R+2}$ and agree modulo $D$. One can choose $h$ in the required residue modulo $D$ since $b\equiv1\bmod D$. To see they both fit in the progression, take the first such $h$ with the first option at least the bottom of the progression. It exceeds the bottom by at most $D b^{R+5}$, so (8) suffices.

The two options preserve every $s(z_i)$, because they substitute a single digit 1 in a different place above the common block of $R$ digits. When $b\mid i$, one has $s(iZ)=s(i^\circ Z)$, where $i^\circ$ is obtained by dividing out all powers of $b$. If $i^\circ<i-1$ this sum is fixed, and if $i^\circ=i-1$ it changes by the translation of $z_i$. The latter case occurs at $b=i=2$. Thus the two possible sets of $z_{i+1}$ are translates separated by $D b^{R+2}$ or $2D b^{R+2}$. Each set has width less than $2b^R$, since on a single $b^R$-block the contribution of the low digits to $F$ is at most $b^R-1+DR<2b^R$. Both the separation and its complement modulo $b^{R+5}$ exceed $2b^R$. The two intervals cannot both straddle a multiple of $b^{R+5}$. Use the option that avoids such a crossing. This proves the additional assertion.

Thus in a group of either size one can make the fold (5) and obtain final width
$$
 H_{\rm new}\le H/2+O_b(\log(2+H)).
 \tag{9}
$$
For a two-input group apply (3) on the second step with $R+5=\lfloor H/(2D)\rfloor+7$. This control of the second step is important, since an unrestricted carry of very high order could undo the contraction.

## 4. Exhausting the intervals and the pairs

Choose a fixed $H_*$ large enough for the fold and for (9) to give $H_{\rm new}\le 3H/4$ whenever $H>H_*$. Make such folds in successive groups while the width exceeds $H_*$. By (7), (1) and this monotonicity, every such group needs only
$$
 R\le H_0/(4D)+O_b(\log(2+H_0))\le(1-\varepsilon/4)k+O_b(\log(2+k)).
$$
Hence (8) holds for large $J$. In $O_b(1+\log(2+H_0))$ groups the width is bounded by $H_*$.

For any bounded width one can keep the width bounded through a fixed number of further groups: choose the first input interval inside one $b^R$-block for a bounded $R$, then use (3) and Section 3. Use enough groups to have taken at least $\alpha$ steps in total. The residues of differences double modulo $D$ at each step. From this time on, two positions coming from starts congruent modulo $m$ differ by a multiple of $D$.

Whenever two such positions are still distinct, choose them for the first input of the next group. Their distance $g>0$ is known before selecting the translation. Write
$$
 v=\nu_b(g),\quad j=(g+s(g))/D,\quad r=v+j.
$$
The integer $j$ is at least the digit length $l$ of $g$. Indeed $g\ge b^{l-1}\ge D(l-1)$ by the binomial theorem and $s(g)>0$. Translate the pair to $C-b^v,C+g-b^v$ with $\nu_b(C)=r$. Both points are within $b^r$ of the division and (4) gives
$$
 F(C-b^v)-F(C)=Dj-1-b^v
             =g-b^v+s(g)-1=F(C+g-b^v)-F(C).
$$
Here $s(g-b^v)=s(g)-1$. This arrangement can be made by prescribing the least input modulo a bounded $b^R$: place a division of exact order $r$ well inside that block, retaining space on both sides for the entire bounded interval. For instance choose a multiple $(1+b^p)b^r$ with $b^p$ greater than the width plus $b^v$, and then take $R$ large enough that the block contains it and the full interval. This prescription also allows the second-step precaution in Section 3.

The number of distinct positions has now decreased. Equal positions remain equal. When the width first fell to $H_*$ there were at most $H_*+1$ positions. Thus at most that many pair choices suffice. All bounds on widths and on digit lengths in this last part are constants depending only on $b$, by finite iteration of the bounded-width observations. For sufficiently large $J$ they satisfy (8), and the entire procedure ends within $n$ steps. All choices still unused can be completed arbitrarily. Distinct residues modulo $m$ cannot meet synchronously, since $2$ is a unit there. This proves (2).

Finally the number of allowed high parts $U$ is at least $J/(2P b^w)$ for large $J$. For each of them the initial conditions on $u$ fix a residue modulo $D b^{O_b(1+H_0)}$, leaving at least $P/M^{O_b(1)}$ choices in the stated range. Different choices of $U,u$ give different $d$. Since $w=o(M)$, their product is at least $J^{1-o(1)}$. $\square$

## 5. Consequence for a movable carry

In [MovableClock](../common/MovableClock.md), take any sufficiently large integer $k$, set $h=b^k$ and $P_0=b^h$. Keep its placement with $J\asymp P_0$. A **single** application of the localization lemma in [TerminalOffsets](../common/TerminalOffsets.md), Sections 2–4, gives the offset interval
$$
 Dh+[0,Dk+o(k)].
$$
It is independent of the as yet unchosen drift. The common high part is a multiple of $b^k$ and $\log_b\lfloor\log_b J\rfloor=k+o(1)$. Therefore (1) holds, for example with $\varepsilon=2$. Choose $d$ as in this theorem with the residue required by the placement. In $O_b(1+\log k)$ steps its trajectories stay below $P_0^2$ and merge within each allowed residue. The upper bound follows since the drift is $O_b(P_0)$ and the digit sums below $P_0^2$ are at most $2Dh$.

This replaces the second localization and the probabilistic choice in [TwoDescents](../common/TwoDescents.md) for all three rows of its table. It proves the same class bounds and the same existence of pairs with a one-step difference. The increasing-clock estimates and the first localization are still needed. It also applies to the aligned trajectories of [SevenHand](../../../base07/notes/SevenHand.md), Section 4, where the offsets need only agree modulo 3. There is no restriction that $k$ itself be a power of $b$.
