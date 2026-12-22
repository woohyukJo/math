# The digit matrix of a river invariant

Fix $b\ge2$, $D=b-1$, $m$ the odd part of $D$ and $e\ge0$. Use $T_e(x)=x+s_b(x)+e$ on nonnegative integers with $x+e>0$. The label is the cycle of $x+e\bmod m$ under doubling.

A function $c$ into any field is an invariant if $c(T_e(x))=c(x)$. The field can have arbitrary characteristic. The indicator of any meeting class is an example, even when no procedure for computing that indicator is known. For $h\ge1$ form
$$
 M_h(c)_{u,v}=c(u b^h+v),\qquad b^{h-1}\le u<b^h,\quad 0\le v<b^h.
$$
A row fixes the leading $h$ digits of a $2h$-digit number, and a column fixes the trailing $h$ digits. Rank here means linear algebra rank. It is distinct from the number of outputs of a first-exit function.

**Theorem.** Each invariant satisfies one of the following alternatives.

1. It is a function of the label. Then $\operatorname{rank}M_h(c)\le m$ for every $h$.
2. It takes distinct values on two points of one label. Then for all sufficiently large $h$,
$$
 \operatorname{rank} M_h(c)\gg_b (\log\log h)^{1/14}. \tag{1}
$$
The onset may depend on $e$ and the two points. For the lower bound it is enough to keep only $O_b(h)$ explicitly chosen rows and the first $O_b(h)$ columns.

In particular any invariant computed by a deterministic finite automaton on the digits is constant on each label. The same is true for a field-valued invariant computed by multiplying fixed-size matrices along the digits. No assumption on the size of the set of meeting classes is needed. This result uses [ShiftedWindows](ShiftedWindows.md) and [RisingEdges](RisingEdges.md). It is independent of [FiniteSelectors](FiniteSelectors.md), which concerns a different use of a digit automaton.

## 1. Every selected row must change

In the first alternative the row is determined by $u\bmod m$ since $b^h\equiv1\bmod m$. Now suppose the second alternative holds on label $\mathcal R$. Take $h$ sufficiently large that $e\le h$ and the two points precede $b^{2h-1}$.

For each $1\le j\le D(h-1)+1$ choose an $h$-digit prefix $u_j$ of digit sum $j$ by taking a leading 1 and filling from the right with $j-1$ units, at most $D$ per position. Write $Q=b^h$, $L=D(h-1)+1$ and $B=10(D+1)h$. We have $B+m<Q$ eventually. The two orbits enter the block at $u_j Q$ at offsets below $e+2Dh<B$ by the digit bound below that position. Thus the row
$$
 c_j(v)=c(u_j Q+v)
$$
sees two different colors on the label below $B$. The effective drift is $d=e+j$, so that $c_j(T_d(v))=c_j(v)$ whenever both positions are in the block. Also $u_j Q+e\equiv d\bmod m$.

The [finite witness argument](RisingEdges.md) applies to any coloring with this invariance: it uses only equality along a step, including the immediate equality for two inputs with a common output. Its size requirement holds since $d\le(D+1)h$ and $B$ exceeds $2d+3m+D(1+\lfloor\log_b(d+3m)\rfloor)$ for large $h$. It gives some $v<B$ with
$$
 F(v+m)>F(v),\qquad c_j(v+m)\ne c_j(v),\qquad F(v)=v+s_b(v).
$$
Here $v+m<B+m$ as required.

## 2. Each fixed column rarely changes

Take the matrix with entries $c_j(v+m)-c_j(v)$ on the selected rows and the rising columns $0\le v<B$. Its rank cannot exceed that of the indicated submatrix of $M_h(c)$, since we only subtract columns and select rows. No row vanishes.

For every column the gap $F(v+m)-F(v)$ is either $m$ or $2m$. Apply [ShiftedWindows, Section 1](ShiftedWindows.md) on the interval $e+1,\ldots,e+L$ with $\beta=1/2$. The size hypothesis holds since all starting positions and drifts are $O_b(h)$. Its test takes $O_b(1+(\log\log h)^{1/7})$ steps. These paths fit in the block: before their first exit a step has size at most $d+Dh$ and the initial positions are below $B+m$. Consequently equal-time agreement in the test implies equality of the colors. Every column has at most
$$
 pL,\qquad p=C_b(\log\log h)^{-1/14},
$$
nonzero entries for a constant independent of the column or field.

Choose a column basis of the difference matrix. Every row is nonzero in some basis column. Hence at least $1/p$ columns are needed. This proves (1). $\square$

One can even find a diagonal submatrix with nonzero diagonal of size at least $1/(2p+1/L)$. In each row $j$ select any one nonzero column $v_j$. Join distinct rows $j,k$ if either row is nonzero in the other's selected column. This graph has at most $p L^2$ edges. In a random ordering the vertices preceding all their neighbors form an independent set of expected size $\sum_j 1/(1+\deg j)\ge L/(1+2pL)$. On this set the chosen columns are distinct and give the claimed submatrix.

## 3. What this proves for finite memory

If a digit computation keeps $S$ states, reading most significant digits first, the row of $M_h$ is determined by the state after its prefix. For least significant digits first the same argument bounds the number of distinct columns. This applies also if the transition rules depend on the position and the length, provided the state bound is uniform. If the values are given by a product of matrices of dimension $S$ with fixed initial and final vectors, cutting the product in two factors the table through an $S$-dimensional space. Matrix choices may again depend on digit position and length. Therefore every such invariant factors through the label. Conversely a function of the label is computed by just keeping the digit sum modulo $m$.

The same lower bound proves a finite obstruction. It suffices that a coloring on $[0,b^{2h})$ be preserved by every step remaining in that interval, and that two permitted starts below $b^{2h-1}$ with the same label have different colors. In particular one may use first-exit colors at $b^{2h}$, represented by distinct rational numbers. Thus an upper bound $o((\log\log h)^{1/14})$ along a subsequence for the ranks of these explicit restricted matrices would prove coalescence at the fixed drift.

For permanent colors, the conjecture at this base and drift is equivalent to the assertion that the indicator of **each** meeting class has bounded matrix rank along some unbounded sequence of heights, possibly depending on the class. Indeed for two distinct classes on one label choose the indicator of the first. In the other direction, if the conjecture holds, every indicator depends only on the label. No such rank bound for general class indicators has been established.

The [integer examples](verify_invariant_matrix.py) use small finite boundaries, a drift proportional to the block width and the exact size conditions of RisingEdges. They compare the ranks of the restricted table and its differences modulo $1\,000\,000\,007$. The examples test the row and column argument. They do not test the asymptotic rate or claim permanent separation.

For the full set of columns, [TwoLocalDrifts](TwoLocalDrifts.md) strengthens the rank lower bound for a binary class indicator to $\Omega_b(\log h)$ by distinguishing partitions on many short blocks.
