# Aligning phases by changing only sparse rows

Let $D=b-1$, $m$ its odd part, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. We give a sufficient condition on one ordinary river at fixed drift $e$. The added choice in [TwoLocalDrifts](TwoLocalDrifts.md) is needed only at a polynomial number of specified positions in a block with exponentially many rows. The condition is an equality of colors. There is no assumption that the physical river may change its drift.

## 1. A controlled recurrence

Fix an integer $u\ge1$ so large that $a=Du$ exceeds $A_0(b,1)+4D$, where $A_0$ is from [AnyStride, Section 2](../comparison/AnyStride.md). For large $r$ put
$$
 P=b^r,\quad A=P-Dr-a,\quad N=b^{r+u},\qquad Q=NP .
$$
Define row indices $i$ from 1 through $N-1$ to be marked if
$$
 s(i-1)\le p,\qquad p=a+27D .
$$
Let $H=2D(r+u+3)+2a$ and $B=3bH$. For a fixed label of period $\ell$ modulo $m$, consider any start $0\le X_0<2P$ of that label at drift $A$.

**Lemma.** For each $2\le j\le\ell+1$ there is a path with $N+j-2$ updates reaching $Q+[0,O_b(r)]$, with all preceding inputs below $Q$. Use $T_A$ except for the following permission. At
$$
 X=iP-1-v,\qquad 0\le v\le B,\qquad i\ \text{marked},
$$
if the ordinary result is $(i+1)P-1-z$ with $z\ge0$, it may be replaced by **any** point
$$
 (i+1)P+y,\qquad 0\le y\le H,\qquad y\equiv-1-z\pmod m .
 \tag{1}
$$
There is always such an integer, for example the least nonnegative residue. Any offered choice in this range suffices for the construction. The path's shifted phase doubles at every step.

### Forcing the required number of extra steps

First use ordinary updates and set $w_t=(t+2)P-1-X_t$. Initially $0\le w_0<2P$. Up to the first hit $w_t\ge jP$, write $w_t=qP+v$ with $0\le v<P$ and $0\le q<j$. Nonnegativity of $X_t$ gives $q\le t+1$. Complementing the last $r$ digits gives
$$
 X_t=(t+1-q)P+P-1-v,\qquad
 w_{t+1}=F(w_t)+a-s(q)-s(t+1-q).
 \tag{2}
$$
For $t<\ell$ the coefficient after the two digit costs is positive, since $\ell\le m\le D$. Thereafter use $q\le\ell$ and subadditivity at $t+1-q=(t-\ell)+(\ell+1-q)$ to get
$$
 w_{t+1}\ge F(w_t)+A_0(b,1)-s(t-\ell).
$$
The increasing-clock lemma cited above ensures that all these states are nonnegative until the hit and that the hit occurs by $t=\ell+2jP$ for large $r$. Otherwise at that time the lower bound $2jP-O_b(1+\log P)$ exceeds $jP$. The argument also gives nonnegativity by a first-failure test, so (2) is valid at every required input. All physical positions used so far are below $Q$, since $(\ell+2jP+2)P<Q$ for the chosen $u$ (increase it at the outset if needed).

At the hit $w_t=jP+v$ we have $0\le v<Dr+a$ by (2) on the preceding step, where $w_{t-1}<jP$ and the gain is at most $Dr+a$. Assign row $i=t+2-j$ and signed offset $y=-1-v$, so $X_t=iP+y$ and $1\le i<N$. From now on advance the row by exactly one per update. Reaching row $N$ will then take exactly $N+j-2$ steps from the original start.

### Keeping the signed offsets small

For $0\le y<P$ the ordinary update is
$$
 y'=F(y)+s(i)-Dr-a=F(y)-s(N-1-i). \tag{3}
$$
For $-P\le y<0$ put $v=-1-y$. The ordinary result has
$$
 v'=F(v)+a-s(i-1),\qquad y'=-1-v'. \tag{4}
$$
Whenever (4) at a marked index would have $v'\ge0$, use (1) instead. All signed changes made this way are multiples of $m$, hence preserve the doubling rule.

A nonnegative run in (3) starts at height at most $H$, either by (1) or by crossing from (4), since $s(i-1)\le D(r+u)$. By [AnyStride, Section 1 and its theorem](../comparison/AnyStride.md) at fixed coefficient zero its peak is at most $H+o_b(H)\le2H$ for large $r$. Entry into (4) from (3) has $v\le H$ as well.

Every consecutive run of unmodified updates (4) at unmarked indices lies in one open gap between integers of digit sum at most $p$, possibly using just part of the gap. If $q$ is its left endpoint, then $s(i-1)=p+s(i-1-q)$ inside. Indeed a gap can only start at a number of weight $p$, and the next mark is reached by the first carry into a previously nonzero digit that overflows, as in [SparseClocks, Section 2](SparseClocks.md). Consequently throughout this portion
$$
 v'=F(v)-27D-s(i-1-q).
$$
The [explicit ceiling](ExplicitCeilings.md) bounds it by $3bH=B$ starting at any input at most $H$. At the next marked index a negative signed input must leave the negative side, by the ordinary rule if $v'<0$ and by (1) otherwise. This proves the bound through all marked indices. Since $2H,B+1<P$ for large $r$, neither formula can fail at its first use outside the provisional bounds.

### The last row

In the final $r^2$ updates the clock digit sums in (3) and (4), in the terms $s(i)$ and $s(i-1)$, are $D(r+u)-O_b(\log r)$ by complementation. There are no marked indices there. A negative input gains at least $Dr-O_b(\log r)$ in the signed coordinate by (4), so even an initial negative run of depth $B+1$ must end. Every fresh negative entry from (3) in this interval has magnitude $O_b(\log r)$ and returns in one step. At $i=N-1$ a nonnegative input gives $F(y)\ge0$, and a negative input returns as just proved. Thus the offset at row $N$ is nonnegative and at most $2H$. All inputs on earlier rows were below $Q$. This proves the lemma. $\square$

## 2. A test on ordinary orbits

Use [PowerDrift](PowerDrift.md) to choose
$$
 \lfloor P/4\rfloor\le d_*<2\lfloor P/4\rfloor,\qquad
 d_*\equiv A+1\pmod D .
$$
Take $V$ to be the repunit of length $d_*-e$, put $\tau=(A+1-d_*)/D$, $U=Vb^\tau-1$ and $Y=UQ$. For large $r$ these definitions give positive lengths and
$$
 s(U)+e=A,\qquad s(U+1)+e=d_* .
$$
Let $c$ be any coloring preserved by actual $T_e$ updates inside $[0,Y+2Q)$. For example, first-exit colors at $Y+2Q$ are allowed. Write $f(X)=c(Y+X)$.

**Sufficient condition.** For every marked $i$ and $0\le v\le B$ put $z=F(v)+a-s(i-1)$. When $z\ge0$ require
$$
 f((i+1)P-1-z)=f((i+1)P+y)
 \quad\text{for at least one }0\le y\le H,\qquad
 y\equiv-1-z\pmod m . \tag{5}
$$
It suffices to test inputs $iP-1-v$ of the chosen label at drift $A$. Under (5), all permitted starts at or below $Y$ of that label at drift $e$ have the same color.

**Proof.** Every earlier path enters the first block at offset below $2P$. To see this, the digit length below $Y$ is $O_b(P)$, so all preceding jumps are shorter than $Q$ and the last input before $Y$ lies in the block with prefix $U-1$. As $U$ ends in a maximal digit, $s(U-1)+e=A-1$. The final step has size at most $A-1+D(2r+u)=P+O_b(r)<2P$. A start at $Y$ itself has zero offset.

In the block starting at $Y$ the ordinary local map is $T_A$. Its input $iP-1-v$ in (4) has ordinary output $(i+1)P-1-z$. Thus (5) allows the indicated substitution with no change of color. Choose a single target phase of the label. For each entry take $j\in[2,\ell+1]$ so that multiplying its shifted residue by $2^{N+j-2}$ reaches that phase. The lemma brings every entry to an offset $0\le y\le2H$ beyond $Y+Q$ without changing its color. The shifted residue there is $y+d_*$ modulo $m$, as $(U+1)Q+e\equiv d_*\bmod m$.

PowerDrift now applies to $[0,2H]$ since $2H=O_b(r)<\lfloor P/4\rfloor^{1/16384}$ eventually. The common extra steps fit in the second block since their total displacement there is at most
$$
 2\lfloor P/4\rfloor^{1/4096}\big(d_*+D(2r+u)\big)=o(Q).
$$
The resulting actual common position has the color of all the entries. $\square$

There are at most $\binom{r+u+p}{p}$ marked indices by distributing at most $p$ units among the digit positions. Thus (5) uses $O_b(r^{p+1})$ tests with $O_b(r)$ choices per test. It is a statement about positions in a block with $N=b^{r+u}$ rows. It does not bound the cost of deciding the color equalities themselves by a polynomial in $r$.

For permanent colors, if two fixed starts of one label never meet, use the indicator of the class of one of them. For all large $r$ at least one test must fail. Using first-exit colors gives a finite sufficient route to the conjecture if (5) can be verified for an unbounded sequence of $r$ for each label. This has not been established.

## 3. A fixed second drift

A variant proves an unconditional assertion about **common** invariants. Suppose $p'\ge a+27D$ is a fixed multiple of $m$. If a function on the nonnegative integers is invariant at both $e$ and $e+p'$ on their respective permitted starts, then it is constant on each label at $e$.

Indeed use the same initial crossing of $jP$ and the same prefix. From this hit use $T_{A+p'}$ on every negative signed input before row $N-1$, and $T_A$ on nonnegative inputs. The rule for $v$ in (4) now has coefficient $a-p'\le-27D$, so the explicit ceiling applies to every entire negative run without marking clocks. A nonnegative restart from this rule has size at most $D(r+u)+p'$ and hence is at most $H$ eventually. The positive estimate is unchanged. During the final $r^2$ steps the negative side still gains at least $Dr-O_b(\log r)$, and at row $N-1$ the ordinary update suffices for both signs. Upper-drift steps use only the first block and preserve color by the second invariance. The congruence of the drifts modulo $m$ preserves the phase computation. The terminal argument of Section 2 therefore works at every sufficiently large scale. The cut $Y$ tends to infinity, proving the assertion.

In particular a coloring distinguishing two members of one label cannot be invariant for an infinite set of drifts in the same residue class modulo $m$. This consequence concerns a single function shared by the drifts. The class indicators supplied by a hypothetical counterexample at one drift are not known to be shared.

The [finite examples](verify_sparse_control.py) exercise the signed rules and the choice of phase with small illustrative constants. They test the controlled paths only. The large-scale hypotheses and the equalities (5) are separate issues.

## 4. A polynomial list of necessary rising edges

The potential failure in (5) can be expressed using just ordinary trajectories at drift $A$. There is no need to choose $d_*$ or $U$ to generate this list. Put
$$
 W=2B+4H+4m,\qquad
 \mathcal L_r=\{x\ge0:\ x+m<Q,\quad
   |x-iP|\le W\ \text{or}\ |x-(i+1)P|\le W
   \text{ for some marked }i\}.
$$
Retain the members of the chosen label at drift $A$ satisfying $F(x+m)>F(x)$. There are $O_b(r^{p+1})$ candidates.

**Necessary condition.** If two fixed orbits of this label at any fixed external drift $e$ never meet, then for **every** sufficiently large $r$ at least one of these candidates has distinct first exits at $Q$ from $x,x+m$ under $T_A$. Its first gap is $m$ or $2m$.

**Proof.** The marked indices are far from the last row. For instance put $k=\lfloor p/D\rfloor+1$. The last $b^{r+u-k}$ integers below $N$ have their top $k$ digits maximal, so no $i-1$ there is marked. All the intervals used below fit strictly inside the first block for large $r$.

Take the coloring of Section 2 to be the indicator of the meeting class of one of the two starts, so (5) must fail when the cut has passed them both. On the first block, equal exits at $Q$ imply equal colors by the ordinary recurrence. Among the points at which (5) fails, use the left input $(i+1)P-1-z$ of that equality and the least permitted $y\in[0,m)$ on the right. These two positions differ by a multiple of $m$, have the chosen label, and have different first exits. We have $z\le 2B+a$ since $s(v)\le v$. Thus between them there is a changing edge of spacing $m$ with left endpoint $w$ within $2B+a+1+m$ of $(i+1)P$.

If this edge is rising it suffices. A falling change is charged as in [RisingEdges, Section 1](RisingEdges.md). Its two neighbors are inside the block and $w\ge A+2m$ for large $r$, since $i\ge1$. A neighboring rising change is still in the specified window. Otherwise a rising edge $x,x+m$ on the label satisfies $T_A(x)\le w<T_A(x+m)$ with $T_A(x)\ge w-m$. Since $0\le s(x)\le D(2r+u)$ and $A=P-Dr-a$, this puts $x$ within $2B+a+1+2m+Dr+a$ of $iP$, which is less than $W$. The two first exits of this rising edge are distinct. $\square$

The polynomial count concerns **starting pairs** on the resonant sequence $A=b^r-D(r+u)$. It gives no polynomial time estimate for evaluating a first exit.

**Limitation of the first boundary.** When $\ell\ge2$, the existence of a changing edge on this list is unconditional for all sufficiently large $r$. In particular eliminating the entire list at $Q$ cannot be used as a route to the conjecture. To see this, color each local position below $Q$ by its actual first exit at $Q$, and each position at or above $Q$ by itself. If (5) held with these colors for the whole label, apply Section 1 twice from the same start, once with $j=2$ and once with $j=3$. Every update would preserve color, so both endpoints would equal the same first exit. Their shifted phases differ by one doubling, which is impossible on a cycle of period at least two. A failure of (5) therefore exists even without a pair of permanently disjoint orbits, and the preceding charging argument still gives a rising edge.

The sufficient condition in Section 2 uses colors preserved **beyond** the first boundary. Alternatively one can restrict (5) to one target phase. See [SingleTarget](SingleTarget.md) for the restricted test and the stronger necessary condition along an ordinary trajectory.
