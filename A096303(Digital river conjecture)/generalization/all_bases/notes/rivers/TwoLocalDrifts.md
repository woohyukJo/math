# Two local drifts force different partitions

Let $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$ and $T_e(x)=x+s(x)+e$. A coloring is invariant if $c(T_e(x))=c(x)$ for each permitted start. Its set of colors can be arbitrary. The label of a start is the doubling cycle of $x+e\bmod m$.

We strengthen [InvariantMatrix](InvariantMatrix.md) for finite color sets. The idea is to use an equality of partitions as permission to make an independent choice at each step. The original drift stays fixed. Each extra choice preserves color only under the hypothetical equality.

## 1. Steering with two choices

Fix a positive integer $J$ tending to infinity and choose $J\le d_*<2J$ by [PowerDrift](PowerDrift.md). Put
$$
 A=d_*-1,\qquad K=\lceil2\log_b J\rceil,\qquad P=b^K.
$$
Use any integer $p$ with
$$
 m\mid p,\qquad 3DK\le p,\qquad 3p\le J^{1/16384}. \tag{1}
$$
For all sufficiently large $J$ such $p$ exist. Fix any constant $C>0$. Consider a coloring $f$ on the integers $[0,2P)$ satisfying all three rules:
* Below $P$ use $f(x)=f(T_A(x))$, including the step across $P$.
* For $0\le x<T_{A+p}(x)<P$ also require $f(x)=f(T_{A+p}(x))$.
* For $P\le P+y<P+T_{d_*}(y)<2P$ require $f(P+y)=f(P+T_{d_*}(y))$.

**Lemma.** Among starts $0\le x\le CJ$ the color depends only on the doubling cycle of $x+A\bmod m$.

**Proof.** Choose one phase in each cycle as a target. For each start $x$ choose an integer $n$ such that $2^n(x+A)$ has its target residue and
$$
 n(A+p/3)\ \le P+2p-x\ \le n(A+2p/3). \tag{2}
$$
The interval of possible real $n$ has length
$$
 \frac{(P+2p-x)p}{3(A+p/3)(A+2p/3)}\gg_{b,C}p ,
$$
since $J^2\le P<bJ^2$ and $x=O(J)$. This tends to infinity and so covers every class modulo the cycle length, which is at most $m$. Write $v=(P+2p-x)/n$.

Starting at $x_0=x$, compare $x_i$ with $x+iv$. If the error $w_i=x_i-x-iv$ is nonnegative, choose $T_A$, otherwise choose $T_{A+p}$. Do this through time $n-1$, leaving one update. From an input below $P$, the first choice changes the error by an amount between $-2p/3$ and $DK-p/3\le0$. The second changes it by an amount between $p/3$ and $2p/3+DK\le p$. Therefore $|w_i|\le p$. The estimate validates itself through time $n-1$, since
$$
 x_i\le P+3p-v<P\qquad(i\le n-1)
$$
for all large $J$. All these choices preserve the color by the first two rules.

For the last step use $T_A$ regardless of the error. The new error is in $[-p-2p/3,p]$, so the first point across $P$ is $P+y$ with $0\le y\le3p$. By (1) both choices double the shifted phase modulo $m$. As $P\equiv1\bmod m$,
$$
 y+d_*\equiv P+y+A\equiv 2^n(x+A)\pmod m .
$$
All starts with the same label have reached the same phase. PowerDrift now merges their offsets at one common additional time at most $2J^{1/4096}$. All those steps fit in the second block, by the bound
$$
 3p+2J^{1/4096}(2J+DK)<P .
$$
They preserve the color by the third rule. This proves the lemma. $\square$

## 2. Pairwise separation on many shorter blocks

Suppose $c$ is invariant at a fixed external drift $e$ and two fixed starts of one label have different colors. Form the rows
$$
 c_u(v)=c(u b^h+v),\qquad b^{h-1}\le u<b^h,\quad 0\le v<b^h .
$$
Use $\delta=1/16384$. For all large $h$ there is a set of
$$
 \gg_b h^\delta/\log h \tag{3}
$$
rows with the following property. For **each** two of them, the partitions into equal colors differ on each of at least
$$
 \gg_b b^h/h^{5/2} \tag{4}
$$
disjoint aligned intervals of length $P\asymp_b h^2$. The intervals can depend on the pair.

To see this let $J=\lfloor3Dh/5\rfloor$ and use Section 1. Put $H=h-K-1$. Choose one $h$-digit prefix $u$ for each integer weight $s(u)$ in a progression of step $m\lceil3DK/m\rceil$ contained in
$$
 [A-e-DH/2,\ A-e-DH/2+J^\delta/4] ,
$$
starting at the ceiling of the lower endpoint and extending as far as possible. The lower endpoint is at least $Dh/10-O_e(1)$ and the upper endpoint is at most $7Dh/10+O_{b,e}(\log h+h^\delta)$. Every weight in this progression is attainable for large $h$ by a leading 1 and the remaining units in the lower digits. Its size gives (3). For any two chosen prefixes with increasing weights write $u,u'$ in that order and put $p=s(u')-s(u)$. Then (1) holds.

Choose $0\le w<b^H$ satisfying $s(w)=A-e-s(u)$. This integer weight is within $J^\delta/4$ of $DH/2$. By the [central digit sum bound](FrequentIntervals.md), Section 2, there are $\gg_b b^H/\sqrt H$ choices, giving (4). For each $w$ take $V=bwP$. The two consecutive blocks
$$
 [V,V+P),\qquad [V+P,V+2P)
$$
fit within the suffix, including when $b=2$. In the first row $c_u$ their effective drifts are $A$ and $A+1=d_*$ because $s(bw)=s(w)$ and $s(bw+1)=s(w)+1$. In the first block of $c_{u'}$ the effective drift is $A+p$.

Suppose the two partitions agree on the first block. Whenever a $T_{A+p}$ step remains in that block, it preserves $c_{u'}$ there and therefore preserves $c_u$ there as well. The other two rules of Section 1 follow from actual invariance of $c$ in the first row. In particular the **last** step into the second block is justified solely by the first row. Thus $f(z)=c_u(V+z)$ satisfies all three rules.

Both originally chosen starts enter the interval beginning at $u b^h+V$ at offsets below $e+2Dh$, by the digit count below that cut. They are earlier than the cut for large $h$. These offsets lie below $CJ$ with, for instance, $C=5$ for all large $h$, and have the same label calculated with $A$ since $u b^h+V+e\equiv A\bmod m$. Their colors are distinct by actual invariance. This contradicts Section 1. The first blocks for distinct $w$ are disjoint. $\square$

## 3. Consequences for ranks and digit computations

If the coloring takes $r$ different values on the table and has matrix rank $t$ over a field containing those values, it has at most $r^t$ distinct rows: the entries on a column basis determine the entire row. Distinct partitions in particular require distinct rows. Thus under the separation hypothesis,
$$
 t\log r\ge \delta\log h-\log\log h-O_b(1). \tag{5}
$$
In particular the indicator of a single meeting class, if it separates two members of one label, has
$$
 \operatorname{rank} M_h\ge \delta\log_2 h-\log_2\log h-O_b(1)
$$
over **every** field. An invariant computed by reading the first $h$ digits from the left and sending a state to the remaining computation needs at least the number of states in (3), even with length-dependent transitions.

For an invariant with arbitrary range use [SparseClocks](SparseClocks.md): it cannot take more values than the number of classes represented below $b^{2h}$. Thus with $H_h=1+\log(2+e+\log_b^*(b^{2h}))$ we get
$$
 \operatorname{rank} M_h\gg_b \frac{\log h}{\log(2+H_h)}
$$
over any field of values.

There is no need to retain the whole suffix for these rank bounds. In the proof of Section 2 the choice of $w$ depends only on the lower weight of the pair. For each chosen weight except the largest, take just one $w$ of the required weight, for example by filling digits from the right. Retain its $P$ consecutive columns. This gives $O_b(h^{2+\delta}/\log h)$ columns in all, determined independently of the coloring, on which every pair of the selected rows still has different partitions. Thus (5) holds already on this restricted table. The weaker growth estimate in [InvariantMatrix](InvariantMatrix.md) uses only $O_b(h)$ columns.

The proof of (3) and (4) works unchanged for a coloring preserved by steps inside $[0,b^{2h})$ provided the two initial starts are below $b^{2h-1}$. For example, if the conjecture fails at the fixed drift, the first-exit partitions at $b^{2h}$ must satisfy these restrictions for every sufficiently large $h$. Finding even one equality of the two local partitions specified in Section 2 at arbitrarily large heights would suffice to exclude a counterexample. We have not proved that such equalities occur. The decisive missing point is that the second drift in the lemma is justified only by the additional partition relation.

The [integer examples](verify_two_drifts.py) use the same tracking rule, including the compulsory lower last step, and directly check the subsequent meetings in two finite configurations. These checks do not use the asymptotic size requirement in (1). They do not prove that two arbitrary paths at a single drift can use the extra steps.
