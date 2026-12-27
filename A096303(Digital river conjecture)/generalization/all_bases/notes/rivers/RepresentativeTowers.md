# Bounded representatives across a sequence of increasing cutoffs

Let $D=b-1=2^\alpha m$ with $m$ odd. Use $T_d(x)=x+s_b(x)+d$, with integer $d>0$ and nonnegative integer $x$. Fix a nonzero label $\mathcal R$ for $x+d\bmod m$, of period $\ell$. A representative at $d$ is one of the $\ell$ integers
$$
                  0\le v<m,\qquad v+d\bmod m\in\mathcal R .
$$
We allow different iteration counts. We give an unconditional large-base version of [BoundedRepresentatives](BoundedRepresentatives.md) for a family of drifts near powers. We need only a density estimate for the early table. In particular we do not assume its coverage at every large height.

## 1. The family and the result

Use $C,a_0,K,\omega=1-U-a_0/b$ of [TwoSlopes](TwoSlopes.md) and [SuccessiveRows](SuccessiveRows.md) on the negative stable lift of the label. Set
$$
         I=\left\lfloor\min(0.40K,b\omega/8)\right\rfloor .
$$
Thus $I\gg b/(\log b)^3$. On long cycles $\ell\ge b^{3/4}$ the first term is the smaller one. For an integer $n$ consider the following drifts, one for each pair of indices:
$$
 \begin{gathered}
      n\le p\le\lfloor 3n/2\rfloor,\qquad 0\le i\le I,\qquad
      P=b^p,\qquad
      A_i=C+i,\qquad
      d=d_{p,i}=P-Dp-(A_i+D-1).
 \end{gathered}                                                    \tag{1}
$$
In particular $d\equiv 2-A_i\bmod D$. At fixed $p$ the drifts are consecutive. Write
$$
   H_1=\lceil b^{7n/4}\rceil,\qquad H_{j+1}=b^{H_j},\qquad
   X_j=b^{\,b^{H_j-2}},\qquad Y_j=b^{\,b^{2H_j+1}}.
$$
Let $a_{\mathcal R}$ be any allowance in [ProgrammedExits, (1)](ProgrammedExits.md), so it can be taken to be $1+O((\ell\log b/b)^2)$. Put $a=\min(\ell,a_{\mathcal R})$.

**Theorem (hand proof candidate).** For all sufficiently large bases, then all sufficiently large $n$ at that base, and **every** positive integer $s$, delete at most
$$
 \boxed{\quad
    3\min(s,3)(\ell-1)+3\max(0,s-3)(a-1)
                       \quad}                                      \tag{2}
$$
individual drifts from (1). At every remaining drift and each $1\le j\le s$ the following holds:
$$
 \boxed{\quad
  \text{Every start of the label through }X_j
                 \text{ meets a representative by }Y_j .
         \quad}                                                     \tag{3}
$$
The lower threshold on $n$ is independent of $s$. Thus for $s$ fixed, with at most a bounded number of exceptions in the exponents $p$, **all** the drifts at $p$ work. One can even take $s$ proportional to $n$ with a small constant at the fixed base and keep entire intervals of drifts. The conclusion for fixed $s$ covers any prescribed fixed height of an exponential tower in $d$ by choosing $s$ large enough.

There is a further count at the same cutoffs. At $j\ge4$ at most $a$ of the representatives are needed in (3). At each earlier $j$ the bound is $\ell$. The assertion under (2) is meaningful when the deletion allowance is smaller than the given family. It does not provide an infinite-time partition at any one fixed drift.

## 2. A rank comparison at one height

Use the natural rank $R(d,k)$ of [NaturalRanks](NaturalRanks.md) on this label. Fix a candidate $d=d_{p,i}$, a stage $j$, and a height $h\in[H_j,2H_j]$ at which the $A_i$ test in TwoSlopes covers all entrances. Put
$$
       B=b^h,\qquad J_h=B+Dh-A_i,\qquad
                         k=(J_h-d+1)/D .
$$
Then $k$ is integral, $k\asymp_b b^h$, and $d\ll b^{3n/2}$. Let $U_d(h)=R(d+1,k-1)$ and $L_d(h)=R(d-1,k+1)$. Natural propagation gives $L_d(h)\le U_d(h)$. We will need two counts at the intermediate drift $d$.

1. The number of first offsets at $b^k$ from **all** starts of this label below $b^{k-1}$ at $d$ is at most $U_d(h)$. Indeed the first child of width $b^{k-1}$ supplies natural inputs for the second one, of drift $d+1$. All later updates are deterministic.
2. The number of these offsets coming from a set $S$ of starts inside
$$
                         Dh+[-C_b\log h,C_b\log h]                   \tag{4}
$$
is at least $L_d(h)$, for a fixed sufficiently large $C_b$. At drift $d-1$ take the natural inputs for the exponent $k+1$, all below $J_h+D$. They reach the cut $b^k$ before their last exit. Their first offsets there form $S$, with the correct label at drift $d$. In the last child of width $b^{k-1}$ before that cut, the drift is $d-1+D$ and the natural input bound is $J_h$. Every trajectory enters this child in the required range by the preceding jump bound. Since $d-1+D\le B/2$, the natural coverage of TwoSlopes applies at that child, with terminal coefficient $A_i$. Its early hits give precisely the bound (4) by [LeadGraph, Section 3](LeadGraph.md). All the sets of early data at this base are finite. The paths from $S$ now run with local drift $d$ through the next block of width $b^k$. Any identification at its exit is preserved through the original exit at $b^{k+1}$, proving the lower count.

Suppose every member of $S$ meets a representative at drift $d$ strictly below $b^k$. Equality $U_d(h)=L_d(h)$ then gives (3) at this stage. Indeed the representative images at $b^k$ already supply **all** first offsets in the first count. Also $X_j<b^{k-1}$, and these first positions are at most $b^k+d+Dk<Y_j$. Only $U_d(h)$ representatives are needed. Uniformly in the stages,
$$
 U_d(h)\le
 \begin{cases}
   \ell,&1\le j\le3,\\
   a,&j\ge4 .
 \end{cases}                                                       \tag{5}
$$
The first bound holds for all stages by TwoSlopes, since $d+1\le(k-1)^{1/2}$ and the natural domain at $d+1$ is below $b^{k-2}$. For the second, $k\asymp_b b^h$ and $h\ge H_4$ give $\log_b^{(4)}(k-1)\ge H_1/2$ for large $n$. Thus $d+1\le c_b\log_b^{(4)}(k-1)$ even with the fixed small constant of ProgrammedExits. The same domain inclusion applies.

## 3. Starting the induction with a row

We show that at stage one we may require the representatives in Section 2 by a condition on $h$ occupying a positive proportion of every interval of length comparable with $H_1$ inside $[H_1,2H_1]$. Constants of comparison may depend on the base.

In SuccessiveRows take the row coefficient $A_i+D-1$, giving exactly drift (1). It satisfies the upper coefficient condition there: the left-hand width, as a fraction of $P$, is
$$
          2-U-(A_i+D-1)/b-\eta
                  =\omega-(C-a_0+i)/b+2/b-\eta\ge \omega/2
$$
where $\eta=400\omega\log\log b/\log b$, and even with $2\eta$ the width is positive. This uses $C-a_0=o(b\omega)$ and the choice of $I$. The lower coefficient condition and the frequency of high phases hold since $A_i+D-1\ge0.8b$ eventually. In every $O(\log b)$ steps of a nonzero doubling cycle there is an occurrence in $[D/2,3D/4)$, by taking the final high phase of a consecutive run of high phases and using the doubling rule on both runs. These checks allow common cutoffs for the finitely many row coefficients.

Use heights for which some integer $l$ satisfies
$$
                  \omega P/8\le lP-Dh\le\omega P/4 .               \tag{6}
$$
Here $l=O_b(H_1/P+1)=o(P)$ since $P\ge b^n$. The error in (4) is $o(P)$, so all $x\in S$ fit the row of index $l$ in SuccessiveRows. The bounded representative $v$ with $v+d\equiv2^{-l}(x+d)\bmod m$ fits row zero. They meet before a position $O_b(P^2)$, well below $b^k$. In each interval of length at least $c_b' H_1$ with any fixed $c_b'>0$, (6) holds at a fraction at least $\omega/10$ for large $n$. Indeed $(P,D)=1$ and $P\le b^{3n/2}=o(H_1)$, so the exact residue test on each $P$ consecutive heights suffices.

At stage $j>1$, for a drift surviving the preceding stage, every member of $S$ satisfies (3) at stage $j-1$. In fact $3D H_j<X_{j-1}$ and $Y_{j-1}<b^k$ for all large $n$, uniformly in $j$. Thus Section 2 applies at **every** covered height in this interval. The row condition (6) is used only at stage one.

## 4. Counting failures across the drifts

By (1) of TwoSlopes the bad heights for **any** of the tables under consideration on the label have upper density $o_b(\omega)$. Indeed $\omega\gg(\log b)^{-2}$ and the bound there beats every fixed inverse power of $\log b$. For all sufficiently large bases, then all sufficiently large $n$, each $[H_j,2H_j]$ therefore has fewer than $\omega H_j/1000$ bad heights. This is simultaneous over the unbounded list of stages because every $H_j$ is above the fixed threshold.

Divide the interval into $4\ell$ equal parts, using integer rounding. More than $\ell$ parts have bad fraction below $\omega/20$. For any candidate drift, each such part supplies a covered height, with (6) as well when $j=1$. Discard the first and last three heights of each part if necessary. The positive margins in the counts are unchanged. All choices concern **the same label**, with the same set of bad heights for the whole family.

Call a surviving drift bad at the current stage if the representative conclusion with the count in (5) fails there. At every test height just supplied, Section 2 gives
$$
                               L_d(h)<U_d(h).                        \tag{7}
$$
Take such drifts in increasing order spaced by at least three. Assign their test heights in decreasing order, one per good part, using at most $\ell$ drifts for a contradiction. For consecutive choices $d<d'$ with heights $h>h'$,
$$
                               U_d(h)\le L_{d'}(h').                 \tag{8}
$$
Indeed put $s'=d'-d-2\ge1$. Apply NaturalRanks, (1), from $(d'-1,k'+1)$ to $(d+1,k-1)$. The exponent bounds are
$$
             k'+1+s'\le k-1\le\psi^{s'}(k'+1),\qquad
                      \psi(v)=v+\lfloor(b^v+1)/D\rfloor .
$$
The lower bound holds since $h\ge h'+3$, $k\asymp_b b^h$ with leading factor $1/D$, and $d'=O(b^{3n/2})$. For the upper bound even one application of $\psi$ suffices, as $h\le2H_j$ and $k'\gg_b b^{H_j}$.

All ranks are positive. Thus (7)–(8) permit at most $\ell-1$ such drifts at the first three stages and $a-1$ thereafter. Select the least remaining bad drift and omit it and the next two integers, then repeat. This costs at most three times the size of the spaced list. Summing over stages proves (2). $\square$

**Quantifiers.** For any fixed number of stages, the deletion bound is independent of $n$. For instance even $s=\lfloor n/(24\ell)\rfloor$ loses at most $n/8$ drifts, whereas the exponent interval alone contains at least $n/2$ choices. For any fixed $i$, the set of exponents failing a fixed number of stages has size $O_{b,s}(1+\log X)$ through $X$, by covering with intervals of ratio $3/2$. The argument concerns those choices of drift. It does not promote a positive proportion of admissible heights to a statement about every height at a given drift.

The [checks](verify_representative_towers.py) verify the residue count, the two rank inequalities by direct finite iterations, and the stage deletion argument on chains of integers.
