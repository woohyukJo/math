# Passing from a covered table to smaller terminal coefficients

Use $D=b-1=2^\alpha m$, $m$ odd, in a sufficiently large base, $F(x)=x+s_b(x)$ and $T_d=F+d$. On one nonzero physical label $\mathcal R$ of length $\ell$ let $\mathcal P$ be the stable lift of its negative modulo $D$. Use the first coefficients $c_j$ on the minimal rotation orbits $\mathcal P_j$, and $a_0,C,\Delta=C-a_0$ as in [HalfCell](HalfCell.md). We assume **(1) of HalfCell at $S=0$**. No order condition on the period is used. All conclusions about the unrestricted meeting problem in this note are conditional on the specified hypotheses.

From [TileRanks](TileRanks.md) take the integer $r$ satisfying
$$
        \sup_{e\ge0}N_e(\mathcal R)\le r,\qquad r\mid\ell . \tag{1}
$$
The coverage needed there follows from HalfCell. The next test uses more than just the leads of the table at $C$.

## 1. The table one coefficient lower

Assume $\Delta\ge1$. At $A=C-1$, mark the following tags of $\mathcal P$ by their records.

* On each orbit with $A=c_j$ use the entire exact table of [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md).
* On each active orbit with $c_j+2\le A$ use the signed table of [LowerTerminal](../comparison/LowerTerminal.md).
* Leave all other tags unmarked. In particular the case $A=c_j+1$ does not receive a table by either of these rules.

Count the marked hits by $n_+$ and the marked misses by $n_-$. A hit has positive lead and a miss has a bounded deficit. These properties refer to the stabilized tables.

**Theorem.** Under the hypothesis above,
$$
                 \boxed{\qquad r\le\ell-\min(n_+,n_-).\qquad} \tag{2}
$$
In particular if both counts are positive, $r$ is a proper divisor of $\ell$, so it is at most $\ell$ divided by its least prime factor. **If $\ell$ is prime, both counts positive suffice for one class at every drift on this label.** This does not assert that the two types always occur.

For example, if there is just one rotation orbit and $C=c_0+1$ (here $c_0$ denotes that orbit's first coefficient), a mixed first table suffices in the prime-length case. We do not need a universal launch hypothesis at this first coefficient. A typical launch after a **specified previous hit** will suffice.

## 2. The earlier block in the same physical prefix

Write $P=b^h$, $H=Dh$, $Q=P/b$. For $0\le t\le\Delta$ take the natural test with terminal coefficient $A_t=C-t$, positive drift $a\le h$ in the allowed progression, and exponent $k$ given by
$$
                        a+Dk=P+H-A_t .
$$
The last block of width $P^2$ before $b^k$ has coefficient $A_t$, meaning local drift $P-H-A_t$. The $t$ preceding blocks have coefficients $C,\ldots,C-t+1$ in chronological order. Earlier still the coefficients are $C+j$ in descending order for $1\le j\le J_*-\Delta-1$ in HalfCell. All these facts follow because the prefix just below the cut in units of $P^2$ ends in maximal digits, and $t+J_*-\Delta-1<b$. The starting positions are below $2P$ and all steps before the cut have size below $2P$. The paths therefore enter this list with stable phase in the usual range $[0,P+H+O_b(1)]$, by the immediately preceding block's digit bound.

There is one set of heights of positive lower density on which **all** these paths visit the early list of $C$ in its block, simultaneously for the choices of $t,a$. For precision, the last $C$-block now ends at $Y=b^k-tP^2$, which need not be a power. Apply the proof of HalfCell to a failure at **any** of these positions. Through the step leaving each block the local rule and the label are unchanged. An accepted entrance down to block two gives the prescribed early point relative to $Y$. Otherwise the same exceptional blocks $3\le j\le J_*-\Delta-1$ relative to $C$ occur. Every loss estimate of Sections 2–4 there depends only on this list of coefficients and the stable label. One charges one witness at a failed height, regardless of the choice of $t,a$, with no sum over these choices. Thus the same density estimate holds. This argument does not assume that images at two different boundaries are identical.

## 3. A prescribed input to the next block

At the entrance to any block of coefficient $B$ following a **known** terminal record, the offset is given as follows. A miss gives a fixed nonnegative integer $e$ by subtraction of the boundary. After an early hit $(\tau,w)$ in the preceding block of coefficient $B+1$, it is $x$ obtained from
$$
 H-1-(B+1)-F(w)-s_b(\tau)
$$
by $\tau-1$ updates $z\mapsto F(z)-(B+1)-s_b(u-1)$ for $u=\tau-1,\ldots,1$. In particular $x=H+O_b(\log h)$, as in [LeadGraph, Section 3](LeadGraph.md). The finite list of formulas makes sense whether or not a particular input is realized for that height.

Take the first ordinary step of the new block separately. At clock zero the signed depth is
$$
                         y_0=H+B-1-F(x) . \tag{3}
$$
If $\chi$ is the phase of the entrance, then $y_0+B-1$ modulo $D$ is the stable lift of $-2\chi$. This follows from the phase identity of [RaisedCoefficient](RaisedCoefficient.md) and the step just taken. Thus the new normalized phase is prescribed. It belongs to some orbit $\mathcal P_j$.

**Claim.** If the tag on this orbit at coefficient $B$ is marked by either rule of Section 1, the trajectory produces the marked record for a density-one set of $h$. The output phase at the next physical boundary is
$$
                                2^{P+1}\chi\bmod m . \tag{4}
$$
This holds simultaneously over all the finitely many specified input formulas and labels of their records.

For the signed table (3) is directly in its allowed range for large $h$. Suppose $B=c_j$. A miss in the preceding block gives $y_0$ equal to $H$ plus a constant. By [TypicalLaunches](../comparison/TypicalLaunches.md) at clock zero this start is successful at $c_j$ for density one of $h$ in the required progression.

For a preceding hit, put $R=F(x)-H-B$. This is a sum of $\tau$ digit sums plus a constant, and is nonnegative for density one of $h$. Then $y_0=-1-R$ and the negative physical rule gives
$$
                       y_1=H+B-2-F(R). \tag{5}
$$
To apply Section 2 of TypicalLaunches take $X=H$, $V_{\tau-1}=x$, $V_\tau=F(x)$ and its two constants $-B,B-2$. This is exactly its change of variable. The preimage of the exceptional set for ordinary success at **clock one** has density zero. Both assertions remain true on $H=Dh$. The phase at that clock is the prescribed one by doubling. If the phase depends on $h$, take the finite union of the failing subsets of the allowed height progressions, each of density zero. No distribution of phases as $h$ varies is needed.

An ordinary success here yields the unique record at $P$ for the deadline tag. Indeed the start is $O_b(h)$, and a failure to have a record at this cut would leave a gap greater than $h^5$. The late bound of FirstUnitCoefficient on the excess above $P$ then leaves a fixed fractional gap at $bP$, and repeating this argument at each larger power contradicts unit speed. No earlier physical repetition occurs before the first hit. A hit at clock $P-\tau'$ gives the physical point at distance $\tau'P+1+w'$ below the next boundary and takes $\tau'$ further steps to cross it. A miss $[e']$ at clock $P$ gives the offset $e'$ itself. In either case the total is $P+1$ steps including the separate step in (3), proving (4). The signed table has the same count since a change of sign is not a repetition.

## 4. Why a mixed list costs rank

Apply the preceding argument at $t=1$. There are $\ell$ possible previous hits, one per entrance phase at the end of coefficient $C$. Formula (4) permutes the $\ell$ phases. Thus among these possibilities precisely $n_+$ are known to give offsets $H+O_b(\log h)$ and $n_-$ are known to give bounded offsets. Each unmarked possibility still gives at most one offset by determinism.

For each $h$ choose an eligible $a$ between $h^{1/3}$ and $2h^{1/3}$. With $A=A_1$, [ExitTiles, Section 6](ExitTiles.md) forbids both groups of marked offsets from appearing in this one image for density one of $h$. Its row coefficient hypothesis holds throughout the present range since $A\in[a_0,C]$. We may intersect this assertion with Section 3 and the positive lower density conclusion of Section 2. Thus the rank is at most $\ell-\min(n_+,n_-)$ at arbitrarily large heights. But at these drifts $a$ the exponent $k\asymp_b b^h$ is below $b^{b^{a/c}}$ for any fixed $c>0$ eventually. The lower bound at a fixed parameter of eventual constancy in TileRanks gives rank at least $r$. This proves (2). $\square$

## 5. Further consecutive coefficients

For each $1\le t\le\Delta$ we have another finite conditional test. Index the $\ell$ possibilities by exit phase from the $C$-block. At step $s=1,\ldots,t$, rotate each by $P+1$ positions on the cycle to obtain its output phase by (4). Use its negative stable lift as the deadline tag at $B=C-s$, marking by the two rules with $B$ in place of $A$. Keep the type at the last step only for possibilities marked at **every** step. Once a step has an unknown transition, retain the initial possibility as unknown for this test. Denote the two final counts by $n_\pm(t,P)$.

All the formulas through these fixed finite lists hold simultaneously for density one of $h$, by Section 3. The same intersection as above works for all $t$ at once. In particular one has
$$
 r\le\ell-\min_{v\in\mathcal V}\,
                     \max_{1\le t\le\Delta}\min(n_+(t,v),n_-(t,v)),
$$
where $\mathcal V$ is the eventual set of residues of $b^h\bmod\ell$. We take the least improvement over possible residues because positive density need not supply every one. At $t=1$ the counts are independent of $v$.

This argument uses neither a computed stabilization order nor an assertion that all orbits at the first coefficient launch from all heights. The [integer checks](verify_next_tables.py) compare (3)–(5) and the terminal formulas with the ordinary map and test the counting rule on finite lists.
