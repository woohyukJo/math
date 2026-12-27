# A phase collision when the first exact coefficients span three units

Use a sufficiently large radix $b$, $D=b-1=2^\alpha m$ with $m$ odd, and a nonzero doubling label $\mathcal R$ modulo $m$ of period $\ell$. For a drift $e\ge0$ let $N_e(\mathcal R)$ count the permanent classes of $T_e(x)=x+s_b(x)+e$ on the label, allowing independent step counts. Use the rotation orbits of the negative stable cycle as in [RecordRuns](RecordRuns.md). Write $c_i$ for their first exact unit-speed coefficients and put
$$
                    c_-=\min_i c_i,\qquad c_+=\max_i c_i .
$$
A rotation orbit is active if its table at $c_i$ contains an early hit.

**Theorem (hand argument).** Suppose the heights in [PhaseRouteCuts](PhaseRouteCuts.md) are regular on a set of positive lower density. Assume that every rotation orbit is active and
$$
                                c_+-c_-\ge3 .                        \tag{1}
$$
Then $r_*<\ell$ for the constrained minimum rank of [TileRanks](TileRanks.md). In particular $\sup_e N_e(\mathcal R)$ is at most the largest proper divisor of $\ell$. If $\ell$ is prime, all permitted starts on the label meet at every drift.

For every fixed bound on the period and all sufficiently large bases, the regularity assumption follows from [SimultaneousCoverage](SimultaneousCoverage.md). An inactive orbit already gives one class in this range by RecordRuns. Thus the conclusion for **permanent classes** under (1) in this period range does not need either additional assumption. There is no condition on how maxima or minima are distributed around the cycle.

For example, in a sufficiently large even base with a label of period two, there are two rotation orbits. A counterexample on that label would require $|c_1-c_0|\le2$. This improves the necessary bound of three given by [LowerTerminal, (6)](../comparison/LowerTerminal.md). In sufficiently large odd bases the period-two label, when present, has a single rotation orbit. The theorem does not separate two tied phases at one common first coefficient. It does not assert that the hypothesis (1) is realized.

## 1. A small offset forces all the others to be small

Keep $P=b^h$, $H=Dh$, $Q=P/b$, $s=s_b$, $F(x)=x+s(x)$, $C,a_0,\Delta=C-a_0$ as in [RaisedCoefficient](RaisedCoefficient.md), and use $B$ for the coefficient of a block in [PhaseRouteCuts](PhaseRouteCuts.md). Its drift is $\delta_B=P-H-B$. The first offset $x$ at its right boundary has phase $x+2-B\bmod m$ when used by any of the following tests. The stable lift of that phase is given by the same expression modulo $D$.

All coefficients in $[a_0,C]$ have $|B|\le b/5$ for sufficiently large bases. We can always use the row test of PhaseRouteCuts at scale $P$ for two positions within $O_b(h)$ of $0$ or $P$. In fact the coefficient there is $A=B+D-1=b+B-2$. It is allowed by [LinearRows, Section 1](LinearRows.md). We have $A/b\ge 5/6-o(1)$ and $2-U-A/b=\omega+o((\log b)^{-2})$ in the notation of [SpeedEnvelope](../comparison/SpeedEnvelope.md), with $\omega\gg(\log b)^{-2}$. Here use the fixed multiple of $(\log b)^{-2}$ allowed by the proof in LinearRows, or [ExitTiles, Section 6](ExitTiles.md). Thus the windows have positive width relative to $P$ at the given base. The choice of cutoff can be made over these finitely many $B$.

Suppose that $r_*=\ell$. Consider the calculated offsets of the $\ell$ listed members at one regular height sufficiently large for all tests. Assign each member a **predicted** outgoing phase $\chi_j$ in doubling order, $\chi_{j+1}=2\chi_j\bmod m$, using every phase once. Suppose each output $x_j$ is at most $P+H+O_b(1)$ and satisfies one of
$$
 \begin{array}{ll}
      \text{ordinary:}& x_j+2-B\equiv\chi_j\pmod m,\\
      \text{one step earlier:}& x_j+2-B\equiv\chi_{j-1}\pmod m,
                                     \quad x_j=O_b(h).
 \end{array}                                                       \tag{2}
$$
All the constants in these bounds are uniform at fixed base. We claim that if one output is ordinary and at most $H+O_b(\log h)$, then
$$
       \boxed{\quad
       \text{every output is ordinary},\qquad
       \max_j x_j\le H+O_b(\log h),\qquad
       \max_j x_j-\min_j x_j=O_b(\log h).\quad}                      \tag{3}
$$

Start at that output $x_j=x$. If $x_{j+1}=y$ took one step less than predicted, then $x,y$ both fit in row zero and have equal phase. This contradicts $r_*=\ell$ by PhaseRouteCuts. Thus $y$ is ordinary and equation (6) of that note holds, because the actual phases are stable. Now put $d=y-F(x)$.

* If $a_h<d\le\delta_B+1-D$, the placement in Section 5 of PhaseRouteCuts identifies the two members in one step. Here $a_h=O_b(\log h)$ is the natural test drift there.
* If $d>\delta_B+1-D$, then $y>P-H-O_b(1)$, so $x$ is in row zero and $y$ in row one at the scale $P$. The corrected phases agree, again contradicting full rank.
* We must therefore have $y\le F(x)+a_h=x+O_b(\log h)$, since $x=O_b(h)$.

Iterate around the fixed finite cycle. The cumulative increase is $O_b(\log h)$ and the same bound holds on the directed arc from the minimum to the maximum. This proves (3). In particular we did not need a table of possible outcomes at a coefficient one above an orbit's first exact coefficient.

## 2. The two departure times

Take an incoming offset $0\le x\le H+O_b(\log h)$ at coefficient $B\in[a_0,C]$. If $\chi=x+\delta_B\bmod m$ is its phase, predict the outgoing phase $2^{P+1}\chi\bmod m$. The first step gives signed depth
$$
                         v(0)=H+B-1-F(x).
$$
Use physical position $(i+1)P-1-v(i)$ at clock $i$. The phase $v(0)+B-1$ modulo $D$ is the negative of the shifted phase after that first step. The clock-$P$ comparison tag is therefore the negative lift of the predicted outgoing phase.

We verify (2) on **every** such trajectory. No second coefficient transfer is used here. The initial signed entry is between $-O_b(\log h)$ and $H+O_b(1)$. On each negative run the magnitude is at most $H+o_b(h)$ by the physical reverse calculation of RaisedCoefficient, Section 2. Every fresh nonnegative portion has polynomial entry height. By [FirstUnitCoefficient, Section 1](../comparison/FirstUnitCoefficient.md), any first hit of $P$ by clock $P$ has bounded lead and overshoot, and the lead is positive by [PhaseBridgeEntry, Section 2](PhaseBridgeEntry.md). A hit at $P-\tau$ with overshoot $w$ puts the physical path at distance $\tau P+1+w$ below the boundary. The first jump from there leaves it at distance $(\tau-1)P-y$ below the boundary, where
$$
                          y=H-1-B-F(w)-s(\tau).
$$
The remaining $\tau-1$ jumps change the small offset by $O_b(\log h)$ each, by the digit identities of [NextTables, Section 3](NextTables.md). Thus it first crosses after $P+1$ actual steps and has offset $H+O_b(\log h)$.

Without a hit, no physical crossing occurs before clock $P-1$ since the signed chart is valid. A negative depth at that clock gives the earlier crossing after $P$ steps with offset $O_b(h)$. Otherwise the step to clock $P$ crosses, after $P+1$ steps, with offset $P-1-v(P)\le P+H+O_b(1)$ by the last jump bound. This proves (2), including the possibility that a large deficit leaves an offset in the middle of the row.

Two stronger facts apply on a specified rotation orbit. The orbit in each assertion is that of the **negative lift of the predicted phase**.

* If $B\ge c_i+2$ on that orbit, its active signed table by [LowerTerminal, Section 2](../comparison/LowerTerminal.md) gives an ordinary offset at most $H+O_b(\log h)$. Indeed the initial depth fits the range $[-2H,h^{12}]$. A bounded miss from this table gives the bounded offset itself.
* If $B<c_i$, the small alternative of [FirstUnitCoefficient, Section 3, (6)](../comparison/FirstUnitCoefficient.md) applies to the initial or last nonnegative portion, or to a portion ending at a proposed first hit. Its peak is at most $(2+3\Delta)Q+O_b(h)<P/2$ since its table is empty. Thus there is no hit. The earlier crossing from negative depth is allowed, but otherwise the final offset is **at least** $P/2-1$, using the same bound on a nonnegative terminal depth.

These two outcomes cannot coexist for one predicted list satisfying the conditions of Section 1, by (3).

## 3. Descending from the common table

Use any sufficiently large regular height. Start with the $\ell$ members of the table at $C$. Their outgoing phases are all distinct and their offsets are $H+O_b(\log h)$ by the formula for an early hit. Consider successively the blocks
$$
                            C-1,\ C-2,\ \ldots,\ c_-+2 .
$$
The list fits the prefix of PhaseRouteCuts since $\Delta=o(b)$ and $N=o(b)$. If (1) holds then it includes the last displayed block.

At each step the predicted phases use all $\ell$ members because the actual incoming phases do. In particular there is a trajectory predicted on an orbit where $c_i=c_-$. Its coefficient is at least $c_i+2$, so the first stronger fact of Section 2 gives the one ordinary small offset needed in Section 1. The resulting conclusion (3) gives all the actual predicted phases and the required incoming range for the next step. This is a finite induction after fixing $b$.

At $B=c_-+2$ some predicted phase is on an orbit with $c_i=c_+>B$. The second stronger fact of Section 2 contradicts (3). Thus $r_*<\ell$, as claimed. The bound by the largest proper divisor follows from $r_*\mid\ell$ and $\sup_e N_e(\mathcal R)\le r_*$ of TileRanks. The permanent count is at least one since the label is nonempty. $\square$

The [integer checks](verify_phase_route.py) compare the physical prefix sums, one-step choice, phase correction and propagation over predicted cyclic orders. They do not verify the asymptotic assumptions on the base or the exact coefficients.
