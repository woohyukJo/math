# From the two base-six branches to one signed recurrence

Write $P=6^h$, $Q=P/6$, $d=P-5h-4$. At assigned index $I$ and signed height $w$ the physical position is $X(I,w)=(I+1)P-1-w$. The [first-passage argument](LeanSixLaunch.md) reduces the nonzero residues to two starts, $X(Q,9)$ and $X(2Q+1,11)$. Lean now tracks both of them to the last row. The [remaining hypothesis](../../classification/lean/Classification/Six/Signed/Defs.lean) concerns just the normalized phase 1 of a descending signed recurrence.

## The four transitions

In row $r$ write $I=rP+i$ and $c=4-r$. The signed height has the tentative update
$$
 w'=\begin{cases}
 w+s(w)+c-s(i),&w\ge0,\\
 w+5h+c-s(-1-w)-s(i+1),&w<0.
 \end{cases}
$$
Here $s=s_6$. A tentative height at least $P$ is reduced by $P$ and the clock is retained. Otherwise the clock advances. The normalized phase $p$ satisfies
$$
 w-i+c-1\equiv 2^i p\pmod5 .
$$
It doubles on a reset and is unchanged on an ordinary advance or a row transition. The [state invariant](../../classification/lean/Classification/Six/Rows/Advance.lean) bounds the negative height by a reverse ceiling. The [physical step](../../classification/lean/Classification/Six/Rows/Walk.lean) proves the transition for the actual drift $d$, including the negative branch at a row boundary.

These estimates use the reverse bound called `Sort.Scale` in Lean. It exists for all sufficiently large $h$ and in particular requires $h\ge96$. The [combined result](../../classification/lean/Classification/Six/Rows/Pair.lean) gives the following phases upon reaching the indicated rows.

| Assigned index | From 9 | From 11 |
|---|---:|---:|
| $P$ | 2 | 3 |
| $2P$ | 4 | 2 |
| $3P$ | 3 | 4 |
| $4P$ | 3 | 3 |

At $4P$ each height is in $[-6h-1,6h]$. The assertions concern points reached separately on the two orbits. Equal step counts are unnecessary.

**Arrival at $P$.** On the [branch from 9](LeanSixHalf.md), the next reset occurs after $2Q+P/6^7$. All remaining seven-digit prefixes have digit sum at least three. The [upper bound](../../classification/lean/Classification/Six/Rows/Quiet.lean) on each nonnegative portion prevents a further reset and puts the final positive part at most $6h$. On the [branch from 11](../../classification/lean/Classification/Six/Rows/Eleven.lean), removing $2Q$ from the clock gives coefficient two. A level attainment and the finite upper estimate give
$$
 4Q-6h-1\le w\le4Q+2\cdot6^{h-8}+4 .
$$

**Arrival at $2P$.** On the first branch, the [third exclusion](LeanSixGrid.md) delays the reset until after local clock $2P/9$. The [remaining comparison](../../classification/lean/Classification/Six/Rows/LateA.lean) uses coefficient one after removing $2Q$ and gives the upper bound $4Q+2\cdot6^{h-8}+4$ at the end of the row.

On the second branch, the path regains $4Q$ by local clock two. Subtracting this level gives coefficient seven. Speed six gives an [early reset](../../classification/lean/Classification/Six/Rows/Early.lean) by input clock $Q/3+1$. A further reset must occur. The [lower bound](../../classification/lean/Classification/Six/Rows/ForceFour.lean) uses the levels $2Q/3$ and $2Q$, followed by the coefficient-three deadline. The exact [phase-one exclusion](LeanSixOne.md) delays this reset until after $Q+P/6^7$. To apply it despite possible negative states, [retain the exact path](../../classification/lean/Classification/Six/Rows/Progress.lean) from the most recent small nonnegative entry. The resulting phase is 2, and the remaining prefixes keep the height small.

**Arrival at $3P$ and $4P$.** Both paths reset in the coefficient-two row. On the [first branch](../../classification/lean/Classification/Six/Rows/FirstEnd.lean) the initial gap to $P$ gives a sufficient delay by a simple bound on each gain. On the [second branch](../../classification/lean/Classification/Six/Rows/SecondEnd.lean) the finite speed bound puts the reset in the last sixth. In the coefficient-one row [only phase 4 needs another reset](../../classification/lean/Classification/Six/Rows/FinalRow.lean). Both branches end in phase 3.

## The signed assertion

Set $K=5h$, $U=6^{\lfloor K/10\rfloor}$ and $W=6^{\lfloor K/25\rfloor}$. During the last row put $t=P-1-i$ and $y=-1-w$. [Complementing the clock](../../classification/lean/Classification/Six/Signed/Complement.lean) gives the following update from $t$ to $t-1$.
$$
 y'=\begin{cases}
 y+s(y)-s(t-1),& y\ge0,\\
 y+K-s(-1-y)-s(t),& y<0.
 \end{cases}
$$
The [last-row bound](../../classification/lean/Classification/Six/Rows/Last.lean) and [terminal reduction](../../classification/lean/Classification/Six/Signed/Terminal.lean) put both inputs at clock $U$ in
$$
 |y|\le W,\qquad 2^U(y-U+2)\equiv1\bmod5.
$$

**[Proved in Lean](LeanSixComplete.md).** For arbitrarily large $\ell$, put $h=6^\ell+11$. Every pair of inputs in this set has the same value at clock zero. The [hand proof](SixIntervals.md) invokes [signed descent](SixSigned.md) to obtain this condition.

The [formal implication](../../classification/lean/Classification/Six/Signed/Reduction.lean) shows that this assertion suffices. Equal terminal heights give a common physical position within the translated suffix, and the earlier sorting argument gives the full criterion for every drift.

## Illustrative checks

The [direct orbit calculation](verify_six_rows.py) uses integer positions and ordinary digit sums. At $h=5,6,7$ it gives the displayed phases and equal final offsets 84. At $h=4$ the final offsets are 62 and 24. These small scales are outside the large-scale proof. Different terminal values at one index do not preclude a later meeting.
