# Two local conditions on each octal label

[OctalSides](../../classification/lean/Classification/OctalSides.lean) gives a conditional classification for every fixed drift. It uses the four-block placements of [LeanOctal](LeanOctal.md). Put $P=8^h$, $Q=P/8$, $R=P/64$ and $L=P/512$. The conditions below apply to all sufficiently large levels of the indicated placement. Exact nonnegative comparisons use
$$
 v_{t+1}+s_8(t)=v_t+s_8(v_t)+c.
$$
An entry may be at any clock. A delay through $T$ means that such a path cannot have an output at least $P$ at a clock at most $T$.

## Sufficient conditions

| Physical label | First block | Delay condition |
|---|---|---|
| $(1,2,4)$ | Its arrival offset $u$ in the second block satisfies $8u\le63h$ or $2Q\le u+R+8^{h-17}$. | At $c=4$, from height at most $6Q+R+8^{h-17}$, through clock $R$. |
| $(3,6,5)$ | Every assigned distance at clock $Q$ satisfies $w\le5L+8^{h-17}$ or $w\ge R-14h$. | At $c=3$, from height at most $5L+8^{h-17}$, through clock $2Q+8^{h-8}$. |

The first row is [LeanFourth](LeanFourth.md). For the second, a large input at $Q$ forces a repeat before input $3Q$ by the theorem below. After such a reset the last nonnegative portion begins small. If no input at $Q$ is large then the other side of the split supplies the required initial bound. Removing the clock prefix $Q$ changes the coefficient from four to three. The delay condition excludes repeats throughout $[3Q,3Q+8^{h-8})$. See [OctalSplit](../../classification/lean/Classification/OctalSplit.lean).

If a later repeat occurs the late-repeat bound applies. Otherwise remove the clock prefix $3Q$ and apply the aligned lower bound at coefficient one, including recovery from a negative distance. Retaining the attained level $5Q$ until clock $P$ gives an input at most $3Q+14h$ in the next block. See [OctalFiveHold](../../classification/lean/Classification/OctalFiveHold.lean) and [OctalFirstQuiet](../../classification/lean/Classification/OctalFirstQuiet.lean). In that interval an early repeat is forced. On the other input interval the starting height is already small. The same delay condition therefore excludes repeats in the [required middle window](LeanQuiet.md) by [OctalThreeQuiet](../../classification/lean/Classification/OctalThreeQuiet.lean).

## Why the large input works

At coefficient three on physical label $(3,6,5)$, every start at clock zero with height at least $R-14h$ reaches $P$ by $2Q$ for $h\ge64$. This is the unconditional theorem [Early.jump](../../classification/lean/Classification/OctalEarlyInduction.lean).

First a comparison from clock 0 through 3 at any nonnegative height reaches $P$ by $3Q$ for $h\ge5$. The [base proof](../../classification/lean/Classification/OctalEarlyBase.lean) uses three scalar calculations through clock 7171 at $h=5$. In the induction the first copy reaches $8R$ by $3R$. The [boundary transfers](../../classification/lean/Classification/OctalEarlyTransfer.lean) recover a target by at most three further steps. The successive steps, in units of $R$, are as follows.

| Starting clock and position threshold | Next conclusion |
|---|---|
| $(3,8)$ | Coefficient one gives 13 by 8. Retention gives at least 12 at 8. |
| $(8,9)$ | Coefficient four gives 16 by 9. |
| $(9,16)$ | The smaller coefficient-three comparison gives 24 by 12. |
| $(12,24)$ | Coefficient one gives 28 by 16. Retention gives at least 27 at 16. |
| $(16,24)$ | Coefficient four gives 64 by 24. |

The translations use [OctalEarlyLocal](../../classification/lean/Classification/OctalEarlyLocal.lean) and [OctalEarlyCopy](../../classification/lean/Classification/OctalEarlyCopy.lean), with the [retention estimate](../../classification/lean/Classification/OctalEarlyHold.lean). Each permits an output beyond the target.

Finally the [approach to the first power](../../classification/lean/Classification/OctalEarlyApproach.lean) gives $8R$ by $R$ from the larger initial height. The smaller coefficient-three comparison now gives $16R$ by $4R$. A coefficient-one transfer gives $20R$ by $8R$, with at least $19R$ retained. From threshold $16R$ use coefficient four to attain $64R$ by $16R$. This proves the early passage, independently of the four remaining conditions in the table.
