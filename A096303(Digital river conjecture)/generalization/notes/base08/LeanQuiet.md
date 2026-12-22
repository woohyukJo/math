# A common interval of forbidden repeats in the second octal block

The [Lean reduction](../../classification/lean/Classification/OctalNoMiddle.lean) below works for both physical labels. It connects the first block directly to the last two blocks verified in [LeanGate](LeanGate.md) and [LeanCell](LeanCell.md). The exclusion itself remains to be proved.

Write $P=8^h$, $H=7h$, $Q=8^{h-1}$. Use $a=1$ for the physical label $(3,6,5)$ and $a=2$ for $(1,2,4)$. The four blocks have coefficients $a+3,a+2,a+1,a$, in that order.

**Sufficient condition.** At all sufficiently large levels of the appropriate placement, consider every eligible input in $[0,P+H]$ of the first block. From its first passage take the resulting offset as input to the second block. It is enough to exclude repeats at the following assigned input indices in this second block.
$$
 Q+2\le i<2Q+8^{h-8}.
$$
In particular the condition allows a repeat at $Q$ or $Q+1$. A repeat is a tentative output at least $P$ at the current row, as in [LeanClock](../all_bases/common/LeanClock.md). The Lean predicate uses the whole signed history up to each tested input.

**Proof.** A repeat at or above $2Q+8^{h-8}$, before the end of the assigned clock, gives the desired input for the next block by the late repeat theorem. Assume there is none.

At clock $Q$ a negative distance gives a nonnegative input at $Q+1$ or $Q+2$, by two-step recovery. If a repeat occurs at $Q+1$, start instead at its reset. If there is none at $Q+1$ take a nonnegative input at one of the three clocks, using the reset if necessary. A second consecutive repeat is impossible. In each case the chosen state has a nonnegative distance, no repeat on its own next step, and no repeat at any higher assigned index before $P$. See [the selection and output lemmas](../../classification/lean/Classification/OctalQuiet.lean).

Removing $Q$ from the clock gives coefficient $a+1$ on local clocks strictly below $7Q$. The phase is preserved because the clock loses a digit of weight one. The [aligned lower bound](LeanSpeed.md) at this coefficient permits clock 0, 1 or 2 with arbitrary nonnegative height and the specified phase. It yields an attainment of $7Q$ by absolute clock $P$.

Apply the [retention argument](../../classification/lean/Classification/OctalRestartHold.lean) at position $7Q$ and clock $P$. For sufficiently large $h$ the [sharp reverse bound](../all_bases/common/LeanClock.md) gives a ceiling $V\le14(h-1)$ at floor $7(h-1)$. Thus the ordinary comparison extends to clock $P$ with value $y$ satisfying $y+1+V\ge7Q$. On its entire course this comparison agrees with the actual path, since a tentative output at least $P$ would be a repeat. The last nonnegative row therefore gives output $v=P-1-y$, so $v\le Q+14(h-1)\le Q+7H$. This is in the required left interval for the penultimate block.

The [transfer theorem](../../classification/lean/Classification/OctalQuietTransfer.lean) handles either case. Composing for each of the two placements yields the conditional theorem `Octal.GateBound.fromQuiet` for all external drifts. The hand arguments for the outstanding exclusions use [EightCycle](EightCycle.md) for the first label and [EightFourth](EightFourth.md) together with [EightMeeting](EightMeeting.md) for the second.
