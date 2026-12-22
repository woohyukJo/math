# Late repeats and the octal penultimate block

[LeanDelay](LeanDelay.md) proves the delay for the **last** block. Here $a=1$ or $2$, $P=8^h$, $H=7h$ and $Q=P/8$. Number the preceding blocks by $d=1,2,3$ as one goes backwards, so the coefficient is $a+d$. The earlier [clock convention](../all_bases/common/LeanClock.md) is used throughout. The following argument distinguishes unconditional repeat estimates from the remaining hypotheses in [EightGate](EightGate.md).

## 1. A repeat sufficiently far into a block

For $d=1,2,3$ put
$$
 L_d=(d\cdot8^7+1)8^{h-8}=dQ+8^{h-8}.
$$
The input offset is at most $P+H$ and its label is the one associated with $a$. In the following assertions $h$ is sufficiently large, uniformly in the input.

**Late repeat theorem.** A repeat at any input index $i\ge L_d$, $i<P$, forces the arrival offset $v$ in the next block to satisfy
$$
 8v\le9H\quad\text{or}\quad P\le v+8^{\lfloor h/2\rfloor}. \tag{1}
$$
From the reset there is a continuation through the last row without any further repeat.

To prove this, write $p=\lfloor(h-18)/2\rfloor$. Split the remaining clock at multiples of $8^{h-8}$. Every high clock prefix in use has sum at least $d+1$. Removing that prefix leaves coefficient at most $a-1$. The [floor induction](LeanUpper.md) applies since $2p+10\le h-8$ and $H+5\le8^p$. The first nonnegative comparison value after the reset is at most $H+5$. The same is true after any subsequent negative portion. On every such positive portion the upper bound is
$$
 2\cdot8^{p+4}\le 8^{\lfloor h/2\rfloor}-H-6 .
$$
The estimate starts at an arbitrary clock within the first piece. Each completed piece returns to the allowed floor. Thus no positive update reaches $P$, and a negative input cannot repeat. This is formalized in [OctalLate](../../classification/lean/Classification/OctalLate.lean) and [OctalFresh](../../classification/lean/Classification/OctalFresh.lean).

If the last assigned row has negative distance $w$, the sharp reverse estimate gives $8(-1-w)\le9H$ and $v=-1-w$. Otherwise use the exact output formula $v=P-1-w-s(w)-(a+d)+H$ and the preceding height bound. This gives (1). The [reset theorem](../../classification/lean/Classification/OctalReset.lean) uses uniqueness of first passage, so (1) holds for every witness of that passage.

## 2. The first repeat at coefficient a+1

Every admissible input in this block causes a repeat. The initial distance is $P-1-u$. If negative it has a nonnegative successor at clock 1 or 2. This input has size at most $H+5$. An initially nonnegative value is allowed at any height below $P$. The [aligned lower bound](LeanWait.md) for coefficient $a+1$ gives attainment of $P$ by clock $P$. Truncating at the first high output gives a genuine repeat. This conclusion requires no delay estimate. See [OctalFirstRepeat](../../classification/lean/Classification/OctalFirstRepeat.lean).

## 3. The remaining sufficient conditions

The [gate transfer](../../classification/lean/Classification/OctalGate.lean) and [classification reduction](../../classification/lean/Classification/OctalGateTasks.lean) use the following four hypotheses, for each placement at sufficiently large levels.

1. **FirstTwo.** The offset $u$ after the first two blocks satisfies $u\le Q+7H$ or $P\le u+8^{\lfloor h/2\rfloor}$.
2. **Burst.** In the positive comparison at coefficient $a+1$, a legal input at clock 0 with $7Q\le x+7H+1$ and $x<P$ attains $P$ by clock $P/64+1$ without an earlier negative output.
3. **Relaunch.** At any clock $i\le P/64$, a legal nonnegative height at most $H+5$ gives a high output by clock $P$ under the signed comparison continued until its first repeat.
4. **GateDelay.** At coefficient $a+1$, a legal nonnegative comparison with initial height at most $8^{\lfloor h/2\rfloor}$ cannot reach $P$ through clock $L_1$. This is a different statement from the proved delay at coefficient $a$.

In the right-hand range of FirstTwo the start of the nonnegative comparison in Section 2 already fits GateDelay. Hence the first repeat is late. In the left-hand range Burst gives a repeat on or before input $P/64$. Its reset qualifies for Relaunch. The last uninterrupted nonnegative portion ending at that next repeat starts small, so GateDelay makes this repeat late. In either case (1) puts the path in the two intervals treated by the final block because $\lfloor h/2\rfloor\le h-8$.

These implications are proved in Lean. [LeanSpeed](LeanSpeed.md) subsequently discharges Burst.
