# Aligning the decimal residues 3 and 6 in physical coordinates

Let $s=s_{10}$, $T_d(x)=x+s(x)+d$, and put
$$
 A=10^h,\quad H=9h,\quad d=A-H-2,\quad
 U(K)=10^{\lfloor K/18\rfloor},\qquad W(K)=10^{\lfloor K/45\rfloor}.
$$

**Alignment theorem.** For every sufficiently large $h$, every $x\le9A^2$
with $x+d\equiv3$ or $6\bmod9$ visits a position
$$
 13A^2-U(H)A+y,\qquad |y|\le W(H),\qquad
 (-1)^{U(H)}(y-U(H)+3)\equiv3\bmod9 .
$$
Different starts may give different $y$. The clock and phase are common.
The [Lean theorem](../../classification/lean/Classification/Decimal/PairCycle/Sort/Result.lean)
is called `Sort.commonClock`. It also retains the estimates needed to continue the physical orbit.

For $t>0$ and $\epsilon\in\{0,1\}$ write
$$
 L_{K,\epsilon,t}(y)=
 \begin{cases}
 y+s(y)+1-s(t-1), &y\ge0,\\
 y+K+1-s(-1-y)-s(t-1+\epsilon), &y<0 .
 \end{cases}
$$
Let $D_\epsilon(K)$ mean that iterating this rule for
$t=U(K),\ldots,1$ has a single final value over the indicated interval
and phase at $U(K)$.

**Conditional consequence.** If $D_1(9h)$ holds for arbitrarily large $h$,
then for all $e,x,y\ge0$ with $x+e,y+e>0$,
$$
 x\sim_e y\quad\Longleftrightarrow\quad
 \gcd(x+e,9)=\gcd(y+e,9).
$$
This is `Sort.criterion`. The [signed induction](LeanDecimalComplete.md) proves the synchronization hypothesis. The [hand proof](DecimalThree.md)
uses [two starting scales](DecimalSeed.md).

## Exact transitions between the blocks

The [first block](LeanDecimalPairUpper.md) and the
[entry construction](../../classification/lean/Classification/Decimal/PairCycle/Sort/First.lean)
give a visit to $10A^2+v$, where $v\le A+H+7$, $v\bmod9\in\{3,6\}$,
and $v\bmod9=3$ implies $v\le11h$ or $v\ge A/10$.

Use the following position at coefficient $c=1$ and then $c=0$:
$$
 X_c(i,w)=(11-c)A^2+(i+1)A-1-w .
$$
At $i=0$ in the first block put $w=A-1-v$. For $i<A$ the tentative height is
$$
 b=\begin{cases}
 w+s(w)+c-s(i), & w\ge0,\\
 w+H+c-s(-1-w)-s(i+1), &w<0.
 \end{cases}
$$
If $b<A$ advance to $(i+1,b)$. Otherwise repeat the row at $(i,b-A)$.
Both transitions are one actual step under $T_d$.
At $i=A-1$ a negative height already places the point in the next prefix.
The digit sum of that prefix has increased by one, exactly the term $s(A)=1$.
Thus the [position identity](../../classification/lean/Classification/Decimal/PairCycle/Sort/Move.lean)
holds without a separate final-row convention.
Moreover $X_1(A,w)=X_0(0,w)$.

The phase is $p=(-1)^i(w-i+c-1)\bmod9$.
An advance preserves $p$, a repeat exchanges 3 and 6, and crossing from
$X_1(A,w)$ to $X_0(0,w)$ preserves $p$. The negative distance $-1-w$
is bounded by the reverse ceiling from the first block at index $A-1-i$.
At the last step it is at most $H+7$. These
[sign and phase bounds](../../classification/lean/Classification/Decimal/PairCycle/Sort/Step.lean)
also guarantee that the signed coordinates continue to represent actual positions.

## Sorting the two phases

Set $b_0=\lfloor h/10\rfloor$, $F=10^{b_0}$ and $J=10^{2b_0+10}$.
Each reset has height at most $H+1$ and the nonnegative part of the height
increases by at most $H+1$ per step. We use
$2F+(H+1)J<A/10$.
The [upper comparisons](LeanDecimalPairUpper.md) ensure that a phase-3 state
starting with nonnegative part at most $F$ stays below $A$ and ends with
nonnegative part at most $F$ provided $c=0$ or the start clock is at least $J$.
Every return from a negative height starts another small portion.

At coefficient one either initial phase forces a repeat by the
[aligned exit theorem](LeanDecimalPairExit.md). A negative initial height first
recovers within two rows. Whenever a repeat enters phase 6, the path can
finish in phase 6 or repeat again. That next repeat must be late, by the
increment bound, and then phase 3 remains small.

If the first repeat enters phase 3, then the original phase was 6 and
$v\equiv3\bmod9$. For $v\ge A/10$ this repeat is late. For $v\le11h$,
complementation forces a repeat on row zero or one. This gives an early
phase-3 checkpoint and hence a repeat into phase 6.
Consequently [coefficient one](../../classification/lean/Classification/Decimal/PairCycle/Sort/One.lean)
ends in phase 6 or in phase 3 with nonnegative part at most $F$.

At [coefficient zero](../../classification/lean/Classification/Decimal/PairCycle/Sort/Calm.lean)
the latter case remains small. An arbitrary phase-6 state forces a repeat
into phase 3. If an initial negative height becomes nonnegative only on row two,
the two-step recovery gives enough height for the checkpoint there.
Both cases now end in phase 3 with nonnegative part at most $F$.

## A single signed clock

At the boundary write $t=A-1$ and $y=-1-w$. The position is
$13A^2-tA+y$, and $(-1)^t(y-t+3)\equiv3\bmod9$.
For $t>0$ a step to $t-1$ updates $y$ by $L_{H,1,t}$.
The [physical identity](../../classification/lean/Classification/Decimal/PairCycle/Sort/FinalStep.lean)
accounts for borrowing from the previous row when $y<0$.

The [invariant](../../classification/lean/Classification/Decimal/PairCycle/Sort/Stable.lean)
keeps $y\le11h$ by the reverse estimate. The negative distance $-1-y$
on each uninterrupted negative portion is a forward comparison at clock $A-1-t$
in phase 3 with coefficient $-1$. It starts below or at $F$ and has peak
at most $2\cdot10^{b_0+4}<W(H)$. Thus the coordinate identity applies
all the way down to zero, and at $U(H)$ we obtain the alignment theorem.

Assuming $D_1(H)$, all these visits lead to the same point at $t=0$.
The [outer prefix argument](../../classification/lean/Classification/Decimal/PairCycle/Sort/Outer.lean)
uses a prefix of $d-e$ ones at suffix length $2h+2$.
It embeds the common visit in the orbit with any fixed drift $e$.
The cutoff for initial positions tends to infinity along any unbounded
sequence of working $h$. This proves the conditional consequence together
with the zero class, the [unit theorem](LeanDecimalUnits.md), and the
modular obstruction.

No new numerical table is needed for the alignment. In particular the
conditional theorem does not rely on evaluating the signed recurrence
at a finite list of large parameters.
