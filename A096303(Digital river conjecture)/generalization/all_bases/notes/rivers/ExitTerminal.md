# The final cell of the early comparison

This note records the Lean reduction of the final test in
[GeneratedCycles §3](GeneratedCycles.md). It applies to the signed
words in bases 11 through 127. The approach to the last cell, including
recovery after a high carry, is proved in [the signed comparison](../../lean/Classification/General/WordPrefix.lean).

## Why the target order disappears

Put $P=b^h$, $Q=b^3$, $D=b-1$, and $s=s_b$. Let $A=a+\eta$ be the
actual coefficient with $0\le\eta<b$. Write $w=P-1-x$ for the deficit
at clock $t=P-1-u$. While $0\le x<P$ the exact step becomes
$$
 w'=w+s(w)-a-\eta-s(u).
$$
This follows by complementing both $h$-digit fields. There are $Q$
inputs after the cut, independently of $h$.

At the cut $t_0=P-Q$ suppose the translated state is at least
$t_0+Z$, and the selected offset satisfies $Z+a-1\equiv d_k\bmod D$
for the actual phase $k$ at $t_0$. Set $v=Q-1-Z$. Then
$w\le v+\eta$ and $w-\eta\equiv v\bmod D$. The latter identity is
[derived from the entry phase](../../lean/Classification/General/ExitEntry.lean).
The phase used in the table is $(t_0+i)\bmod\ell$ if the normalized
index at clock zero is $i$. Its group after the last $Q$ clocks is the
original group since $G\mid b^h$ for $h\ge8$.

Let $F^+(v)$ be the maximum of $z+s(z)$ over $0\le z\le v$,
$z\equiv v\bmod D$. For $v<b^5$ the existing
[progression bound](../../lean/Classification/General/ProgressionMax.lean)
computes this maximum exactly. The comparison updates to
$v'=F^+(v)-a-s(u)$. If $w\ge\eta$, apply the maximum to $w-\eta$,
using $s(w)\le s(w-\eta)+\eta$. If $w<\eta$, then $s(w)=w$.
In either case $w'\le v'+\eta$. The congruence propagates because
the digit sum equals its input modulo $D$. As long as the shadow
deficit is nonnegative and below $b^5$, $w<b^5+b<P$. Thus the actual
input is nonnegative and the exact update is applicable.

If $v'<0$, the first hit follows at once when $v'+\eta<0$. Otherwise
a surviving deficit is below $b$ and one remaining step suffices when
$$
 u\ge1,\qquad 2v'+\eta-a-s(u-1)<0.
$$
[The terminal theorem](../../lean/Classification/General/ExitTerminal.lean)
uses exactly these alternatives. Both are monotone in the lift. Testing
the largest lift certified for a word suffices for all smaller ones.

## Coverage and remaining input

[The generator](emit_exit.py) exports 1,277 signed words with 5,185
terminal phases, using [the original search](exit_words.c).
The cut values are proposals. The Lean checks verify the phase
congruences, the deficit recurrence and the strict hit tests. They do
not certify the earlier cells of the proposed words.

[The offset audit](../../lean/Classification/General/ExitLayout.lean) verifies the
two list lengths, their index ranges, the offset bounds and all the
congruences in equation (2) of GeneratedCycles by kernel reduction.
In 32 words the spacings $G$ and $\gcd(\ell,Q)$ differ. The 5,185
initial offsets correspond to 5,281 interior offsets. Advancing the
phase by $Q$ preserves the interior class modulo its own spacing,
and every terminal phase selects a valid interior entry.

| Request | Total | Signed terminal check | Centered comparison |
|---|---:|---:|---:|
| Common coefficient | 1,278 | 1,263 | 15 |
| Lower coefficient | 405 | 400 | 5 |
| Total | 1,683 | 1,663 | 20 |

A signed request now ends at the cut. [Prefix](../../lean/Classification/General/ExitApply.lean)
requires an allowed early negative output or a nonnegative path
reaching the translated lower height. The 20 explicitly listed
[centered keys](../../lean/Classification/General/ExitRequests.lean)
are handled by [the inverse comparison](../../lean/Classification/Native/CenterData.lean). The phase groups at the
common coefficient share an initial clock bound. Their starting-height
bounds and order thresholds can be combined by taking finite maxima.

The resulting [conditional classification](../../lean/Classification/Native/ExitData.lean)
uses `native_decide` for the eight terminal batches. The [request audit](../../lean/Classification/General/ExitPartition.lean)
uses kernel reduction after splitting both lists by base. This checks the correspondence
with the request list. The implication from these tests is checked in
[the general modules](../../lean/Classification/General/ExitCriterion.lean).
[The assembly through base 127](../../lean/Classification/Native/Through127.lean)
supplies all these inputs.
