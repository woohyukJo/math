# A forbidden interval in the first decimal sorting block

Write $s=s_{10}$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$.
For $h=n+1$ put $A=10^h$, $Q=10^n$, $K=9h$.

**Theorem** ([Front.separation](../../classification/lean/Classification/Decimal/PairCycle/Front.lean)).
For all sufficiently large $n$ put $d=A-K+7$.
If $0\le u\le A+K+7$ and the orbit of $u$ under $T_d$ visits $A^2+v$
with $v\equiv3\bmod9$, then
$$
 v\le11h\qquad\text{or}\qquad v\ge Q .
$$
This applies to any visit. Its intended use is the first crossing in
[DecimalReduction, Section 3](DecimalReduction.md), after removing a fixed prefix.
The local drift changes to $A-K-1$ in the next block, so its shifted residue is then $v\bmod9$.

## Following small remainders

Write a visited position as $iA+r$, $0\le r<A$. For $i\le A$ and $r<3Q$
keep the following alternatives.

1. The remainder is at most $f(A-i)$, where $K+7\le f\le11h$.
2. The distance $x=3Q-1-r$ is the endpoint of an uninterrupted comparison
   $x_{t+1}=F(x_t)-s(t)$ below $3Q$. It started either at clock zero or at a value at most $9n+40$.

The [reverse estimate](../../classification/lean/Classification/Sharp.lean) at coefficient
seven and floor $K+7$ gives $f$, with
$F(v)+7\le f(j)+s(j)$ whenever $v\le f(j+1)$.
The alternatives hold at entry, since a start beyond the first row has remainder at most $K+7$.

To reach a remainder $r'<3Q$ in one step, the row must increase.
An increase of at least two leaves $r'\le K+7$, by bounding both digit sums by $K$.
For an increase of one,
$$
 r'+K=F(r)+7+s(i).
$$
This preserves the first alternative by $s(A-1-i)+s(i)=K$.
When $r<3Q$, the identity $s(3Q-1-r)+s(r)+7=K$ gives the exact comparison
in the second alternative. When $r\ge3Q$, a new portion starts with
$3Q-1-r'\le K$. This proves the invariant entirely in ordinary row coordinates.

At $i=A$ the second alternative has terminal phase $x-A-1\equiv6\bmod9$
since $v\equiv3\bmod9$. The rule doubles the unnormalized phase, so the
whole portion has $x_i-i-1\equiv6(-1)^i$. We show below that its end is
at most $Q+Q/10$. In particular it cannot give $v<Q$.

## Upper comparisons

Consider nonnegative portions with
$$
 z_{i+1}+s(i)+d\le F(z_i)+c,\qquad
 z_i+c-i-1-d\equiv p(-1)^i\pmod9 .
$$
An entry bound applies at any starting clock. Three initial estimates
use the [kernel comparison](../../classification/lean/Classification/Decimal/PairCycle/Scan.lean)
and a [separate direct calculation](verify_decimal_pair_upper.py).
The floor is 240. The last column bounds the result of an actual step into clock 10000,
before allowing a fresh start there.

| $p$ | $c$ | $d$ | Input restriction | Direct peak | Raw end |
|---:|---:|---:|---|---:|---:|
| 3 | 0 | 0 | None | 1122 | 203 |
| 6 | 0 | 1 | None | 1023 | 216 |
| 3 | 1 | 0 | $z_i<i$ when $i\equiv2\bmod10$ | 1122 | 211 |

The kernel uses the common ceilings 1322 and 232. For $c=0$, subtracting
the residue modulo nine of an extra cost gives a translation of at most eight,
hence peak 1330 and return to 240. Subadditivity proves the translated inequality.

For $c=0$ with $p=3,d\ge0$ or $p=6,d\ge1$, take $b\ge3$ and $N\ge2b+10$.
From floor $10^b$ the peak through $10^N$ is at most $2\cdot10^{b+4}$,
with return to the floor at $10^N$.
The [induction](../../classification/lean/Classification/Decimal/PairCycle/Floors.lean)
uses the pivot $10^{b+4}$. An initial word of length $10^4$ for $b\le15$,
or $10^{2t+10}$ with $t=\lfloor(b-7)/3\rfloor$ otherwise, is too short to reach it.
Every later word has a nonzero clock prefix paying for the pivot digit,
so the smaller estimate applies to its excess. In the last $2\cdot10^{b+4}$
steps the digit cost forces a decrease above the floor.
Starting only at clocks at least $10^{2b+10}$ also permits coefficient one in
phase 3 or coefficient zero in phase 6, since a nonzero prefix is already present.

## Lag and the last uninterrupted portion

In the third comparison the [lag bound](../../classification/lean/Classification/Decimal/PairCycle/LagBound.lean)
gives $z_{10^a}\le10^a/4$ from floor $9a+40$, for $a\ge4$.
For $a\le22$ the initial comparison through 10000 and subsequent words
with a nonzero prefix suffice.
For $a\ge23$ put $M=10^{a-2}$. Before clock $10M$, subtract $9M$ in both coordinates.
At local clock two an excess would have to be below two and congruent to five.
Consequently all later excess portions start small. Induction at depth $a-2$
gives $z_{10M}\le9M+M/4$ for a portion present there.

The [gap estimate](../../classification/lean/Classification/Decimal/PairCycle/Late.lean)
applies from any clock at least $B=10^l$, $l\ge22$, with height at most $37B/40$.
For $(p,c,d)=(3,1,0)$ or $(6,0,0)$ it gives height at most $B+B/10$ through $10B$.
Indeed with $b=\lfloor(l-12)/3\rfloor$ the first $10^{2b+10}$ clocks after $B$
allow total gain at most $B/100$ below the pivot. Every remaining word has
prefix digit sum at least two, which covers both the pivot and the required extra cost.
The upper bound above now applies. With $B=10M$ this completes the lag induction.

Finally, consider the [uninterrupted distance comparison](../../classification/lean/Classification/Decimal/PairCycle/Strip.lean)
in the second alternative. A clock-zero start would exit by the
[aligned exit theorem](LeanDecimalPairExit.md). At a clock $i<Q$ with $i\equiv1\bmod10$,
height $x_i\ge i+1$ would likewise force an exit through $3Q$ by clock $3Q$.
On shifting the clock to $j=i+1$, the inequality $s(i+1)\le s(i)+1$ gives
the third comparison, including its lag restriction. If present, $x_{Q-1}\le Q/4$.
One further step has gain at most $9n$ at this height.
The gap estimate with $B=Q$ therefore applies to the unshifted phase-six comparison.
A portion starting at or after $Q$ has the same bound by its small entry.
This proves the asserted endpoint estimate and the theorem.

The separation theorem addresses only the first sorting block.
The [remaining sorting blocks](LeanDecimalPairSort.md) align both phases before the [common visit](LeanDecimalComplete.md).
