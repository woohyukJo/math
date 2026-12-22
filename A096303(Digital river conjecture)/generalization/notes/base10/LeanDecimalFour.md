# Three decimal transfers and an eleven-step comparison

Write $s=s_{10}$, $T_e(x)=x+s(x)+e$ and $\ell(x)$ for the number of decimal digits of $x>0$.

**Interval theorem** ([tripleIntervals](../../classification/lean/Classification/Decimal/Front/Wide.lean)).
For any integers $e,n\ge0$ there exist $a>n$, $w\ge n$ and $z$ such that
$$
 9\mid a+e,\qquad 5w\ge18\ell(a+w),\qquad
 \forall t\in[0,w]\cap\mathbb Z,\quad
 3\nmid t\ \Longrightarrow\ \exists j\ge0,\ T_e^j(a+t)=z .
$$
Thus the selected intervals have width at least 3.6 times the digit length of their right endpoints.
This improves the [two-block bound](LeanDecimalGate.md) by a factor of four.
It does not place the interval at a prescribed location.

## From coefficient four to coefficient three

Use $P=10^h$, $H=9h$, $Q=P/10$, $R=P/100$, $B=P^2$,
$A=10^{\lfloor h/2\rfloor}$, and the placement $M$ of [LeanDecimalGate](LeanDecimalGate.md).
At prefix $M-2$ the local drift is $P-H-4$.
We prove that for all sufficiently large $h$, any unit entry with offset $u\le P+H$ satisfying
$$
 u\le4Q+81h\quad\text{or}\quad P\le u+A
$$
has next offset $v\le Q+81h$ or $P\le v+A$.
This is the input required for the two remaining blocks.

Recall the [clock convention](DecimalMeeting.md). A repeat means a tentative height
at least $P$, followed by subtraction of $P$ at the same clock.
For the left range, the initial height $P-1-u$ is at least $6Q-81h-1$.
If it is below $6Q$, put $r=6Q-1-x$. Then $s(x)+s(r)=9(h-1)+5$ and $s(r)\le h$.
During the first eleven steps each gain before recovery is at least $8h-13$.
This suffices to recover $6Q$. Above $6Q$ the excess has coefficient ten,
since $s(6Q+x)=6+s(x)$ for $0\le x<4Q$.
Speed ten with target clock $4R$ forces a repeat before $Q$.
The [proof](../../classification/lean/Classification/Decimal/Front/Four.lean)
also tracks repeat counts to handle several physical steps on one row.

In the right range each nonnegative portion begins at height at most $A$.
The same holds after the first repeat in the left range.
The comparison below excludes a repeat on
$$
 [Q,2Q+P/10^8).
$$
Any repeat at or beyond the upper endpoint gives the late bound of the previous note.
Otherwise there are no repeats from $Q$ onwards. Subtracting $Q$ from the clock gives
coefficient three until the end. A negative input at $Q$ recovers within two steps.
The aligned lower bound reaches $9Q$ by $P$. The
[retention estimate](../../classification/lean/Classification/Decimal/Front/Retain.lean)
keeps the height at least $9Q-81h$ thereafter, so $v\le Q+81h$.

For the interval choose $a=(M-2)B+3$ and $w=4Q+81h-3$.
The same placement gives $a+w<10^k$ and $9k\le P+25h$.
Thus $18k\le5w$. The local drift gives $9\mid a+e$.
All eligible offsets $3+t$ lie in the left range, so
[lastThree](../../classification/lean/Classification/Decimal/Front/Result.lean)
gives the common visit.

## The eleven steps

Let $h=8+k$, $k\ge80$. Consider a nonnegative track with unit phase at coefficient four,
starting at any clock with height at most $A$. Its update satisfies
$y+s(i)\le x+s(x)+4$ and its phase doubles at each step.
Use a position unit $P/10^4$, a time unit $P/10^5$ and an allowance $10^{k-13}$.
A pair $(X,T)$ bounds the initial height and all heights through time $T$
by position $X$ plus this allowance, in the indicated units.
The initial pair is $(0,0)$.

Take $r=7/8$, $L=\sum_{d=0}^9 r^d$ and $M(q)=\sum_{0\le j<q}r^{s(j)}$
for this calculation only. An advance from $(X,T)$ to $(Y,U)$ uses an intermediate clock $Z$.
The required strict inequality is
$$
 M(Z)-M(T)+L^{-12}
 <\frac{2108\cdot998}{10004\,rL^3}\big(M(Y)-M(X)\big).
$$
The [cell comparison](../../classification/lean/Classification/Decimal/Grid/Clock.lean)
then excludes position $Y$ through clock $Z$ plus $10^{k-9}$ actual rows.
Here the term $L^{-12}$ pays for the extra clock rows, and the factor $998/1000$
accounts for the cells retained after trimming the position interval.
If $U>Z$, require $s(Z)\ge s(Y)+2$ and $s(q)\ge s(Y)+3$ for $Z<q<U$.
Beyond the extra rows every remaining prefix of length corresponding to words of
$10^{k-9}$ rows has digit sum at least $s(Y)+3$.
The [bound above position Y](../../classification/lean/Classification/Decimal/Grid/Wait.lean)
therefore uses effective coefficient at most one and gives the stated allowance.
A cut at either clock is needed only when it lies on the track.

| $Y$ | $U$ | $Z$ |
|---:|---:|---:|
| 200 | 300 | 226 |
| 500 | 1000 | 724 |
| 1000 | 2000 | 1302 |
| 1100 | 2200 | 2123 |
| 1200 | 3000 | 2343 |
| 2000 | 10000 | 4017 |
| 4100 | 12200 | 12130 |
| 6400 | 15000 | 14702 |
| 7000 | 16000 | 15341 |
| 9000 | 19000 | 18267 |
| 9606 | 20001 | 20001 |

The last pair bounds the height by $0.9606P+10^{k-13}<P$ through clock $0.20001P$.
The [Lean calculation](../../classification/lean/Classification/Decimal/Grid/Route.lean)
uses integer prefix sums and digit tests. The [independent calculation](verify_decimal_four.py)
sums exact fractions and checks every intervening clock prefix.
This proof needs no translated speed estimate at coefficient three.

## Global reduction

[Decimal.fromFifth](../../classification/lean/Classification/Decimal/Front/Result.lean)
has two remaining hypotheses. The first, `FifthWindow`, excludes repeats in
$[3Q,3Q+P/10^8)$ in coefficient five for every admissible unit entry at all sufficiently
large scales with the signed bound. A later repeat gives the late estimate.
In the absence of repeats from $3Q$, the translated coefficient is two.
The same lower and retention arguments give height at least $7Q-81h$ at the end,
which suffices for the new left range. The second hypothesis is the separate
meeting theorem for residues 3 and 6. Neither is used for the interval theorem.
