# A finite-scale delay for decimal coefficient five

Let $P=10^h$, $Q=P/10$, $h\ge96$. Write $s$ for the decimal digit sum.
Use the clock of [DecimalMeeting](DecimalMeeting.md).
During a nonnegative portion at coefficient $c$, the comparison has
$$
 x_{i+1}+s(i)\le x_i+s(x_i)+c,\qquad
 q_i=i+1-x_i-c\bmod 9,\qquad q_{i+1}=2q_i\bmod9 .
$$
We require $3\nmid q_i$. The inequality permits upper comparisons after a shift
that costs a carry in the position.

**Delay theorem** ([smallFive](../../classification/lean/Classification/Decimal/Front/Dip.lean)).
At coefficient five, a nonnegative track starting at any clock with height
at most $61P/10000$ stays strictly below $9Q$ through clock $2Q+P/10^8$.

**Application** ([afterSmall](../../classification/lean/Classification/Decimal/Front/Five.lean)).
In the physical coefficient-five block, suppose some state on a row
$i\in[Q,3Q)$ has signed height at most $Q+61P/10000=1.061Q$.
Then there is no repeat on $[3Q,3Q+P/10^8)$.

Indeed, for a putative repeat, take the last uninterrupted portion at or above $Q$
since the specified state. Subtract $Q$ in both coordinates. The clock and position
each lose one unit of digit sum before the hit. An entry from below or a reset has
small excess, and a repeat requires translated height at least $9Q$.
The output clock is at most $2Q+P/10^8$ after translation, contradicting the theorem.

## Proof of the delay

Use the [mass step](LeanDecimalFour.md) with $h=8+k$, position unit $10^{k+4}$,
clock unit $10^{k+3}$ and allowance
$$
 E(k,c)=10^{k-(4c+1)} .
$$
At coefficient $c$ the factor multiplying $M(Y)-M(X)$ is
$2108\cdot998\,r^{c-5}/(10004 L^3)$, where $r=7/8$ and $L=\sum_{j=0}^9r^j$.
The clock digit conditions for $U>Z$ are
$s(Z)+2\ge s(Y)+c$ and $s(v)+1\ge s(Y)+c$ for $Z<v<U$.
At coefficient four the new allowance is smaller than the $10^{k-13}$
used in the earlier eleven-step proof. The same waiting estimate covers it.

For a second kind of step from $(X,T)$ to $(Y,U)$, put $V=\lfloor T/10\rfloor$.
Require $X<Y\le10000$ and
$$
 U=10(V+Y-X),\qquad s(V+j)=s(X+j)+1\quad (0\le j<Y-X).
$$
On the $j$-th word of length $10^{k+4}$, subtract the clock and position prefixes
$V+j$ and $X+j$ in units of that length. The effective coefficient becomes $c-1$.
The position digit sum is subadditive. A new crossing from below has excess bounded by
$9(k+9)+c\le E(k,c)$. The smaller scale has parameter $k-4$,
so its allowance $E(k-4,c-1)$ is exactly $E(k,c)$.
This identity lets us concatenate the words without accumulating errors.
The initial clock of the first translated word is no later than the old cutoff.
If the track has already begun there, cut at that clock. Otherwise apply the
same bound to its later entry. See [slideBlock](../../classification/lean/Classification/Decimal/Grid/Slide.lean)
and [slide](../../classification/lean/Classification/Decimal/Grid/Mixed.lean).

The following [three routes](../../classification/lean/Classification/Decimal/Grid/Words.lean)
use only these two steps. The last column counts the translated steps included in the total.

| Coefficient | Minimum $k$ | Start | End | Steps | Translated |
|---:|---:|---:|---:|---:|---:|
| 3 | 80 | $(0,0)$ | $(10000,100000)$ | 3 | 0 |
| 4 | 84 | $(0,0)$ | $(10000,100000)$ | 52 | 15 |
| 5 | 88 | $(61,0)$ | $(6404,20001)$ | 24 | 9 |

For three and four, the end pair bounds the height by $P+E(k,c)$ throughout the
word of length $P$ for any entry height at most $E(k,c)$. This is precisely the
input for the translated steps of the next route. For five, the last pair bounds
the height by $0.6404P+E(k,5)<0.9P$ through clock $0.20001P$.
This proves the claimed delay at finite scales. The kernel checks all three routes.
The [separate rational calculation](verify_decimal_words.py) uses direct sums
and inspects every digit in the ranges used by the tests.

## What remains

[Decimal.fromDip](../../classification/lean/Classification/Decimal/Front/Dip.lean)
reduces the unit part to proving the existence of the single low state above
for all admissible entries at sufficiently large scales.
A repeat anywhere in $[Q,3Q)$ already gives such a state by its reset.
The hand proof splits the height at $Q$ and uses [early passage](DecimalEarly.md)
in the high case. These two steps still require formalization.
The separate class of residues 3 and 6 is also a hypothesis of the global result.
