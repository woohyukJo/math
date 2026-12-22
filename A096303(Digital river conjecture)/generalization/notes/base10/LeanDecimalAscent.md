# An aligned lower bound for decimal unit paths

The [interval theorem](LeanDecimalTerminal.md) works with a wider final window than the one used in [DecimalPassage](DecimalPassage.md). Write $P=10^h$ and $I=P-10000$. At clock $I$ it suffices to arrive between $I-325$ and $I+44$. The [formal reduction](../../classification/lean/Classification/Decimal/Approach.lean) now requires only an upper bound for nonnegative paths in the last block.

## Local progress

Write $s=s_{10}$. A path of coefficient $c$ satisfies
$$
 x_{i+1}+s(i)=x_i+s(x_i)+c,\qquad 3\nmid x_i-i+c-1 .
$$
For every $2\le c\le5$ and every positive multiple $E$ of 100 the [lower theorem](../../classification/lean/Classification/Decimal/Lower.lean) gives attainment of $E$ by clock $E$ from any allowed height at clocks zero and one. At clock two we require $c\ge3$ or an initial height at least ten.

At an aligned boundary $B$, write $K=s(B-1)+1-s(B)$ when $B>0$, and use $K=0$ at zero. A path reaching $B$ by its clock can advance to the next multiple of 100 or use a larger boundary if already ahead. A positive boundary of order two allows delay three, order three allows four, and order at least four allows eleven. Here the order is the number of trailing decimal zeros.

The [local certificate](../../classification/lean/Classification/Decimal/Trial.lean) uses thresholds 5 through clock 11 and 18 through clock 23. On a fixed residue modulo nine, $v+s(v)$ is nondecreasing for $v<100$. Hence above the threshold a test of the least admitted input in that residue suffices. There are 1152 eligible tests, including 60 dips. A dip to $B-1-r$ from local clock $t$ is followed by the excess
$$
 K+c-2-r-s(r)-s(t+1).
$$
The checks put this excess above the threshold at clock $t+2$. The [two-step lift](../../classification/lean/Classification/Decimal/Ascent.lean) proves this in the actual coordinates.

## Waiting before a carry

Use the [highest differing digit](../../classification/lean/Classification/Decimal/Highest.lean) to choose a boundary $B$ of order $m\ge2$ separating the clock and position. A fall below it uses the deficit $r=B-1-x$. Before the boundary the deficit rule has reverse coefficient $-c\le-2$. After the boundary the continuing deficit satisfies
$$
 r'\le r+s(r)-(9m+1)+s(t)
$$
at local clock $t$. The [short reverse words](../../classification/lean/Classification/Decimal/Fall.lean) give bounds 21 and 58 at orders two and three, sufficient for return within three and four steps respectively.

At larger orders choose $V,p$ with the reverse bound $V$ at floor $9m$, $V<2\cdot10^p$ and
$$
 9p+10\le9m,\qquad V+46<11(9m-9p).
$$
The constant 46 is exactly $\sum_{t=0}^{10}s(t)$. The digit sum below $2\cdot10^p$ is at most $9p+1$, so the deficit decreases while present and cannot persist for eleven steps.

| Orders | $V$ | $p$ |
|---|---:|---:|
| 4 through 11 | 148 | 2 |
| 12 through 22 | 324 | 3 |
| 23 through 111 | 1287 | 3 |

The [three reverse checks](../../classification/lean/Classification/Decimal/Reverse.lean) give 148, 224 and 1287. The middle range uses the pivot $100$ and adds 224. For $9m\ge1000$ the [power pivot](../../classification/lean/Classification/Decimal/Long.lean) uses the digit length of $9m$. The [independent arithmetic check](verify_decimal_ascent.py) reproduces the local cases and reverse words.

## The last 10000 clocks

Suppose every exact path from the chosen input stays below $P$ through $I$, and every such path present at $I$ has height at most $I+44$. The lower theorem gives a hit of $I$ by clock $I$. From that hit onwards, if the height is below $I$, write $r=I-1-x$. Complement both digits against $P-1$. Since $s(10000+r)\le1+s(r)$, the reverse coefficient for the deficit is at most $-1$. An input in $[I,P)$ has digit sum at least $9h-36$, so a fresh fall fits the floor 100. Thus the [retention theorem](../../classification/lean/Classification/Decimal/Retain.lean) gives $x_I\ge I-225$. This argument permits an arbitrarily early first hit.

The [entry lemma](../../classification/lean/Classification/Decimal/Entry.lean) supplies the initial clocks from the two required offset ranges. The remaining hypotheses of the integrated reduction concern entry after the preceding three blocks, the upper inequality just stated, and the separate class of shifted residues 3 and 6.
