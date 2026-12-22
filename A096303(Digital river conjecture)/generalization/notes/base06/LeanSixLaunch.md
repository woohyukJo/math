# The first base-six crossing and the launch of two trajectories

Let $s=s_6$, $F(x)=x+s(x)$ and consider a nonnegative portion of
$$
 x_{i+1}=F(x_i)+c-s(i),\qquad x_i-i+c-1\equiv2^i p\bmod5 .
$$
The phase sets are $A=\{1,4\}$ and $B=\{2,3\}$.

**Unconditional speed bound.** For $4\le c\le7$ and $p\ne0$, any nonnegative
entry at clock 0, 1 or 2 reaches $6T$ by clock $T+2$ without a negative state,
for every positive multiple $T$ of 36. This is [Fast.six](../../classification/lean/Classification/Six/Fast/Speed.lean).

**First passage.** The [cell argument](LeanSixCells.md) proves
[Fast.delay](../../classification/lean/Classification/Six/Fast/Word.lean).
For every $r\ge19$, a coefficient-four upper comparison in $B$ starting at any
nonnegative clock with height at most $5r+13$ stays below $6^{r+1}$ through
clock $19\cdot6^{r-2}$. An upper comparison permits an inequality in the update,
with exact phase doubling.

Take $h\ge22$, $P=6^h$, $Q=P/6$, $c=4$, $p\in B$, initial clock at most two
and initial height at most $5h+3$. Then the
[first passage theorem](../../classification/lean/Classification/Six/Fast/Exact.lean) gives

| $p$ | First output clock at or above $P$ | Output |
|---:|---:|---:|
| 2 | $Q-13$ | $P$ |
| 3 | $Q-5$ | $P+6$ |

Both rows are proved in Lean. Its phase variable is the negative of the
unnormalized residue used here.

## Speed six

An aligned target is a height $6C$ with $36\mid C$. From a height at least $6C$
at clock $C+i$, $0\le i\le2$, the [local estimate](../../classification/lean/Classification/Six/Fast/Local.lean)
reaches $6C+216$ by $C+38$. Subtract $C$ on the clock and $6C$ on the position.
Until the hit, the height prefix separates, and subadditivity bounds the clock
cost even on the last two steps. In the 48 combinations of coefficient,
starting clock and nonzero phase, the latest local hits at coefficients
4, 5, 6 and 7 are respectively 38, 33, 28 and 25.

If a target has already been attained before its clock, apply the highest
differing digit argument to the clock and the integer part of the height
divided by six. It selects a new aligned clock $D$ of order $m\ge2$,
with $6D$ already attained. Before $D$, a drop below $6D$ injects a deficit
$6D-1-x$ at most $5m-6$. Its continuing rule is bounded by
$F(v)-9-s(D-1-i)$. The [reverse estimate](../../classification/lean/Classification/Six/Fast/Control.lean)
supplies a ceiling $V<6^{m+1}$ and a digit bound $S$ through $V$,
with $V+2S<10m+15$. These are sufficient for
[return within two further steps](../../classification/lean/Classification/Six/Fast/Recover.lean).

| Order | $V$ | $S$ |
|---|---:|---:|
| 2–5 | 20 | 7 |
| 6–12 | 54 | 10 |
| 13–25 | 120 | 12 |
| 26–50 | 244 | 15 |
| 51–99 | 489 | 16 |

For larger orders round $5m$ up to a pivot of digit sum at most four
and size at most $15m/2$. The [earlier reverse bounds](LeanSixExit.md)
apply to the excess. Every move advances the clock, and a newly chosen
boundary cannot exceed the final target before the hit. This proves the speed bound.

## Approaching the last 432 clocks

For $L=6^r$ the cost bound excludes height $6L$ through $19L/36$.
After that clock every two-digit prefix has sum at least four.
The excess over $6L$ has effective coefficient at most one in $B$.
The [floor and return estimates](LeanSixReduction.md) apply on each remaining
word of length $L/36$. Near the terminal clock, complementation of the clock
digits ensures a strict decrease above the fresh-entry allowance.
The peak is strictly below $7L$ and the end is at most $6L+5r+8$.

At each scale $r=h-2,\ldots,19$ use five consecutive length-$L$ blocks
from $Q-6L$ to $Q-L$. When the origin is $C$, subtract $6C$ from the height.
Complementing $C$ below $Q$ bounds the cost of a fresh crossing by $5r+13$.
The [descending argument](../../classification/lean/Classification/Six/Fast/Upper.lean)
propagates the endpoint while keeping earlier inputs below $P$.

Now put $I=Q-432$. From $Q-6^{19}$ to $I$ use words of length 216.
The fresh-entry bound 110 suffices, and the [finite comparison](../../classification/lean/Classification/Six/Fast/Short.lean)
has peak at most 1346 and endpoint at most 1325.
The speed theorem gives a hit of $6I$ by $I+2$.
The upper estimate prevents it before $I-216$ and bounds height at $I$
by $6I+29$ if present. A fall below $6I$ in this last part creates
deficit at most nine, which the reverse rule preserves. The
[recovery at I](../../classification/lean/Classification/Six/Fast/Hold.lean)
and the [upper bound](../../classification/lean/Classification/Six/Fast/Approach.lean)
put the height at $I+2$ in $[6I,6I+60]$.

Both prefixes cancel for the last 432 clocks before the hit.
In local coordinates the eligible heights at clock two are
$2,7,\ldots,57$ for $p=2$ and $1,6,\ldots,56$ for $p=3$.
The [exact calculation](../../classification/lean/Classification/Six/Fast/Last.lean)
checks nonnegativity and every preterminal input for these 24 paths.
The first group reaches 2592 at local clock 419. The second reaches 2598 at 427.
This proves the two first-passage statements.

## From the comparison to physical orbits

For $h=6^l+11$, $l\ge3$, set $d=P-5h-4$ and
$X(i,w)=(i+1)P-1-w$. In the [previous reduction](LeanSixReduction.md)
the inner parameter is now $h$. Every relevant offset $u\le6(h+1)$
satisfies $u+d\bmod5\in A$.

The [initial step](../../classification/lean/Classification/Six/Fast/Initial.lean)
produces a comparison input at clock zero or one with height at most $5h+3$.
The initial shifted residue 1 leads to phase 3
and the residue 4 to phase 2. At each crossing remove $P$ from the height
and keep the input clock. The [post-crossing calculation](../../classification/lean/Classification/Six/Fast/Landing.lean)
uses $5h=5\cdot6^l+55$ to obtain the physical points
$X(Q,9)$ and $X(Q,7)$ respectively.

From 7 the displacement relative to the line $6t$, starting at $i=Q+t$,
has period twelve with values
$$
 7,6,4,5,7,6,-1,5,7,6,4,5.
$$
The [periodic identity](../../classification/lean/Classification/Six/Fast/Periodic.lean)
groups three periods so that higher clock and height digits cancel.
The next hit at $2Q$ has height $P+7$. After resetting and advancing
two steps, the path is at $X(2Q+1,11)$.

The [integrated reduction](../../classification/lean/Classification/Six/Fast/Launch.lean)
has one remaining hypothesis. `Fast.Join` requires that $X(Q,9)$ and $X(2Q+1,11)$ meet under $T_d$
before leaving the suffix for arbitrarily large $l$. They may use different times.
The [later reduction](LeanSixRows.md) derives this meeting from a signed recurrence in phase 1.
Under the meeting hypothesis the only distinction between the two meeting classes
is divisibility of the shifted start by five.

The [independent checks](verify_six_fast.py) recompute the finite reverse,
local and terminal comparisons and test the physical transitions at two sample scales.
The sample scales are supplementary. The Lean transition identities hold for every
parameter satisfying their hypotheses.
