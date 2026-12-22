# The first signed decimal seed and two reverse estimates

Use the signed rule, phase and intervals of
[the alignment theorem](LeanDecimalPairSort.md). Write $s=s_{10}$ and $F(x)=x+s(x)$.

**Seed theorem.** $D_0(9998)$ holds. Every permitted input at $10^{555}$
has reached the signed state $9993$ by clock $6849$.
The [Lean proof](../../classification/lean/Classification/Decimal/PairCycle/Sync/Seed.lean)
uses the common intermediate value to prove equality at zero.
This replaces the first small-scale descent of [DecimalSeed](DecimalSeed.md)
with a finite calculation after a reverse bound.

## Initial contraction

For $K\ge9998$ set $U=10^{\lfloor K/18\rfloor}$, $W=10^{\lfloor K/45\rfloor}$,
$S=10^{\lfloor K/36\rfloor}$. During the first $S$ steps the positive branch pays
at least $9(\lfloor K/18\rfloor-\lfloor K/36\rfloor)$ by digit complementation.
Both clock costs are at most $9\lfloor K/18\rfloor$.
For $|y|\le W$, the digit sum of the corresponding nonnegative argument
is at most $9\lfloor K/45\rfloor$. After $i$ steps the
[contraction invariant](../../classification/lean/Classification/Decimal/PairCycle/Sync/Bulk.lean) is
$$
 (2y\ge-K\ \text{or}\ y\ge i-W)
 \quad\text{and}\quad
 (y\le K+1\ \text{or}\ y\le W-i).
$$
Since $S>W$, the state then lies in $[-K/2,K+1]$.
The lower bound persists, and a new nonnegative portion starts at most at $K+1$.

A reverse ceiling of coefficient $c$, floor $B$ and cap $V$ is a function $f$
with $B\le f(j)\le V$ and
$$
 0\le x\le f(j+1)\ \Longrightarrow\ F(x)+c\le f(j)+s(j).
$$
At coefficient one, $B=10100$ and $V=13526$, check a descending word of length
10000 starting at $V$, using the maximum of $F$ below or at each ceiling.
The current endpoint and the ends of four preceding tens rows suffice since
the digit sum is at most 37 here. The [word](../../classification/lean/Classification/Decimal/PairCycle/Sync/Roof.lean)
remains within $V$ and can be repeated because higher clock digits only add cost.
Thus at $K=9998$ [every state at clock 10950](../../classification/lean/Classification/Decimal/PairCycle/Sync/Initial.lean)
lies between $-4999$ and $13526$.

## The finite merger

The phase selects 2059 possible integers, from $-4998$ to $13524$ in steps of nine.
The [independent calculation](verify_decimal_first_seed.py) gives the following counts
of distinct states from this initial cover.

| Clock | Count | Minimum | Maximum |
|---:|---:|---:|---:|
| 10950 | 2059 | −4998 | 13524 |
| 10900 | 199 | 64 | 13528 |
| 10000 | 11 | 1135 | 14500 |
| 8500 | 3 | 4000 | 10003 |
| 6850 | 2 | 9991 | 10009 |
| 6849 | 1 | 9993 | 9993 |

The [Lean evaluator](../../classification/lean/Classification/Decimal/PairCycle/Sync/SeedCode.lean)
stores $5000+y$, suppresses adjacent repetitions and reserves zero for an
absorbing error. [Soundness](../../classification/lean/Classification/Decimal/PairCycle/Sync/SeedSound.lean)
shows that every actual state remains represented or the error persists.
The kernel checks 36 successive equalities, ending in the singleton $[14993]$.
The independent calculation also reproduces all 35 intermediate lists.
The reverse bound supplies an initial cover. Propagating the entire cover
may subsequently admit values above that bound.

## Bounds for the next scales

For $0\le t\le10^u$ put $S(t)=\sum_{i<t}s(i)$. Splitting $t=10q+r$ gives
$$
 2S(t)=2(10-r)S(q)+2rS(q+1)+90q+r(r-1).
$$
Induction yields $2S(t)\le9ut$. This [mean bound](../../classification/lean/Classification/Decimal/PairCycle/Sync/Average.lean)
permits a shorter word when raising a reverse coefficient.

Suppose the ceiling at coefficient $C-1$ has cap $10^u$.
For $1\le u<j\le v$, the [coefficient increase](../../classification/lean/Classification/Decimal/PairCycle/Sync/Boost.lean)
gives a ceiling at coefficient $C$ with the same floor and cap $10^v$ when
$$
 27u+2C+2\le18j,\qquad 9v+\max(C,0)+2<10^{v-j}.
$$
In each nonfinal word of length $10^j$ the nonzero prefix pays for the increment.
The extra allowance at elapsed time $t\le10^u$ is
$\max(0,10^u+S(t)-(9j-9u-C)t)$, at most $10^u-t$ by the mean bound.
The final word is bounded by its length times the maximum one-step increment
plus the incoming cap.

Starting at coefficient one with cap relaxed to $10^5$ gives these
[exponents](../../classification/lean/Classification/Decimal/PairCycle/Sync/Tower.lean).

| Coefficient | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $j$ | 8 | 17 | 31 | 52 | 84 | 133 | 207 | 318 | 485 | 735 |
| $v$ | 11 | 20 | 34 | 55 | 88 | 137 | 211 | 322 | 489 | 740 |

The coefficient-two cap $10^{11}$ applies to floor 10100.
For $9k+1=10^{1111}$, using that power as pivot gives a coefficient-ten
ceiling at floor $9k+8$ with cap at most $9.5k$.
The same bound holds at $k=10^a$ for $a\ge10^{100}$ by a pivot at $9k$
and a coefficient-nineteen bound on the excess.
The seed alone does not establish synchronization at arbitrarily large scales.
