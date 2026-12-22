# The decimal digital river theorem

Write $s(x)$ for the decimal digit sum. Fix $e\in\mathbb N$ and set
$T_e(x)=x+s(x)+e$. Allow $x\ge0$ with $x+e>0$.
Two starts meet if they have a common forward iterate, with independent iteration counts.

**Theorem.** For all permitted $x,y$,
$$
 \exists i,j\ge0,\ T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 \gcd(x+e,9)=\gcd(y+e,9).
$$
There are exactly three meeting classes for every fixed $e$. For $e=0$
every positive integer $x$ meets $\gcd(x,9)$, so 1, 3 and 9 are representatives.

The result is formalized in [Complete.lean](../../classification/lean/Classification/Decimal/Complete.lean).
The declarations are `decimalCycles`, `decimalIff`, `decimalCount` and `decimalRepresentative`.
The count means that three pairwise disjoint positive representatives cover
all permitted starts. [Audit.decimal](../../classification/lean/Audit.lean) gives
the criterion with an independently specified digit sum and iteration.

## Proof structure

Since $s(x)\equiv x\bmod9$, the shifted residue doubles. The cycles are
$\{0\}$, $\{3,6\}$ and $\{1,2,4,8,7,5\}$, with gcd values 9, 3 and 1.
They cannot mix. The [zero-class theorem](../../zero_cycle/AlignedZero.md)
handles the first and the [four-block argument](LeanDecimalUnits.md) handles
the third. This note completes the second cycle.

The [alignment theorem](LeanDecimalPairSort.md) reduces the second cycle to
$D_1(9h)$ for arbitrarily large $h$. Recall that $D_\epsilon(K)$ means
that the descending recurrence
$$
 y_{t-1}=\begin{cases}
 y_t+s(y_t)+1-s(t-1),&y_t\ge0,\\
 y_t+K+1-s(-1-y_t)-s(t-1+\epsilon),&y_t<0
 \end{cases}
$$
has a common value at zero from all starts at $U(K)=10^{\lfloor K/18\rfloor}$
with $|y|\le W(K)=10^{\lfloor K/45\rfloor}$ and
$(-1)^t(y-t+3)\equiv3\bmod9$. We use only parameters with $9\mid K+1-\epsilon$.
This phase condition propagates to every smaller clock.

Write $P=10^k$ and take the following two choices of pivot $T$.

| Case | $k$ | $T$ | $(K,\epsilon)$ |
|---|---|---|---|
| Second seed | 1111 | $P$ | $(P-2,0)$ |
| Induction | $9k+1=10^{1111}$ or $k=10^a$, $a\ge10^{100}$ | $9P$ | $(9P-1,0)$ or $(9P,1)$ |

In both cases we prove $D_0(9k-1)\Rightarrow D_\epsilon(K)$.
The [first seed](LeanDecimalFirstSeed.md) supplies $D_0(9998)$, where $9998=9\cdot1111-1$.
The second seed therefore gives the input for $k_2=(10^{1111}-1)/9$.
At $k=k_j$ the induction gives both $D_0(9k_{j+1}-1)$ and $D_1(9k_{j+1})$,
where $k_{j+1}=10^{k_j}$. This sequence is unbounded.
See the [formal induction](../../classification/lean/Classification/Decimal/PairCycle/Sync/Replay.lean).

## The common comparison

Put $b=\lfloor k/40\rfloor$, $H=10^b$, $J=10^{2b+10}$.
By the [initial contraction and reverse estimates](LeanDecimalFirstSeed.md)
we can restrict the trajectory to $0\le t\le19P$ with
$$
 -(9k+18)\le y_t\le T+H,\qquad
 y_t\le T+9.5k\quad\text{if }T=9P.
$$
Indeed the nonnegative excess above $T$ uses reverse coefficient $1+s(T)$,
which is two or ten. A negative state during these last clocks can only be
entered from a nonnegative one because the earlier lower bound is $-K/2$.
This [restriction](../../classification/lean/Classification/Decimal/PairCycle/Sync/Orbit.lean)
preserves the final output.

We show that $v(P)=\max(0,T-1-y_P)\le H$.
Read $t=B-i$, $0\le i\le T$, on one or two successive intervals.
For $T=P$ use $B=2P$. For $T=9P$ use $B=19P$ and $B=10P$.
Whenever $0\le y_{B-i}<T$, write $v_i=T-1-y_{B-i}$. The [digit identities](../../classification/lean/Classification/Decimal/PairCycle/Sync/Word.lean)
give
$$
 T-1-y_{B-i-1}=v_i+s(v_i)-s(i),\qquad v_i-i-1\equiv6(-1)^i\bmod9
$$
at inputs $i<T$. In fact $s(B-1-i)+s(i)=9k+s(T)$ and
$s(T-1-v)+s(v)+1=9k+s(T)$.

At the end of each interval $y_{B-T}\ge0$ since $s(B-T)=1$ and a negative
input recovers in one step. If $y_{B-T}\ge T$ the required distance is already zero.
Otherwise take the [last uninterrupted interior portion](../../classification/lean/Classification/Decimal/PairCycle/Sync/Interior.lean).
It cannot start at $i=0$, since the residue then forces $v_0\ge7$ and the
[exit theorem](LeanDecimalPairExit.md) forces an exit through $T$.
A new entry has $v_i\le30k$.

Every input of the portion with $i\equiv1\bmod10$ satisfies $v_i\le i$ by
the same exit theorem. Advancing the clock to $j=i+1$ gives
the [lag comparison](../../classification/lean/Classification/Decimal/PairCycle/Sync/Lag.lean)
$$
 v'\le v+s(v)+1-s(j),\qquad v-j\equiv3(-1)^j\bmod9,\qquad
 v<j\quad\text{if }j\equiv2\bmod10 .
$$
It ends at $j=T$ on the state $v_{T-1}$. The last actual step cannot
increase this value. A fresh entry at the endpoint is covered separately.

## Second seed

Here $k=1111$ and $30k\le40000$. The [fixed gap lemma](../../classification/lean/Classification/Decimal/PairCycle/Sync/Gap.lean)
shows that the lag comparison from any entry of height at most 40000
ends at most at $10^6-6500$ at every power $10^m$ with $m\ge6$.
At $10^6$, translate the final $10^5$ clocks by $9\cdot10^5$ in both coordinates.
The lag test and the residue exclude a nonnegative excess at translated clock two.
The [quarter bound](LeanDecimalPairUpper.md) applies thereafter and gives at most 925000.

Assume the gap at $N=10^m$. During the first 120 clocks after $N$
the gain below $10^6$ is at most $120\cdot54=6480$.
Above $10^6$ the effective coefficient is two on the original clock,
with fresh entries at most 54. On the first 10000 clocks after $N$
subtract the clock prefix of weight one. A [direct upper comparison](../../classification/lean/Classification/Decimal/PairCycle/Sync/Delay.lean)
beginning at clock 120 has peak 1122 and raw end 22.
Later length-10000 words before $10N$ have prefix digit sum at least two,
so the phase-3 upper bound applies. Thus the original height is at most 1001330.
On the last 1000 steps write the input clock as $10N-1-u$. Its digit sum
is at least $63-s(u)$. The [terminal comparison](../../classification/lean/Classification/Decimal/PairCycle/Sync/Repair.lean)
from 1001330, with fresh entries at most 40000, ends at most at 992911,
restoring the gap. Both finite bounds are also checked by
[direct maximization on residues](verify_decimal_fixed_gap.py).

Taking $m=k$ and using $10^6\le H$ gives $v(P)\le H$.

## Higher scales

Here $T=9P$. Translate the last $P/10$ clocks of the first lag comparison
by $89P/10$. The [same quarter bound](../../classification/lean/Classification/Decimal/PairCycle/Sync/GapStart.lean)
gives a gap at least $3P/40$. In particular at the start of the second interval,
$y_{10P}\ge0$ and $20v_0+P\le20T$, using the truncated distance if $y_{10P}\ge T$.

In the second interval an interior checkpoint $v_i\ge i+1$ occurs at $i\le2$
and still has gap at least $P/20$. For $i=0,1$ the phase suffices.
Above $T$, the excess starts at most at $9.5k$ and decreases by at least
$8k-2$ on each of the first two steps while present.
This also gives enough height at an entry on step two.
The [checkpoint](../../classification/lean/Classification/Decimal/PairCycle/Sync/Launch.lean)
forces an [exit through T](../../classification/lean/Classification/Decimal/PairCycle/Sync/Hit.lean)
by clock $T$. Its gap and the step bound $9k+9$ force that exit at or after $J$.
All subsequent entries are late. The last interior portion thus begins after $J$
with height at most $30k\le H$. Concatenating clock words of length $J$
until $9P$ gives the terminal bound $H$. This proves
[the common distance estimate](../../classification/lean/Classification/Decimal/PairCycle/Sync/Small.lean)
in both cases.

## Copying the smaller recurrence

During $0\le t\le P$ the nonnegative distance below $T$ has coefficient
$-1$ or $-9$ on the increasing clock $P-t$. The [final upper estimate](../../classification/lean/Classification/Decimal/PairCycle/Sync/Last.lean)
gives $|y_t-T|\le W(9k-1)<P$.
Set $C=P/10$ at the second seed and $C=9P/100$ at the higher scales.
For $0\le u\le U(9k-1)$ put $z_u=y_{C+u}-T$.
The equal digit sums $s(C)=s(T)$ cancel on the nonnegative branch.
Below the pivot, $s(T-1)+1=s(T)+9k$ gives the negative branch.
The [exact translated rule](../../classification/lean/Classification/Decimal/PairCycle/Sync/Copy.lean)
is the recurrence at $(9k-1,0)$ and the phase is unchanged.
Hence $D_0(9k-1)$ gives one value at $C$. The remaining updates preserve equality.
This completes the induction and the decimal theorem.
