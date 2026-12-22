# Global meeting of the six decimal unit residues

Let $T_e(x)=x+s_{10}(x)+e$ on the nonnegative integers, with $e\ge0$ integral.
Meeting permits different iteration counts.

**Theorem.** Suppose $3\nmid x+e$. Then
$$
 \exists i,j\ge0,\ T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad 3\nmid y+e .
$$
In particular the ordinary decimal river from 1 meets precisely the nonnegative integers
that are not multiples of 3. The [Lean proof](../../classification/lean/Classification/Decimal/Units.lean)
is unconditional. [Audit.decimalUnits](../../classification/lean/Audit.lean) uses a digit sum specified
by its recursion and a second definition of iteration.

Necessity follows from $T_e(x)+e\equiv2(x+e)\pmod9$. For sufficiency, the
[previous reduction](LeanDecimalFive.md) requires one low state at coefficient five.
This note proves its existence. Together with the [zero class](../../zero_cycle/AlignedZero.md),
the formal results settle two of the three residue cycles. The global statement
for residues 3 and 6 is proved in [the signed induction](LeanDecimalComplete.md).

## One interval suffices for the split

Use the signed height $w$ and the clock of [DecimalMeeting](DecimalMeeting.md).
Write $P=10^h$, $Q=P/10$, $R=P/100$, $L=P/1000$, with $h$ sufficiently large.
A repeat subtracts $P$ from a tentative height and keeps the clock unchanged.
We prove at **every** occurrence of row $Q$ that
$$
 w_Q\le Q+6.1L \quad\text{or}\quad w_Q\ge Q+R-11h .
$$
Fix the repeat count of this occurrence. At any earlier input with the same count
a further repeat is impossible, by monotonicity of the count and clock in physical time.
If height $J=Q+R$ was attained or exceeded at this count, the
[retention estimate](../../classification/lean/Classification/Decimal/Front/Retain.lean)
applies since $s(P-J)=s(89R)=17$. The reverse bound with error at most $9h/10$
gives the second alternative.

Otherwise consider only $9R\le i<Q$, the last of the six intervals in the earlier argument.
Set $B=Q+5L$, $t=i-9R$, $x=w-B$. On every nonnegative excess we have
$0\le x<5L$ and
$$
 s(9R+t)=9+s(t),\qquad s(B+x)=6+s(x),\qquad
 x'=x+s(x)+2-s(t).
$$
For $t<L$ a checkpoint $x\ge t$ would reach $5L$ by clock $5L$,
contradicting avoidance of $J$. The [checkpoint lemma](../../classification/lean/Classification/Decimal/Lag/Checkpoint.lean)
works at any clock. It reaches the next multiple of 100 by treating a possible
carry in the tens digit, then uses the aligned ascent.
The unit phase excludes $x=t-1$, so every such input satisfies $x+2\le t$.

## Strict lag and its consequence

For $n\ge4$, take a nonnegative coefficient-two track starting at any clock,
with initial height at most $9n+40$, unit phase, and $x_i+2\le i$ at each input.
If it ends at clock $10^n$, its endpoint is at most $10^n/4$.
The [induction](../../classification/lean/Classification/Decimal/Lag/Bound.lean)
permits the final output to violate the input inequality.

For $4\le n\le22$ the entry allowance is at most 240. A direct lag comparison
through clock 10000 returns at most 240. Later words of length 10000
have effective coefficient at most one and preserve that bound at their ends.
For $n\ge23$ write $M=10^{n-2}$. In the last tenth before clock $10M$ subtract
$9M$ in both coordinates. At its beginning the excess is absent by strict lag.
Every new entry in that tenth has excess at most $9(n-2)+40$.
The smaller induction therefore gives $x_{10M}\le9M+M/4$ if present.
A track starting later already satisfies the same height bound.

For clarity, the [delayed estimate](../../classification/lean/Classification/Decimal/Lag/Tail.lean)
used here starts at any clock at least $A=10^a$, $a\ge22$, from height at most $37A/40$.
It gives height at most $A+A/10$ through clock $10A$.
Take $p=\lfloor(a-12)/3\rfloor$ and $b=2p+10$.
The first $10^b$ clocks after $A$ permit total gain at most
$(9a+2)10^b\le10^{p+b}\le A/100$ below $A$.
Every later word of length $10^b$ before $10A$ has prefix digit sum at least two.
Above $A$ the effective coefficient is at most one, with entry allowance $10^p$.
The earlier floor bound gives excess at most $2\cdot10^{p+4}<A/10$.
Taking $A=10M$ proves the induction.

In the physical interval above $B$, each new nonnegative portion starts with excess at most
$9h+5\le9(h-3)+40$. A reset is below $B$. Apply the strict lag result through $t=L$
if that row is present, then the delayed estimate with $A=L$. Later entries
satisfy its starting bound directly. This proves $w_Q\le B+1.1L$ in the remaining case.
See [history](../../classification/lean/Classification/Decimal/Lag/History.lean)
and [splitAtQ](../../classification/lean/Classification/Decimal/Lag/Split.lean).

## Early passage in the high case

Translate by $Q$ in both coordinates at clock $Q$.
The new coefficient is five. The high case starts at height at least $R-11h$.
It suffices to attain $9Q$ by local clock $2Q$. The first physical repeat is then
on a row in $[Q,3Q)$ and its reset supplies the required low state.

The [induction](../../classification/lean/Classification/Decimal/Early/Induction.lean)
uses the transfers of [DecimalEarly](DecimalEarly.md) with the following changes.

* At coefficient five, from clock at most two the target $10^d$ is reached by
  $3\cdot10^{d-1}$ for every $d\ge4$. At $d=4$ advance to clock two, then take the
  minimum possible $v+s(v)$ for $v$ above the current lower bound in its required residue.
  The six hitting clocks, in phase order $1,2,4,5,7,8$ for $i+1-x-c\bmod9$,
  are $1315,1334,1313,1347,1352,1267$.
* At coefficient six the [local comparison](../../classification/lean/Classification/Decimal/Early/SixLocal.lean)
  reaches 1000 by local clock 102 for each starting clock 0, 1, 2.
  The [moving target argument](../../classification/lean/Classification/Decimal/Early/Six.lean)
  reaches $10T$ by $T+2$ for any positive multiple $T$ of 100.
* For two-step recovery put $K=9m$. The following constant ceilings $V$ and
  digit bounds $S$ suffice for all the short reverse comparisons.

| $m$ | $V$ | $S$ |
|---|---:|---:|
| 2–3 | 32 | 11 |
| 4–6 | 62 | 14 |
| 7–12 | 108 | 18 |
| 13–23 | 214 | 19 |
| 24–45 | 408 | 21 |
| 46–79 | 714 | 24 |
| 80–149 | 1344 | 27 |

For $0\le x\le V$ one has $x+s(x)\le V+12$ and $s(x)\le S$.
Also $K\le V<10^m$ and $V+2S+1<2(K+10)$.
The first inequality on $x+s(x)$ absorbs the reverse coefficient $-12$
even if the clock charge is dropped. The final inequality ensures
[recovery within two steps](../../classification/lean/Classification/Decimal/Early/Recover.lean).
For $m\ge150$ the [large-scale estimate](../../classification/lean/Classification/Decimal/Early/Control.lean)
rounds $K$ up to a pivot of digit sum at most nine and size at most $3K/2$.

In the induction step take $R=10^{d-2}$ and measure times and heights in units of $R$.
An entry in the first column gives a height attained by the stated clock.
The middle column lists the translated coefficient or the retention argument.

| Starting clock and height | Argument | Resulting clock and height |
|---|---|---|
| $(0,0)$ with initial delay at most two actual steps | Smaller induction | $(3,10)$ |
| $(3,10)$ | 3, then retention | $(10,16)$ |
| $(10,16)$ | 6 above 11 | $(11,20)$ |
| $(11,20)$ | Smaller induction above 20 | $(14,30)$ |
| $(14,30)$ | 3, then retention | $(20,35)$ |
| $(20,35)$ | 6 above 30 | $(30,100)$ |

At the high start, two initial steps suffice to recover height $R$ if needed.
Coefficient six then gives $(1,10)$, the induction gives $(4,20)$,
and coefficient three and retention give $(10,25)$.
Coefficient six above 20 finishes by $(20,100)$.
The [physical lift](../../classification/lean/Classification/Decimal/Early/Physical.lean)
stops at the first crossing, so only the inputs before height $9Q$ require digit separation.

The [independent integer checks](verify_decimal_units.py) recompute the lag table,
both lower comparisons and the seven constant ceilings. The Lean proof uses kernel
evaluation for the finite comparisons. It does not use the Python output.

## Conclusion

The two cases give the low state either at $Q$ itself or at a repeat before $3Q$.
The coefficient-five delay excludes repeats in the critical window, and
[the final three transfers](LeanDecimalFour.md) apply. The resulting point is common
to all unit starts below a cutoff that grows without bound.
In Lean, `Decimal.dip` discharges the last hypothesis for `Decimal.allUnits`.
The other nonzero cycle supplies the hypothesis of `Decimal.fromThree`.
