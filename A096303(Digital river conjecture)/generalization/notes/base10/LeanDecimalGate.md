# A decimal interval bound from the last two blocks

For a fixed integer $e\ge0$ let $T_e(x)=x+s(x)+e$, with $s$ the decimal digit sum.
Write $\ell(r)$ for the number of decimal digits of a positive integer $r$.

**Theorem** ([wideIntervals](../../classification/lean/Classification/Decimal/Gate/Wide.lean)).
For every $n$ there are integers $a>n$, $w\ge n$ and $z$ such that
$$
 9\mid a+e,\qquad 10w\ge9\ell(a+w),\qquad
 \forall t\in[0,w]\cap\mathbb Z,\quad 3\nmid t\ \Longrightarrow\
 \exists j\ge0,\ T_e^j(a+t)=z .
$$
The width $w$ counts gaps. Of the $w+1$ starting positions, precisely
$w-\lfloor w/3\rfloor$ are units after adding $e$.
The theorem chooses the interval. Visit times may differ.

## Placement and size

Use the scales of [the terminal proof](LeanDecimalTerminal.md).
Write $P=10^h$, $Q=P/10$, $H=9h$, $B=P^2$, and use $d$ for the drift after the carry.
The scale can be chosen arbitrarily large, with $e<d\le2h$.
Take $M+1=N10^\tau$, where $N$ has $d-e$ digits all equal to one and
$d+9\tau+H+2=P+1$. The two prefixes $M-1,M$ have local drifts $P-H-3,P-H-2$.
Set
$$
 a=(M-1)B+2,\qquad w=Q+81h-2,\qquad k=d-e+\tau+2h .
$$
Then $a+w<MB\le10^k$, and
$9k=P+8d-9e+9h-1\le P+25h\le10w$.
The congruence $P\equiv1\bmod9$ gives $a+e\equiv0\bmod9$.
Thus the allowed starts have unit phase and offset $2+t\le Q+81h$.
The next argument sends them into the range of [the last block](LeanDecimalBands.md).
Lifting both blocks gives the common point $(M+1)B+\mathrm{target}$.

## The coefficient-three block

Use the clock and signed height of [DecimalMeeting, Section 2](DecimalMeeting.md).
Put $A=10^{\lfloor h/2\rfloor}$.
For an incoming unit offset $u\le P+H$ the two sufficient conditions are
$$
 u\le Q+81h\qquad\text{or}\qquad P\le u+A .
$$
In the left case the initial height $P-1-u$ is at least $9Q-81h-1$.
[The fast comparison](../../classification/lean/Classification/Decimal/Gate/Burst.lean)
recovers $9Q$ within eleven steps and then uses coefficient $3+9=12$
above that level. It forces a repeat by clock $P/100$.
After the reset the height is at most $H+5$. The delayed restart below forces a further repeat.
In the right case a nonnegative height at most $A$ is available by clock two,
and the aligned lower bound forces a repeat directly.

In both cases the last uninterrupted nonnegative portion leading to the required repeat
starts at height at most $A$. Any return from below zero also satisfies this bound.
The [cell estimate](../../classification/lean/Classification/Decimal/Cell/Delay.lean)
excludes a hit through clock $101P/1000$, so the repeating input has index at least $Q+P/10^8$.
After this reset consider successive words of length $P/10^8$.
More generally for coefficient $2+b$, $1\le b\le3$, every word starting at or after
$bQ+P/10^8$ has prefix digit sum at least $b+1$.
This leaves coefficient at most one. The [late bound](../../classification/lean/Classification/Decimal/Gate/Late.lean)
keeps each nonnegative portion below $A-H-5$, excluding another repeat.
The signed negative estimate handles an early crossing of the physical boundary.
Hence the next offset $v$ satisfies $8v\le9H$ or $P\le v+A$.
This suffices for [lastTwo](../../classification/lean/Classification/Decimal/Gate/Result.lean).

## Delayed restart

Write $R=10^m$, $U=10R$, $T=100R$, $m\ge2$. Put $X=T+w$ for signed height $w$.
The [induction](../../classification/lean/Classification/Decimal/Gate/Restart.lean)
uses a parameter $\eta$ and the rule
$$
 X'+s(i+\epsilon)=X+s(X)+2+\epsilon,\qquad
 \epsilon=\begin{cases}\eta& X<T,\\0& X\ge T.\end{cases}
$$
For $\eta=1$ this is the signed rule before the hit. The case $\eta=0$ supplies
an ordinary comparison inside the induction.
From $i\le R$, $X\ge T$ and unit phase, $X$ reaches $2T$ by time $T$.

The reverse bound controls deficits below $T$ up to clock $R$.
Recovery occurs within eleven further steps, within one if $m=2$.
At $m=2$ start with height zero as a lower bound at clock 100 or 101.
For phase $q=i-2-w\bmod9$, round a lower bound up to the first compatible $v$.
Minimize $y+s(y)$ over compatible $y\ge v$, then add $3-s(i)$ and double the phase modulo nine.
Candidates above $v+s(v)$ cannot improve the minimum. Stop at height at least
$100\lceil i/100\rceil$ and use the aligned ascent. The stopping clocks are

| Start | $q=1$ | 2 | 4 | 5 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| 100 | 146 | 155 | 156 | 143 | 139 | 255 |
| 101 | 143 | 146 | 155 | 139 | 255 | 339 |

For $m\ge3$, subtract $R$ from the clock. The coefficient drops to two.
The first 100 rows, with a possible dip repaired by the shifted rule,
give a checkpoint at height at least 100. Aligned ascent gives $9R$ by $U$ on the original clock.
Return to at least $9R$ at $U+t$ with $t\le11$ ($t\le4$ for $m=3$).
The excess now has coefficient $3+9-1=11$. Speed ten reaches height $U$
by clock $U+10^{m-1}$. Subtract $U$ from the clock and apply the smaller
induction with $\eta=0$ to the height itself. It gives height $2U$ by clock $2U$.
Aligned ascent finishes at $T$.

[The independent calculation](verify_decimal_restart.py) checks the table,
the initial speed-ten comparisons and the repeated reverse bound 58.
The Lean kernel evaluates the finite inequalities directly. The earlier
[hand argument](DecimalGate.md) used a larger base case at $m=3$.

## Remaining global hypotheses

[Decimal.fromTwo](../../classification/lean/Classification/Decimal/Gate/Result.lean)
requires the transfers with coefficients five and four to deliver one of the two
incoming ranges above, and a separate meeting theorem for residues 3 and 6.
The interval theorem uses neither hypothesis.
