# A common aligned exit theorem in base six

Write $s=s_6$, $F(x)=x+s(x)$, $A=\{1,4\}$ and $B=\{2,3\}$ modulo five.
Consider the exact comparison on nonnegative heights
$$
 x_{i+1}=F(x_i)+c-s(i),\qquad x_i-i+c-1\equiv2^ip\bmod5.
$$

**Theorem** ([Six.exit](../../classification/lean/Classification/Six/Exit.lean)).
Suppose $36\mid E$, $i\le E$ and $i+1\le x_i+c$.
For each of the four choices below there exists $j\in[i,E]$ with $x_j\ge E$.
The whole portion from $i$ to $j$ has nonnegative height.

| Phase set of $p$ | $c$ |
|---|---|
| $A$ | 1 or 2 |
| $B$ | 2 or 3 |

The theorem combines the aligned cases of [SixExit](SixExit.md),
[SixShiftExit](SixShiftExit.md) and [SixDoubleExit](SixDoubleExit.md).
The target may be any multiple of 36. It bounds the time of first attainment
without asserting a lower bound on the height at clock $E$.

## The first block

Multiplication by two exchanges the phase sets. Negation preserves each set.
Thus it suffices to check the pair containing the signed residue at even clocks
and the opposite pair at odd clocks. The initial inequality is strict by the phase.
If $x_i<i$, the only possibility is $c=3$ and $x_i=i-1$.
Here $i=E$ is excluded by the phase at an even clock, and $s(i)\le s(i-1)+1$
gives $x_{i+1}\ge i+1$.

Otherwise put $C=36\lfloor i/36\rfloor$. Subtract $C$ from the clock and position.
Each $0\le t,z<36$ in the prescribed phase with $t+1\le z+c$ reaches
height 36 by clock 36, as checked in [Local.lean](../../classification/lean/Classification/Six/Local.lean).
Until the first hit the prefixes cancel. Thus some aligned boundary is attained
by its own clock.

## A reverse bound

Suppose $i<C\le x_i<E$ with $36\mid C$.
The [highest differing digit](../../classification/lean/Classification/Six/Highest.lean)
of $i,x_i$ selects a boundary $D$ with
$$
 i<D\le x_i,\quad 6^m\mid D,\quad m\ge2,\quad
 D-i\le6^m,\quad s(D-1)+1=s(D)+5m,\quad s(D)\le s(x_i).
$$
Let $H=5m$. At clock $D-1-j$ a first drop below $D$ creates a deficit
$r'=D-1-x'$ of at most $H-2-c-s(j)$. During a continuing drop,
$r=D-1-x$ has update $r'=F(r)-c-s(j)$.
It suffices to bound both with a ceiling for $c=1$.

Let $G(v)=\max_{0\le r\le v}F(r)$. Read the following words from $j=N-1$ to zero
starting at $v=V$, with $v'=\max(0,\max(H_*-2,G(v))-1-s(j))$.

| Order $m$ | $H_*$ | $V$ | $N$ |
|---|---:|---:|---:|
| 2 | 10 | 10 | 36 |
| 3 | 15 | 21 | 36 |
| 4–10 | 50 | 63 | 36 |
| 11–12 | 60 | 132 | 216 |
| 13–43 | 215 | 263 | 216 |

All words preserve $V$ and can be repeated because higher clock digits
only add cost. Two auxiliary words use $v'=\max(L,G(v)+1-s(j))$
with $(L,V,N)=(40,593,1296)$ and $(216,1124,7776)$.
These are [kernel checks](../../classification/lean/Classification/Six/Reverse.lean).

For $m\ge44$ the [large-order induction](../../classification/lean/Classification/Six/Long.lean)
gives $V=25m$. With $6^q\le H<6^{q+1}$, round $H$ up to
$2\cdot6^q$ if possible and to $6^{q+1}$ otherwise.
The pivot has digit sum at most two, so the excess requires coefficient at most one
and floor $5(q+1)$. For $q=3$ use the cap 593. For $4\le q\le42$ the cap 1124
is below $2\cdot6^q$. For $43\le q\le111$ a further pivot at $6^4$
and one coefficient increase suffice. For larger $q$ take the shorter estimate
at $q+1$ and raise the coefficient twice starting at exponent $\lfloor q/16\rfloor$.
In all cases the resulting cap fits strictly below $6^m$,
justifying the deficit updates.

## Finishing a return

A return to $D$ before its clock gives a new aligned boundary. Otherwise
write $x=D+z$ at clock $D+t$. The local recurrence is
$$
 z'=\begin{cases}
 z+s(z)+c-s(t), & z\ge0,\\
 z+5m-1-s(-1-z)+c-s(t), &z<0 .
 \end{cases}
$$
For $2\le m\le7$ every permitted $z=-1-r$ at $t=0$, $0\le r\le V$,
reaches 36 by clock 36 in the [signed comparison](../../classification/lean/Classification/Six/Small.lean).
For larger $m$ one can take a digit bound $S$ on $[0,V]$ with
$V<6(5m-S-5)$. Thus within six steps $z$ becomes nonnegative.
All permitted nonnegative starts at $t\le6$ then reach 36 by clock 36.
The local checks use $m=8,9,10$. At $m=10$ any dip is followed by an immediate
hit, so increasing the order is harmless.

The [advancement proof](../../classification/lean/Classification/Six/Advance.lean)
repeats this process. If a boundary is reached exactly on time,
the first-block calculation applies again. Every boundary considered before
exit lies at least 36 below $E$, and each advancement increases the clock strictly.
This proves the theorem by induction on the remaining time.

The [independent calculation](verify_six_aligned.py) uses absolute heights
and clock values. It checks 1095 initial cases, 459 short returns and 1212
later returns, and uses direct prefix maxima for all seven reverse words.
The upper and synchronization arguments for the full meeting theorem are separate.
