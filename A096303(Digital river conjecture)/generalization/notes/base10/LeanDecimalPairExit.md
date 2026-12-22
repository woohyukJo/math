# One aligned exit theorem for decimal phases 3 and 6

Write $s=s_{10}$ and $F(x)=x+s(x)$. Consider the nonnegative comparison
$$
 x_{i+1}=F(x_i)+c-s(i),\qquad x_i-i+c-1\equiv p(-1)^i\pmod9 .
$$
The congruence propagates since $s(x)\equiv x\bmod9$ and doubling exchanges 3 and 6.

**Theorem** ([PairCycle.exit](../../classification/lean/Classification/Decimal/PairCycle/Exit.lean)).
Let $100\mid E$, $i\le E$, and $x_i+c\ge i+1$.
Under any one of the following sets of conditions, there exists $j\in[i,E]$
with $x_j\ge E$ and all intermediate states nonnegative.

| $c$ | $p$ | Further condition on the initial clock |
|---:|---:|---|
| 0 | 6 | $i\bmod10\in\{0,1,2\}$ |
| 1 | 3 | None |
| 1 | 6 | $i\le2$ or $i\ge8$ |

This gives the cases of [DecimalExit](DecimalExit.md) and
[DecimalDiagonal](DecimalDiagonal.md) with targets divisible by 100.
It also covers targets with several nonzero digits.
The crossing time is a local comparison clock. The theorem by itself
does not identify a common visit of physical orbits.

## Returns to an aligned boundary

An aligned boundary $C>0$ has order $m\ge2$ if $10^m\mid C$ and
$s(C-1)+1=s(C)+9m$. Suppose the height is at least $C$ before clock $C$,
the remaining time is at most $10^m$, and $s(x_i)\ge s(C)$.
If the first step falls below $C$, measure the deficit by $v=C-1-x$.
With $j=C-i-1$ the first deficit is at most $9m-2-c-s(j)$.
A continuing deficit has update $F(v)-c-s(j)$.
The [reverse bound](../../classification/lean/Classification/Decimal/PairCycle/Before.lean)
gives the caps below, all strictly less than $10^m$, validating the digit split.
Once clock $C$ is reached, a continuing deficit at time $C+t$ has update
$F(v)+1-9m-c+s(t)$. It becomes negative within the indicated number of steps.
Reaching $C$ earlier is allowed.

| Order $m$ | Deficit cap | Steps after $C$ |
|---:|---:|---:|
| 2 | 36 | 5 |
| 3 | 90 | 10 |
| 4–13 | 180 | 10 |
| 14–111 | 1839 | 19 |
| At least 112 | $108m$ | 21 |

For $m\le13$ write $j=100q+t$, $d=q\bmod9$. For each group let $H$
be the largest $9m$ in it, and start each descending hundred with its indicated cap.
The admissible deficit before that step satisfies
$$
 v\equiv t+d+c-1-p(-1)^{t+1}\pmod9 .
$$
Maximize $F(v)$ in the residue up to the current ceiling, include $H-2$ as an
additional candidate for a first deficit, then subtract $c+d+s(t)$ and truncate at zero.
This is an upper comparison since $s(q)\ge d$.
Below 1000 the last admissible input maximizes $F$ within a residue.
The [81 short tests](../../classification/lean/Classification/Decimal/PairCycle/Short.lean)
bound every intermediate value. At the next hundred the same initial cap is available.

For larger orders the bound drops the phase condition. Put $G(v)=\max_{0\le x\le v}F(x)$.
The two descending tests $v\gets\max(H,G(v)+a-s(j))$, $9999\ge j\ge0$,
with $(H,a,v_{\rm initial})=(1000,0,1839)$ and $(108,1,1177)$
preserve the initial cap throughout. They repeat by digit separation.
For $m\ge112$ put $10^{p-1}\le9m<10^p$. Above the pivot $10^p$
the excess has coefficient one and floor $9p$.
The [large-order induction](../../classification/lean/Classification/Decimal/PairCycle/Large.lean)
bounds this excess by $18m$, giving $10^p+18m\le108m$.
For these orders a continuing deficit after the boundary decreases by at least
$6m$ per step for the first 21 steps. The [smaller cases](../../classification/lean/Classification/Decimal/PairCycle/After.lean)
use $G$ and the smallest order of each group.

## Starting and restarting a hundred

At $C+t$ write the position as $C+z$. Until the first output $z\ge100$
the local rule is
$$
 z'=\begin{cases}
 F(z)+c-s(t),&z\ge0,\\
 z+9m-1-s(-1-z)+c-s(t),&z<0 .
 \end{cases}
$$
The [local tests](../../classification/lean/Classification/Decimal/PairCycle/Local.lean)
have two forms. At an initial clock within a hundred we impose the starting conditions
of the theorem in local coordinates and require no dip below zero.
At a return we allow every nonnegative entry in the correct phase with $t\le10$
for $2\le m\le13$, or $t\le21$ for $m\ge14$.
In the latter group a dip clears the target on the next step already at $m=14$.
If an initial clock with global $i\ge8$ gives a local exception at $3\le t\le7$,
the prefix is positive, so the return test applies.

To finish, whenever an attained aligned level lies ahead of the clock,
use the highest differing digit of clock and height to choose a boundary $C$
between them. Its order and digit inequality are supplied by
[chooseBoundary](../../classification/lean/Classification/Decimal/Highest.lean).
The return just proved advances time strictly. If the clock has reached the boundary,
the local test advances to the next aligned level. A height already beyond that
level allows the same boundary selection again. Every chosen boundary below $E$
has at least 100 clocks remaining up to $E$, so the return allowance fits.
Induction on the remaining clock proves the theorem.

An [independent integer check](verify_decimal_pair_exit.py) enumerates 6371 local
starts and all compatible short deficits, and recomputes the two unrestricted
reverse tests and four finite recovery bounds. The Lean kernel evaluates the finite
tests in the proof independently of this script.
