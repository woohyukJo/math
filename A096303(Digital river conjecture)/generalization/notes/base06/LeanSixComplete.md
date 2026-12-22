# The base-six digital rivers

Let $s=s_6$ and $T_e(x)=x+s(x)+e$, with $e\ge0$ fixed. For nonnegative integers $x,y$ satisfying $x+e>0$ and $y+e>0$,
$$
 \exists i,j\ge0,\quad T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 (5\mid x+e\iff5\mid y+e).
$$
In particular $R_6(e)=2$ for every such $e$. The [final Lean module](../../classification/lean/Classification/Six/Complete.lean) gives the cycle criterion, the divisibility criterion and two disjoint positive representatives covering all permitted starts. [Audit.senary](../../classification/lean/Audit.lean) states the result for any digit sum specified by its recurrence, with independent iteration counts.

## Proof map

The shifted residue doubles modulo five. The two cycles are $\{0\}$ and $\{1,2,4,3\}$. Necessity follows, and the [zero-cycle theorem](../../zero_cycle/AlignedZero.md) deals with the first cycle.

For the other cycle, [sorting](LeanSixReduction.md) and [first passage](LeanSixLaunch.md) give two comparison paths. The [clock budgets](LeanSixCells.md), [phase-one calculation](LeanSixOne.md), [eight interval comparisons](LeanSixGrid.md) and [three lower bounds](LeanSixHalf.md) determine the needed order of their crossings. The [last-row reduction](LeanSixRows.md) brings both to the same phase and reduces their meeting to the signed assertion below. This note proves that assertion and closes the implication.

## The signed statement

For positive descending clock $t$, write
$$
 y_{t-1}=\begin{cases}
 y_t+s(y_t)-s(t-1),&y_t\ge0,\\
 y_t+K-s(-1-y_t)-s(t-1+\epsilon),&y_t<0.
 \end{cases}
$$
We use $\epsilon\in\{0,1\}$ and $K+1\equiv\epsilon\bmod5$. The [phase identity](../../classification/lean/Classification/Six/Signed/Phase.lean) preserves $2^t(y_t-t+2)\bmod5$. Put
$$
 U(K)=6^{\lfloor K/10\rfloor},\qquad W(K)=6^{\lfloor K/25\rfloor}.
$$
Write $S(K,\epsilon)$ if all inputs of phase one and magnitude at most $W(K)$ at clock $U(K)$ have the same output at zero. We need $S(5\cdot6^k+55,1)$ for arbitrarily large $k$.

For $K\ge1294$, the [initial contraction](../../classification/lean/Classification/Six/Signed/Initial.lean) puts the state in $[-K/2,K)$ by the time $W(K)$ steps have elapsed. Outside that interval the absolute value decreases strictly. Thereafter the lower bound $-K/2$ persists and a single step gives $y_t\ge-s(t)$. Indeed, from a negative input $v$ the trivial estimate $s(-1-v)\le-1-v$ and $s(t+\epsilon)\le s(t)+1$ suffice.

## The finite seed

Take $K=1294$ and $\epsilon=0$. Above 1296 the excess has coefficient one and is bounded by 593 using the [reverse ceiling](../../classification/lean/Classification/Six/Reverse.lean). More explicitly, a crossing from below injects at most 20, and subadditivity propagates the excess by the same upper inequality. At clock 1296 the reachable inputs are contained in $[-647,1889]$. Phase one restricts this interval to the 507 multiples of five from $-645$ through 1885.

The [kernel calculation](../../classification/lean/Classification/Six/Signed/Seed.lean) sends all 507 inputs to 1301 at clock 214 and then to 1349 at zero. It drops adjacent equal values after each step. A [separate calculation](verify_six_signed.py) uses sets of signed integers. The [base theorem](../../classification/lean/Classification/Six/Signed/Base.lean) gives $S(1294,0)$.

## A common descent

Suppose $S(5k-1,0)$, with $k\ge259$. Put $N=6^k$, $T=dN$. The two instances of the [descent lemma](../../classification/lean/Classification/Six/Signed/Descent.lean) are

| $d$ | $(K,\epsilon)$ | Initial clock needed after contraction | Upper bound on $y-T$ |
|---|---|---:|---:|
| 1 | $(N-2,0)$ at $k=259$ | $2N$ | $6^{11}$ |
| 5 | $(5N-1,0)$ or $(5N+55,1)$ at the induction scales | $11N$ | $5k+\lfloor k/2\rfloor$ |

The upper bounds follow from the [positive excess estimate](../../classification/lean/Classification/Six/Signed/Upper.lean) and [reverse bounds](../../classification/lean/Classification/Six/Signed/Pivots.lean). To start the second row at $k=(6^{259}-1)/5$, two pivots at $6^{259}$ and $6^4$ reduce the excess to coefficient seven at floor 36. The [coefficient induction](../../classification/lean/Classification/Six/Signed/Reverse.lean) gives the bound $6^{138}$ there. At later $k=6^a$, the pivot $5k$ and the existing unrestricted reverse bound at coefficient ten suffice.

The common target at clock $N$ is
$$
 y_N=-1\quad\text{or}\quad T\le y_N+6^{\lfloor k/10\rfloor}+1 .
$$
For each block starting at $aN$ use $i=aN-t$ and $v=T-1-y$. For $(d,a)=(1,2),(5,11),(5,6)$, the [digit identities](../../classification/lean/Classification/Six/Signed/Digits.lean) give, as long as $0\le v<T$,
$$
 v'=v+s(v)+1-s(i).
$$
The [last uninterrupted interior segment](../../classification/lean/Classification/Six/Signed/History.lean) of a block ending inside has strict lag $v_i<i$ on all its inputs. A checkpoint would force an exit by the end of the block. A fresh entry has height at most $15k$.

For $d=1$ strict lag excludes a start at clock zero. The [fixed-gap estimate](../../classification/lean/Classification/Six/Signed/Gap.lean) bounds the final interior value by 7275. It uses [two short checks](../../classification/lean/Classification/Six/Signed/GapScan.lean), the first 1296 and last 150 clocks between successive powers, with a subcritical comparison in between.

For $d=5$ the [first block](../../classification/lean/Classification/Six/Signed/FirstWord.lean) ends at $6N$ with either $y=-1$ or $y+1\ge3\cdot6^{k-2}$. Thus the [second block](../../classification/lean/Classification/Six/Signed/SecondWord.lean) acquires a checkpoint within two steps, still at least $3\cdot6^{k-2}$ below its target. This forces an exit, but [no exit can occur](../../classification/lean/Classification/Six/Signed/Delay.lean) before $6^{\lfloor k/4\rfloor}$. Any final interior segment must therefore start late. The [late bound](../../classification/lean/Classification/Six/Signed/WordBound.lean) gives the required estimate. In both cases $y_N\ge-1$ follows from the last clock cost.

## The smaller copy and induction

On the remaining block $t=N-i$ the interior coefficient is $1-d$. The [tail bound](../../classification/lean/Classification/Six/Signed/Tail.lean) gives $y_t\ge T-W(5k-1)$ for $t<N$. Together with the upper bound this places $z=y-T$ within $W(5k-1)$. On $t=d6^{k-1}+u$, $1\le u\le U(5k-1)$, the [translated rule](../../classification/lean/Classification/Six/Signed/Copy.lean) is exactly the signed recurrence at $(5k-1,0)$ with the same phase. By hypothesis the outputs agree when $u=0$. Determinism gives agreement all the way to clock zero.

Since $1294=5\cdot259-1$, the first descent gives $S(5k-1,0)$ at $k=(6^{259}-1)/5$. The second descent propagates this property to $6^k$ and also gives $S(5\cdot6^k+55,1)$. These indices are unbounded. This proves [the required synchronization](../../classification/lean/Classification/Six/Signed/Scales.lean) and hence the base-six theorem.
