# Meeting classes in base eight

**Theorem.** Let $e\ge0$ be an integer and $T_e(x)=x+s_8(x)+e$. Take nonnegative starts $x,y$ with $x+e>0$ and $y+e>0$. Then
$$
 \exists i,j\ge0\quad T_e^i(x)=T_e^j(y)
 \quad\Longleftrightarrow\quad
 y+e\equiv x+e,\ 2(x+e)\ \text{or}\ 4(x+e)\pmod 7 .
$$
In particular $R_8(e)=3$. The condition includes zero starts when $e>0$. The two iteration counts can differ.

The [final Lean statements](../../classification/lean/Classification/OctalComplete.lean) include the doubling-orbit formulation, the residue label test and a proof that three pairwise disjoint positive representatives cover all permitted starts. The [audit](../../classification/lean/Audit.lean) restates the test using an arbitrary digit-sum function specified by appending one digit.

## Proof structure

Since $T_e(x)+e\equiv2(x+e)\pmod7$, different residue cycles cannot meet. The zero cycle is covered by the [general zero-cycle theorem](../../zero_cycle/AlignedZero.md). The cycle $(1,2,4)$ is treated in [LeanLag](LeanLag.md) and its prerequisites. For $(3,6,5)$ the [split at the first eighth](LeanSplit.md) leaves one delay inequality. We prove it here. The [two-cycle reduction](LeanSides.md), [terminal comparisons](LeanWindow.md) and [four physical passages](../all_bases/common/LeanBlocks.md) then give the result for any pair of starts. Both nonzero cycles use different choices of the block placement.

## The coefficient-three delay

Set $P=8^h$, $Q=P/8$, $L=P/512$ and $s=s_8$. For $h\ge88$ consider an exact nonnegative path starting at any clock $i$ with
$$
 x_i\le5L+8^{h-17},\qquad
 x_{t+1}+s(t)=x_t+s(x_t)+3,\qquad
 t-2-x_t\bmod7\in\{3,5,6\}.
$$
Every present height through clock $2Q+8^{h-8}$ is strictly below $P$. The stronger clock bound $2Q+8^{h-5}$ follows from the same calculation. The proof replaces the limiting last-passage argument of [EightWindow](EightWindow.md) by a finite grid.

### Local costs

We use the good cells of [LeanCell](LeanCell.md), of width 4096, and the two half-step charges of [LeanQuartic](LeanQuartic.md). Write $r=7/8$, $\Lambda=\sum_{d=0}^7r^d$ and $w(t)=r^{s(t)}$. A good cell with index $A$ costs $1490000w(A)$. Each step at time $t$ pays $5000w(t)$ for each of its endpoints. Good cells entirely skipped by a step cost in total at most $4w(t)$ extra by the [rate bounds](../../classification/lean/Classification/Cubic/Rate.lean).

Within a cell write the position as $4096A+z$ and the clock as $512J+u$. For $c=3+s(A)-s(J)$ and $v=c-s(u)$ the exact local step is
$$
 z'=z+s(z)+v.
$$
The half-price in cell units is rounded down to $\lfloor5000r^{3-v}\rfloor$. On entry from below the output local height is at most $56+v$. Coefficients $c<-27$ cannot increase a local height. A single step with $v\ge46$ already pays the full fee at one endpoint. This leaves $-27\le c\le66$ for the word calculation.

At a word boundary we retain a lower bound on the credit paid, indexed by one of 32 bins of width 128. The [checker](../../classification/lean/Classification/Cubic/Data.lean) first tries the upper envelope in the given residue class modulo seven. If it cannot certify the price, it checks each possible starting position in that slice, at most 19, following the exact recurrence. This distinction matters because taking an upper envelope anew at every step can join portions of different trajectories. The [accounting proof](../../classification/lean/Classification/Cubic/Account.lean) records which mode applies. The [passage inequality](../../classification/lean/Classification/Cubic/Passage.lean) uses equality of steps inside the cell.

For an aligned spatial interval, discarding the left allowance and the cells without the entry bound leaves at least $994/1000$ of the digit weight. The [mass induction](../../classification/lean/Classification/Cubic/Weight.lean) is uniform for the scales used here. Dividing the crossing price by the maximum step charge gives a normalized factor
$$
 \frac{1490000\cdot994}{10004\cdot1000\cdot\Lambda^3}>1.018.
$$

### The route

Let $k=h-8$. One position unit is $D=8^{k+4}=P/4096$, and one clock unit is $E=8^{k+3}=P/32768$. At a pair $(X,T)$ we bound all heights through time $TE$ by $XD$ plus an allowance. The initial pair is $(40,0)$ with allowance $8^{k-9}$. Subsequent pairs have allowance $8^{k-13}$.

There are two kinds of [moves](../../classification/lean/Classification/Cubic/Move.lean).

1. A price comparison on the next spatial interval excludes reaching $YD$ through clock $ZE+8^{k-9}$. The [integer budget](../../classification/lean/Classification/Cubic/Clock.lean) includes the extra clock allowance and discards the part of the first spatial cell group that might already have been traversed. To extend to $UE$ for $U>Z$, check $s(Z)\ge s(Y)+2$ and $s(t)\ge s(Y)+3$ for $Z<t<U$. The first clock prefix has a nonzero lower part after the extra allowance. The translated excess then has coefficient at most zero, so the [floor estimate](../../classification/lean/Classification/Cubic/Shift.lean) keeps it within the new allowance.
2. For a clock origin $VD$ with $8V\le T$ and $s(V)=s(X)+1$, remove $VD$ from time and $XD$ from position. The local upper comparison has coefficient two. The [one-power bound](LeanGrid.md) gives $(X+1,8(V+1))$ with the same allowance.

The [route](../../classification/lean/Classification/Cubic/Route.lean) consists of 38 price moves and 12 translations. It ends at $(3986,8193)$. Since $3986D+8^{k-13}<P$ and $8193E=2Q+8^{h-5}$, this suffices.

## Reproduction

Run the [independent verifier](verify_cubic.py) from the project with Python. It regenerates the 115 half-prices and all 32 credits by direct forward trajectories in the complementary phases. It reconstructs the route and checks it using integer sums of digit weights, with a minimum relative margin greater than $0.0043$ on the 38 strict price tests.

In the [integrated Lean project](../../classification/lean/HANDOFF.md) run `./check.ps1`. The [table proof](../../classification/lean/Classification/Cubic/Certified.lean) covers all 512 possible residual lengths and all 32 starting bins. The calculation is distributed over ten modules, each checking small groups sequentially to bound peak memory. The local certificate uses kernel reduction. The Python verifier is independent of the Lean build.
