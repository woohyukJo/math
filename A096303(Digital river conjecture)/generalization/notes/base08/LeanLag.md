# The octal cycle (1,2,4) is a single meeting class

**Theorem.** Fix a nonnegative integer $e$ and put $T_e(x)=x+s_8(x)+e$. For $x,y\ge0$ with $x+e,y+e>0$, if $(x+e)\bmod7\in\{1,2,4\}$, then
$$
 (\exists i,j\ge0,\ T_e^i(x)=T_e^j(y))
 \quad\Longleftrightarrow\quad
 (y+e)\bmod7\in\{1,2,4\}.
$$
This is the unconditional Lean theorem [Classification.octalOneIff](../../classification/lean/Classification/OctalOne.lean). The other nonzero cycle $(3,6,5)$ is outside its hypothesis.

Necessity follows by doubling modulo seven. For sufficiency we prove the last hypothesis on this label in [LeanTiming](LeanTiming.md). The [four-block construction](LeanOctal.md) then gives one point reached by both starts. The proof below explains the changes to [EightLag](EightLag.md) used in the formalization.

## The lag estimate

Write $s=s_8$ and $T=8^m$. Consider a nonnegative path starting at clock $i\le T$ with
$$
 x_{t+1}+s(t)=x_t+s(x_t)+4,\qquad t-3-x_t\bmod7\in\{1,2,4\}.
$$
For each multiple $C$ of 64 from zero to $T$, require $x_t<8C$ at every present clock $t\le\min(C+2,T)$. The condition at zero simply excludes starts by time two. For every $m\ge3$, if $x_i\le7m+19$, then $x_T\le7T$.

First prove a version with starting allowance 1024. At $m=3$ the [backward certificate](../../classification/lean/Classification/Lag/Base.lean) begins with the admissible terminal heights in $[3585,4096)$. At a preceding clock $t$ take the inverse image under the exact rule and discard heights at least $512\lfloor(t+61)/64\rfloor$. The set becomes empty by clock 297 and every nonempty set has minimum above 1024. The [forward check](verify_lag_base.py) finds a maximum terminal height of 3189.

For the induction from $m$ to $m+1$ use the following **endpoint estimate**. Put $D=8^m$. For coefficient three at any starting clock in $[0,7D]$, a start at most $7D$ gives height at most $56D$ at clock $7D$ on this label. Indeed, to use this estimate, cut the coefficient-four path at $D$. The earlier part is bounded by the induction hypothesis. A later start already fits $7D$. Subtracting $D$ from the clock gives coefficient three until $8D$, as required. See [Lag.next](../../classification/lean/Classification/Lag/Power.lean).

## Establishing the endpoint estimate

* For $m=3$ a scalar upper calculation covers 3584 steps. For $m=4$ a calculation through clock 8192 gives at most 65600. Then 40 copies of a 512-step estimate suffice. Each copy shifts the position origin by eight times the clock shift, preserving the coefficient. See [the small cases](../../classification/lean/Classification/Lag/Small.lean).
* For $m=5,6$ use spatial units of 4096 and clock units of 64. We retain the price already owed at an interior starting position. This permits much shorter [lists of cuts](../../classification/lean/Classification/Lag/Jumps.lean).
* For $7\le m\le69$ use a common [17-step list](../../classification/lean/Classification/Lag/Route.lean).
* For $m\ge70$ the [18-step bound](../../classification/lean/Classification/OctalLagPeak.lean) gives the stronger peak estimate $28D$.

### Orders five and six

Use the integer weights $w_h(x)=5^{s(x)}6^{7h-s(x)}$ and write $W_h[a,b)$ for their sum on an interval. At clock $64T$ suppose the height is at most $4096X+H$, where $H<4096$. Later fresh starts are at most $4096X$. The [prepayment lemma](../../classification/lean/Classification/Lag/Prepay.lean) allows a credit of $f(H)w_7(X)$ at the initial cell, using the fee schedule of [LeanCell](LeanCell.md). Every cell index below 4096 is good. Thus
$$
 10020 W_7[64T,64Z)+f(H)w_7(X)<10^6 W_7[X,Y)
$$
keeps the height below $4096Y$ at clock $64Z$ whenever present.

To continue to $64U$, track excess above $4096Y$. For each clock word $t=Z,\ldots,U-1$ the effective coefficient is $3+s(Y)-s(t)$. At its first clock use the preceding bound on the excess, initially 64. Inside the word, new entries from below are at most 64. The [word calculation](../../classification/lean/Classification/Lag/Word.lean) takes the upper envelope on the required residue and retains a floor of 64. Its three phase bounds yield the next allowance. The [dictionary](../../classification/lean/Classification/Lag/Dictionary.lean) stores 142 distinct transitions for 7256 word applications. The proof verifies the input and coefficient at each lookup. The two paths have 13 and 16 jumps respectively. See [the assembly](../../classification/lean/Classification/Lag/Bridge.lean).

### The common route

Let $k=m-5$. Each position unit now has length $8^{k+4}$ and each clock unit length $8^{k+2}$. We propagate a bound at the endpoint of each clock interval. After a jump from position index $X$ to $Y$, the clock passes from $T$ to $Z$ by the price argument. For every remaining clock prefix $Z\le q<U$ we check $s(q)\ge s(Y)+2$. This makes the coefficient on the excess at most one. The [return estimate](../../classification/lean/Classification/Lag/Wait.lean) restores an allowance of 140 for $k\le14$ and 512 thereafter. The allowance fits inside the first cell at the next cut.

For $k=2$ charge the exact weight after discarding that first cell. The digit bound for a [five-digit cell index](../../classification/lean/Classification/Lag/Numeric.lean) shows all these cells are good. For $3\le k\le64$ divide into groups of 512 cells and omit the first cell of each group. The others are good. With $\Lambda=\sum_{j=0}^7(5/6)^j$ this retains $1-\Lambda^{-3}>0.989$ of the weight. The [mass argument](../../classification/lean/Classification/Lag/Mass.lean) gives the same lower bound on a union of groups. The kernel checks both price tests at every cut, starting at $(56,0)$ and finishing at $(440,3584)$. The final height is at most $55D+512\le56D$.

[The independent calculation](verify_lag_routes.py) checks the small cases, regenerates both prepaid routes and the dictionary, and checks the two price inequalities and digit constraints of the common route.

## Removing the constant starting allowance

The uniform bound already suffices through $m=101$. For larger orders write $m=n+2$, $U=8^n$, $C=8U$. Assume the lag estimate at order $n$. The [prefix argument](../../classification/lean/Classification/Lag/Prefix.lean) gives $x_C\le63U$ if present. Indeed, in the last $U$ clocks before $C$, consider the final excess above $56U$. At clock $7U$ the exclusion forbids reaching this threshold. Each later crossing starts the excess at most at $7n+19$. Subtract $7U$ from time and $56U$ from position. The two digit shifts agree and the aligned exclusions are inherited. The induction hypothesis bounds the excess by $7U$.

After $C$ remove $C$ from the clock. From height at most $63U$ the coefficient-three path cannot reach $64U$ before local clock $8^{\lfloor n/2\rfloor+22}$, by the bound $7(n+2)+3$ on each increment below that level. A later initial entry also fits the starting bound. Above $64U$ the [delayed excess](../../classification/lean/Classification/Lag/Delayed.lean) has coefficient at most four and starts at most at $7(n+2)+4$. For each successive power $A$ from $8^{\lfloor n/2\rfloor+22}$ through $C$, remove $A$ from clocks $[A,8A)$. The coefficient-three estimate from $7A$ gives a peak below $28A$, within the next allowance $7(8A)$. At the last scale stop at $7C$. The resulting height is below $8C+28C<7(8C)$. This proves the [inductive step](../../classification/lean/Classification/Lag/Induction.lean).

The [integrated proof](../../classification/lean/Classification/OctalOne.lean) now discharges the lag hypothesis, the gap at $2Q$, the two entry bounds and the four passages for this label. The full octal classification still needs the two conditions for $(3,6,5)$ in [LeanSides](LeanSides.md).
