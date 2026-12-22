# First passage in the base-seven comparison

Let $s=s_7$, $P=7^h$ and $h\ge8$. Start at a nonnegative clock $i$ with $i\le x_i<7^{h-4}$. On the nonnegative comparison
$$
 x_{t+1}=x_t+s(x_t)+1-s(t),\qquad x_i-i\equiv(-1)^i p\bmod6,
$$
the [first passage theorem](../../classification/lean/Classification/Seven/Exact.lean) gives the following first output at or above $P$.

| $p$ | Output clock | Height |
|---:|---:|---:|
| 2 | $P-228$ | $P+4$ |
| 4 | $P-186$ | $P+8$ |

Every preceding input is nonnegative and strictly below $P$. The two clocks differ by 42, as required for the [terminal carry](SevenTerminal.md). This is a theorem about the comparison. The [complete base-seven meeting theorem](LeanSevenComplete.md) uses it in the terminal block.

## Lower bound

At either coefficient $c=1,2$, an input with $x_i+c\ge i+1$ and $x_i-i+c-1$ congruent to 2 or 4 reaches $E$ by clock $E$ whenever $49\mid E$ and $i\le E$. In particular the method allows targets with more than one nonzero digit. See [Seven.exit](../../classification/lean/Classification/Seven/Exit.lean).

To prove this, place the clock in its aligned block of 49. The [local calculation](../../classification/lean/Classification/Seven/Local.lean) reaches the upper boundary unless it has already been reached. When a level is reached ahead of its clock, the highest differing digit gives a separating multiple $C$ of order $m\ge2$. Before $C$, the deficit $C-1-x$ has reverse coefficient at most $-1$. Its [ceiling](../../classification/lean/Classification/Seven/After.lean) can be chosen as follows.

| $m$ | 2 | 3 | 4–10 | 11–12 | 13–16 | 17–60 | $\ge61$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ceiling | 13 | 27 | 85 | 175 | 285 | 407 | $49m$ |

The finite ceilings come from [periodic inequalities](../../classification/lean/Classification/Seven/Reverse.lean). For larger orders, put $7^r\le6m<7^{r+1}$ and use a [pivot](../../classification/lean/Classification/Seven/Long.lean) at $7^{r+1}$. This reduces the excess to a floor of $6(r+1)$. For $m\ge6$ the deficit at $C$ is recovered in at most ten steps. A second local calculation advances to the next aligned boundary. For $2\le m\le5$ a [signed calculation](../../classification/lean/Classification/Seven/Small.lean) handles the whole return directly. The clock strictly increases in the resulting induction.

## Excluding early passage

Use the [cell passage inequality](../../classification/lean/Classification/Seven/Cell/Passage.lean) with $D=8^6$, $S=\sum_{j=0}^6 7^j8^{6-j}$ and $w_r(x)=7^{s(x)}8^{6r-s(x)}$. The spatial cell width is 2401, the clock block length is 49 and the entry allowance is 48. Call a cell good if $z+s(z)\le2401A+s(A)+48$ for all $z<2401A$.

At clock $49J+u$ in cell $A$, use $b=35+c+s(A)-s(J)$ and $k=b+s(48-u)$. The local increment apart from the digit sum is $k-47$. A fresh entry has local output at most $1+k$. Within a block use the upper envelope of $z+s(z)$ restricted to the current residue modulo six. Between blocks group heights into bins of width 18. The [kernel checks](../../classification/lean/Classification/Seven/Cell/Certified.lean) use half-charges $\lfloor5000(7/8)^{50-k}\rfloor$ and certify an exit lower bound of 1215000. The [integer reconstruction](verify_seven_cells.py) obtains 1215106 before capping and matches all 2401 increments, 104 rates and 134 bin entries.

For $r=4+n\ge7$, entry height below $7^{r-3}$ and coefficient one, reaching $7^r$ by clock $50\cdot7^{r-3}$ would require
$$
 1215000\cdot8^2(0.994D^4 S^n-D^7 S^{n-3})
 \le 10004\cdot7^2\left(\sum_{t<350}w_4(t)\right) S^n .
$$
The lower bound omits the initial $7^{n-3}$ cells. The right side includes the charge for cells skipped in a single step. The [budget comparison](../../classification/lean/Classification/Seven/Cell/Budget.lean) gives the opposite strict inequality.

After this cut every remaining three-digit prefix has weight at least two. The excess over $7^r$ has coefficient at most zero on each remaining word of length $7^{r-3}$. The [peak and endpoint estimates](../../classification/lean/Classification/Seven/Delay.lean) bound the height by $2\cdot7^r-687$ throughout and by $7^r+6r$ at the end. The peak uses the coefficient-zero comparison. The endpoint follows by strict decrease near the last clock, using complementation.

## Approaching the last 686 clocks

For each $r=h-1,\ldots,7$ use the six words of length $7^r$ from $P-7^{r+1}$ through $P-7^r$. Subtract the origin of each word from the clock and the height. The preceding endpoint permits the next application. [Continue with words of length 343](../../classification/lean/Classification/Seven/Approach.lean) up to $I=P-686$. The local upper comparison with floor 54 has peak at most 401 and ends at most at 333. Thus earlier inputs stay below $P$, the level $I$ cannot be reached by $I-343$, and the input at $I$ is at most $I-10$.

The lower theorem gives attainment of $I$ by its own clock. A [reverse ceiling of 27](../../classification/lean/Classification/Seven/Hold.lean) then gives $x_I\ge I-28$. The only allowed deficits are $10,14,16,20,22,26,28$. The [last calculation](../../classification/lean/Classification/Seven/Last.lean) translates by $P-7^4$ and checks each path up to the first hit. [Separate integer checks](verify_seven_exit.py) reproduce the finite comparisons and final outputs.
