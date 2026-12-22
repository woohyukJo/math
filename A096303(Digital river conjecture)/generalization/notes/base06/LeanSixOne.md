# The coefficient-three window for phase one

Let $P=6^h$ with $h\ge10$. Use $s=s_6$. Consider an exact nonnegative segment from height $x$ at clock $i$ to height $y$ at clock $j$ with
$$
 x_{t+1}+s(t)=x_t+s(x_t)+3,\qquad x_i-i+2\equiv 2^i\bmod 5.
$$
Then
$$
 x<6^{h-6},\qquad j\le P/6+P/6^6
 \quad\Longrightarrow\quad y<P.
$$
This is [One.window](../../classification/lean/Classification/Six/One/Window.lean). The conclusion covers the input clocks of case II in [SixWindows](SixWindows.md) since $P/6^7+1\le P/6^6$. In particular it applies to the entry 9 at local clock zero. It also allows new nonnegative segments if their entries satisfy the same size and phase conditions.

## Why use exact steps?

The [two-phase proof](LeanSixCells.md) replaces $x+s(x)$ by a residue-class upper envelope and groups nearby heights at every clock boundary. For phase one we keep each of the 1296 heights and propagate the exact value through each 36-step word. This makes the price of a step depend on its clock and the endpoint of a run depend on its actual starting height. Within a word, switching to a lower path with a larger subsequent digit sum is excluded.

Use the same cells, $D,S$, good-cell condition, biased indices $b,k$ and half-charges as in that proof. If $n$ steps remain in a clock word, the Lean residue is $-2^{36-n}\bmod5$, with the four possible values $4,2,1,3$ in order of $n\bmod4$. The [phase lemma](../../classification/lean/Classification/Six/One/Route.lean) proves its propagation for every exact path. The absolute position and clock prefixes cancel in the local residue test.

## Computing and certifying the lower bound

Write $c=b-35$ for the effective local coefficient and $u$ for the input clock modulo 36. Put $v=c-s(u)$. An entry from below has local output $z$ satisfying
$$
 0\le z\le40+v,\qquad z-u+c-2\equiv2^{u+1}\bmod5 .
$$
At the beginning of a full word the local input satisfies $z+c-1\equiv1\bmod5$. In either case advance by the exact rule until the word ends, the path becomes negative, or the cell is crossed.

The [reconstruction](verify_six_one.py) first assigns zero cost at height four and processes all eligible entries. It then runs the full words in increasing order of starting height, using the minimum recorded cost at that height or higher. The final schedule takes suffix minima capped at 405300. The computed exit cost before capping is 405391.

The proof uses the [packed schedule](../../classification/lean/Classification/Six/One/Data.lean) only through [kernel-checked inequalities](../../classification/lean/Classification/Six/One/Certified.lean). Every admissible entry and every full word either pays the next scheduled cost, pays the exit lower bound, or leaves the nonnegative range. The [one-step argument](../../classification/lean/Classification/Six/One/Step.lean) uses equality on each interior step. Entirely skipped cells use the previous bound of 407000, which also covers 405300.

## The clock budget

Put $n=h-10$. For a traversal from below $6^{h-6}$ to $P$ or higher the [passage inequality](../../classification/lean/Classification/Six/One/Passage.lean) applies to cells from $6^n$ through $6^{6+n}-1$. Their good weight is at least
$$
 (994D^4S^6/1000-D^{10})S^n .
$$
The available clock weight is at most $(DS^5+D^6)S^{4+n}$. The [last comparison](../../classification/lean/Classification/Six/One/Budget.lean) is
$$
 1000\cdot10004\cdot4(DS^5+D^6)S^4
 <
 405300\cdot5(994D^4S^6-1000D^{10}).
$$
It contradicts the passage inequality. This calculation proves a finite-scale exclusion for every eligible segment. Case III concerns a different phase and a later clock.
