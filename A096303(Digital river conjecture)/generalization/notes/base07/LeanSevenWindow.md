# Delayed passage at coefficient three in base seven

Let $s=s_7$, $P=7^h$, $h\ge89$. On a nonnegative path starting at any clock $i$, suppose that
$$
 x_{t+1}+s(t)\le x_t+s(x_t)+3,\qquad
 x_t-t+2\equiv(-1)^t p\bmod6,\qquad p\in\{2,4\}.
$$
Then [Seven.Grid.window](../../classification/lean/Classification/Seven/Grid/Route.lean) gives
$$
 x_i\le 4P/343+P/7^{19},\qquad j\le 2P/7+P/7^5+1
 \quad\Longrightarrow\quad x_j<P .
$$
In particular a hit is impossible on any input clock through $2P/7+P/7^5$. This also applies to a path with restarts of the stated size by taking its final uninterrupted portion.

The hand argument in [SevenWindow](SevenWindow.md) uses last passage times in a limit and two translation rules. Here a finite sequence of 66 comparisons works directly at every permitted scale. This proves the delay used in blocks four and three. It does not by itself force passage from the larger inputs in block four.

## The comparison

Put $k=h-9$, $B(X)=X7^{k+4}$, $C(T)=T7^{k+3}$, $e=7^{k-10}$ and $L=7^{k-9}$. The assertion at $(X,T)$ says that the initial height and every output through clock $C(T)$ are at most $B(X)+e$. The starting pair is $(196,0)$ since $196/7^5=4/343$.

For a new pair $(Y,U)$ with $X<Y$ choose a cut $T\le Z\le U$. Set $D=8^6$, $S=\sum_{d=0}^6 7^d8^{6-d}$ and
$$
 W(a,b)=\sum_{a\le v<b}7^{s(v)}8^{36-s(v)} .
$$
The [clock comparison](../../classification/lean/Classification/Seven/Grid/Clock.lean) uses the strict test
$$
 10004\big(W(T,Z)S^{12}+D^{18}\big)
 <
 1215\cdot994\, S^9 D^3 W(X,Y).
$$

To see this, use the [cell calculation](LeanSevenExit.md) for coefficient three. The required good cell weight over indices $X7^k+7^{k-12}$ through $Y7^k-1$ is at least $0.994\,S^kD^3W(X,Y)$. The first retained cell starts strictly above $B(X)+L$. From $C(T)$ through $C(Z)+L$ the available clock weight is at most $(W(T,Z)S^{12}+D^{18})S^{k-9}$. Thus a hit of $B(Y)$ by this cut contradicts the test. A path starting after $C(T)$ uses only part of the same budget.

If $Z<U$, require
$$
 s(Z)\ge s(Y)+2,\qquad s(t)\ge s(Y)+3\quad(Z<t<U).
$$
For the clock words of length $L$ from $C(Z)+L$ to $C(U)$, every prefix $q$ then has $s(q)\ge s(Y)+3$. When its leading part is still $Z$, at least one of the next twelve digits is nonzero. Thus the translated coefficient $3+s(Y)-s(q)$ is nonpositive. The [waiting estimate](../../classification/lean/Classification/Seven/Grid/Wait.lean) bounds the excess by $e$ throughout. Together these two tests [propagate the assertion](../../classification/lean/Classification/Seven/Grid/Move.lean).

## Reproduction

The [route](../../classification/lean/Classification/Seven/Grid/Route.lean) lists each triple in the order $(Y,U,Z)$. The kernel verifies the price comparison and all required digit inequalities. A [separate integer check](verify_seven_grid.py) sums the weights directly and checks each intervening prefix. The smallest right-to-left ratio occurs at step 19 and is approximately 1.00009276.

The last pair is $(16230,33622)$. Since $33622=2\cdot7^5+8$ and $16230<7^5$, the clock bound covers the claimed last output while the height bound is strictly below $P$.

## Consequence at coefficient two

For $x_{t+1}+s(t)\le x_t+s(x_t)+2$ with $x_t-t+1$ in the same pair of residues, move every clock forward by one. Since $s(t+1)\le s(t)+1$, the shifted path satisfies the coefficient-three inequality. Its input residue is unchanged since $x_t-(t+1)+2=x_t-t+1$, and the two allowed normalized phases are interchanged. Under the same entry bound, the conclusion $x_j<P$ therefore holds for $j\le 2P/7+P/7^5$. This applies to the nonnegative portions following a small reset in the penultimate block.
