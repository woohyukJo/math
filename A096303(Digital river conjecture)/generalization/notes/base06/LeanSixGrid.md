# The third base-six window in eight steps

Write $s=s_6$, $P=6^h$, $h\ge88$. On a nonnegative segment with initial height $x$ at an arbitrary clock $i$, assume
$$
 x_{t+1}+s(t)\le x_t+s(x_t)+3,\qquad
 x_t-t+2\equiv 2^t p\bmod5,\qquad p\in\{2,3\}.
$$
If $x\le6^{h-18}$ and $9j\le2P+9$, then $x_j<P$.
Thus no input clock through $2P/9$ can produce a hit. The [formal statement](../../classification/lean/Classification/Six/Windows.lean) combines this result with the [first](LeanSixCells.md) and [second](LeanSixOne.md) exclusions. The entry bound includes $x\le20h$ for every $h\ge88$.

The key is to spend the available clock weight up to an intermediate height. Once the clock has enough nonzero digits, an excess over that height can grow only by a small amount. The next step can then start from this height at a later clock. Applying the cost bound only once from the original start loses those intervening waits.

## One step

Set $k=h-8$, $B(X)=X6^{k+4}$, $C(T)=T6^{k+3}$, $e=6^{k-10}$ and $L=6^{k-9}$. The assertion at $(X,T)$ bounds the entry and every output through $C(T)$ by $B(X)+e$. The assertion at $(0,0)$ follows from the entry condition.

For the step from $(X,T)$ to $(Y,U)$ choose a cut $Z$ with $X<Y$ and $T\le Z\le U$. First exclude a hit of $B(Y)$ through $C(Z)+L$. If the path starts before $C(T)$, split it there. Otherwise use its entry. For outputs before the split the earlier assertion suffices. The [clock comparison](../../classification/lean/Classification/Six/Grid/Clock.lean) uses the good cells with indices in
$$
 [X6^k+6^{k-12},\,Y6^k).
$$
The first of these starts strictly above $B(X)+L$.

Write $D=5^5$, $S=\sum_{v=0}^5 4^v5^{5-v}$ and $W(a,b)=\sum_{a\le t<b}4^{s(t)}5^{25-s(t)}$. The [cell weight estimate](../../classification/lean/Classification/Six/Cell/Weight.lean) gives good weight at least $0.994 S^kD^3 W(X,Y)$ on this interval. The available clock weight is at most $(W(T,Z)S^{12}+D^{17})S^{k-9}$. Substituting in the passage inequality at coefficient three, the following strict inequality suffices.
$$
 10004\cdot4\big(W(T,Z)S^{12}+D^{17}\big)
 < 407\cdot994\cdot5\, S^9D^3 W(X,Y).
$$

If $Z<U$, require also
$$
 s(Z)\ge s(Y)+1,\qquad s(v)\ge s(Y)+2\quad(Z<v<U).
$$
After $C(Z)+L$, split the clock into words of length $L$. For the words whose leading prefix is still $Z$, at least one of the next twelve digits is nonzero. Every resulting word prefix $q$ therefore satisfies $s(q)\ge s(Y)+2$. Above $B(Y)$ the coefficient becomes $3+s(Y)-s(q)\le1$. The [subcritical estimate](../../classification/lean/Classification/Six/Grid/Wait.lean) applies in label 2. It also applies to fresh entries from below since their excess is at most $5(k+9)+3$. It bounds the excess by $e$ until $C(U)$. This completes [one step](../../classification/lean/Classification/Six/Grid/Move.lean).

## The certificate

The last column is the right side of the strict inequality divided by its left side. The rounded column is for orientation. The [Lean proof](../../classification/lean/Classification/Six/Grid/Route.lean) and the [independent script](verify_six_grid.py) compare integers.

| $X$ | $T$ | $Y$ | $Z$ | $U$ | Ratio |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 156 | 157 | 162 | 1.000568 |
| 156 | 162 | 186 | 192 | 216 | 1.006682 |
| 186 | 216 | 216 | 222 | 252 | 1.108889 |
| 216 | 252 | 432 | 475 | 648 | 1.003664 |
| 432 | 648 | 468 | 690 | 864 | 1.034111 |
| 468 | 864 | 504 | 906 | 1080 | 1.034111 |
| 504 | 1080 | 540 | 1122 | 1296 | 1.034111 |
| 540 | 1296 | 1262 | 1729 | 1729 | 1.000121 |

At the end $C(1729)=2P/9+6^{k+3}$ while $B(1262)+e<P$. This proves the third exclusion with explicit finite-scale hypotheses. Establishing that the two signed trajectories meet still requires the intervening lower bounds, resets and final merger in [SixMeeting](SixMeeting.md).
