# A direct terminal merger for all six decimal units

Let $s=s_{10}$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. A unit start means $3\nmid x+e$. Meeting permits independent iteration counts.

**Local theorem.** For each nonnegative integer drift $e$ and each $n_0$ there exist $a>n_0$ and a point $z$ such that every unit start in $[a,a+370)$ visits $z$. In the intervals constructed below there are 246 such starts, 41 of each unit phase. The [Lean statement](../../classification/lean/Classification/Decimal/Interval.lean) asserts the common visit for all eligible starts in the interval. The [independent calculation](verify_decimal_borrows.py) gives the counts.

The same merger works whenever an earlier trajectory reaches one of the six marks of [DecimalPassage](DecimalPassage.md). This is the local part of the classification. Proving that the three preceding transfers take every unit trajectory to a mark, and proving the separate statement for residues 3 and 6, remain necessary in the [formal reduction](../../classification/lean/Classification/Decimal/Blocks.lean).

## Three borrows and a common speed after the carry

Write $P=10^h$ and $D=P-9h-2$. The six marks are $(P-t)P-1-w$ in a block of width $P^2$. With $m$ full rows left and nonnegative offset $y<P$, the next offset is
$$
 y'=y+s(y)-2-s(m-1).
$$
The step from the mark gives $m=t-1$ and $y=9h-3-w-s(w)-s(t)$. These are the ordinary [terminal identities](../../classification/lean/Classification/Terminal.lean).

The two-borrow argument in [DecimalTerminal](DecimalTerminal.md) uses a separate construction of a drift that merges a large interval. Here a third borrow allows the six trajectories to agree after a bounded number of additional steps. The choice is guided by the following constraint. If the large coordinate grows by one per step before the carry and by three afterwards, the remaining times $u$ at which this rule starts must all be congruent modulo three. The required corrections must also bring the phases together modulo nine.

For $\ell\ge\max(5,e)$ set
$$
 W=9\cdot10^\ell,\quad d=2W-45,\quad C=10^{10^\ell-1}-1.
$$
Thus $s(C)=W-9$. Choose the following integer exponents, in the order displayed.
$$
 9n=C10^{\ell+5}+378,\quad 9b=4\cdot10^n+68,\quad
 9a=2\cdot10^b+160,\quad 9h=10^a+206 .
$$
The multiples of nine follow from $10\equiv1\bmod9$. The [placement proof](../../classification/lean/Classification/Decimal/Placement.lean) gives separated digit fields and the physical drift change from $D$ to $d$. In particular $d>e$ and $d+9\tau+9h+2=P+1$ for a positive integer $\tau$. The general carry construction then gives a prefix $M$ with $s(M)+e=D$ and $s(M+1)+e=d$.

Let
$$
 X=10^a,\qquad Y=X+2\cdot10^b,\qquad
 Z=Y+4\cdot10^n,\qquad A=Z+C10^{\ell+5}.
$$
Write $y$ as a reference position plus a residual $z$, starting with reference $X$ and $z=206-3-w-s(w)-s(t)$. With references $X,Y,Z$ respectively let the weights be $c=1,3,7$. At a nonnegative residual the update is
$$
 z'=z+s(z)+c-2-s(m-1).
$$
At a negative residual the next update also moves the reference to $Y,Z,A$ respectively. By complementing the lower digits we get
$$
 z'=z+K+c-3-s(-1-z)-s(m-1),\qquad K=160,68,378
$$
in that order. The clock $m$ decreases by one in either case. The [prefix identities](../../classification/lean/Classification/Decimal/Prefix.lean) and the [change of reference](../../classification/lean/Classification/Decimal/Transition.lean) are valid uniformly in $\ell$.

The following pairs are the clock and the residual immediately before the three borrow steps. The last two columns give the number of remaining steps $u$ after the third borrow and the number $k$ of steps after the physical carry.

| $(t,w)$ | $X$ | $Y$ | $Z$ | $u$ | $k$ |
|---|---|---|---|---:|---:|
| $(672,0)$ | $(641,-4)$ | $(588,-16)$ | $(582,-8)$ | 581 | 326 |
| $(742,3)$ | $(692,-7)$ | $(675,-1)$ | $(663,-8)$ | 662 | 299 |
| $(744,10)$ | $(694,-5)$ | $(679,-3)$ | $(669,-5)$ | 668 | 297 |
| $(746,16)$ | $(713,-1)$ | $(686,-17)$ | $(678,-14)$ | 677 | 294 |
| $(747,3)$ | $(697,-13)$ | $(679,-15)$ | $(675,-2)$ | 674 | 295 |
| $(762,6)$ | $(738,-5)$ | $(689,-6)$ | $(684,-2)$ | 683 | 292 |

## Exact agreement

At reference $A$ use $y=A+iW+z$, starting with $i=0$. The residual immediately after the third borrow is, in table order, $353,353,353,344,362,362$. As $s(A)=W-2$, the [separated digit calculation](../../classification/lean/Classification/Decimal/Digits.lean) gives
$$
 s(y)=W-2+s(9i)+s(z).
$$
Each remaining ordinary step increases $i$ by one and replaces $z$ by $F(z)+s(9i)-4-s(m-1)$. After the carry, the map with drift $d$ increases $i$ by three and replaces $z$ by $F(z)+s(9i)-47$.

The six values of $u$ are congruent modulo three. The choice
$$
 k=292+(683-u)/3
$$
therefore gives $i=u+3k=1559$ for every row. The first $(683-u)/3$ steps align the large coordinates. The final 292 steps make all six residuals equal to 8893. The [kernel calculation](../../classification/lean/Classification/Decimal/Check.lean) checks the steps, their domains and the required equalities. [Scale.afterSpec and Scale.beforeSpec](../../classification/lean/Classification/Decimal/Finish.lean) turn these identities into physical steps. Thus the common point is
$$
 (M+1)P^2+A+1559W+8893 .
$$

## Reaching the marks in a local interval

Put $I=P-10000$. Start at
$$
 MP^2+IP+9999-q,\qquad -325\le q\le44.
$$
These are consecutive integers in reverse order. Their shifted residues modulo nine are $-q-1$. On the local clock $j$ starting at zero, write the distance from the row end as $I+v$, initially $v=q$. The [local update](../../classification/lean/Classification/Decimal/Local.lean) is
$$
 v'=v+2-s(j)+
 \begin{cases}
 s(v),&v\ge0,\\
 35-s(-1-v),&v<0 .
 \end{cases}
$$
At $v=10000+w$ and $j=10000-t$ the position is the mark $(P-t)P-1-w$ in the block. For the 246 eligible inputs the [finite verification](../../classification/lean/Classification/Decimal/WindowCheck.lean) leaves 33, 19, 6 and 6 distinct heights at clocks 32, 256, 1000 and 5000. All reach one of the six marks. The [window theorem](../../classification/lean/Classification/Decimal/Window.lean) applies also to any earlier unit trajectory that reaches a point of this interval. Choosing $\ell$ arbitrarily large proves the local theorem.

Run `python -B verify_decimal_borrows.py` in this directory to reproduce the window, the three changes of origin and the six final coordinates. The last part uses the actual low field at $\ell=5$. Lean proves the digit separation and the result for every admitted scale.
