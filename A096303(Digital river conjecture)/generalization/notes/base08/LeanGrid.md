# Finite time bounds for the second octal block

We replace the limiting-record arguments for the power bound in [EightWindow](EightWindow.md), Section 3, and the delay in [EightFourth](EightFourth.md), Section 3, by finite lists of inequalities.

Let $a=1,2$, $P=8^h$, $h\ge72$, $Q=P/8$, $R=P/64$. Use $s=s_8$ and any nonnegative comparison $v_{i+1}+s(i)\le v_i+s(v_i)+a+1$ with exact doubling of the physical phase $i-v_i-a$ modulo 7. The physical label is $(3,6,5)$ for $a=1$ or $(1,2,4)$ for $a=2$. Entry may be at any nonnegative clock.

| Initial height | Through clock | Upper bound on height |
|---|---:|---:|
| $8^{h-17}$ or less | $P$ | $P+8^{h-17}$ |
| $7R+8^{h-17}$ or less | $Q+8^{h-5}$ | strictly below $P$ |

[OctalGridBounds](../../classification/lean/Classification/OctalGridBounds.lean) also gives the first bound over seven consecutive words, with only one copy of the error term.

## Interval prices

Use the cells of [LeanCell](LeanCell.md). Put $D=6^7$, $S=\sum_{j=0}^7 5^j6^{7-j}$, $F(t)=\sum_{j<t}D^5(5/6)^{s(j)}$, $k=h-8$, $B=8^{k+4}$, $C=8^{k+3}$ and $\epsilon=8^{k-9}$. A pair $(X,T)$ means the initial value and every height through clock $TC$ are at most $XB+\epsilon$.

Given $(X,T)$, charge the [interval of cells](../../classification/lean/Classification/OctalInterval.lean) from $X8^k+8^{k-12}$ inclusive to $Y8^k$ exclusive. For every prefix from $X$ to $Y-1$ discard its first $8^{k-12}$ suffixes. Goodness of each remaining suffix persists after adjoining the prefix because the gap to an older copy exceeds the digit sum of any earlier input. At least $99/100$ of the suffix weight was good and at most $(D/S)^{12}$ is discarded. Thus at least $989/1000$ remains. See the [prefix formulas](../../classification/lean/Classification/OctalGridWeight.lean) and [mass estimate](../../classification/lean/Classification/OctalGridMass.lean).

To exclude a hit of $YB$ through $ZC+\epsilon$ compare this charge with the clock weight from $TC$ to $ZC+\epsilon$. Cancelling $S^{k-9}$ gives the [sufficient condition](../../classification/lean/Classification/OctalGridClock.lean)
$$
 10020\big((F(Z)-F(T))S^{12}+D^{17}\big)
 <989000 S^9 D^3\big(F(Y)-F(X)\big).
$$

## Extending the clock

An arrow to $(Y,U)$ uses $T\le Z\le U$. If $Z=U$ the price suffices. Otherwise require $s(Z)\ge s(Y)+1$ and $s(t)\ge s(Y)+2$ for $Z<t<U$. Between $ZC+\epsilon$ and $UC$ every aligned clock prefix at width $\epsilon$ has weight at least $s(Y)+2$. In the piece with high part $Z$, at least one of the twelve lower prefix digits is nonzero.

The excess above $YB$ has coefficient at most $a-1$. The [floor induction](LeanUpper.md) at $p=\lfloor(k-20)/2\rfloor$ covers crossing entries up to $8^p$ with peak at most $2\cdot8^{p+4}<\epsilon$. Each piece returns to that entry allowance. The [step theorem](../../classification/lean/Classification/OctalGridStep.lean) thus gives $(Y,U)$ without accumulating errors.

The [kernel certificates](../../classification/lean/Classification/OctalGridRoute.lean) take 22 arrows from $(0,0)$ to $(4096,32768)$ and 12 from $(448,0)$ to $(4082,4097)$. The [independent script](verify_octal_grid.py) regenerates both routes with integers and checks every intervening clock prefix. The least relative price margins exceed $0.00605$ and $0.00597$ respectively.
