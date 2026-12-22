# The octal split at the first eighth

Write $P=8^h$, $Q=P/8$, $R=Q/8$, $L=R/8$. In the coefficient-four block on physical label $(3,6,5)$, every signed state at $Q$ satisfies
$$
 w_Q\le5L+8^{h-17}\quad\text{or}\quad R\le w_Q+14h
$$
for all sufficiently large $h$. The [Lean theorem](../../classification/lean/Classification/Third/Split.lean) proves this for the prescribed block entries. Only the last interval $[7R,Q]$ of the first eighth is needed. This shortens the five-interval argument in [EightCycle](EightCycle.md).

## A lag bound at coefficient one

Use $s=s_8$. On an exact nonnegative path
$$
 x_{t+1}+s(t)=x_t+s(x_t)+1,\qquad x_t-t\bmod7\in\{1,2,4\},
$$
say that the path avoids early hits through $T$ if $x_t<C$ whenever $t\le C\le T$ and $64\mid C$. We include $C=0$. For $n\ge5$, a path ending at $T=8^n$ with starting height at most $7n$ and avoiding early hits satisfies $2x_T\le T$. For $n\ge21$ the starting allowance can be increased to $7n+26$.

First allow starting heights at most 140. At clock 512 start with the admissible heights above 140 and below 512. Take inverse images under the exact rule, discarding all heights at least $64\lceil t/64\rceil$ at clock $t$. The [backward certificate](../../classification/lean/Classification/Third/Base.lean) has 219 nonempty rows, each with minimum above 140. A forward calculation over all eligible entries gives maximum endpoint 138. From 512 through 4096, removing 512 from the clock leaves coefficient zero. A [scalar bound](../../classification/lean/Classification/Third/Tail.lean) on the three phases returns at most 140. The [independent calculation](verify_third_base.py) gives upper endpoints 117, 114 and 115. Every later block of length 4096 has a nonzero clock prefix, so [the coefficient-zero bound](../../classification/lean/Classification/Third/Small.lean) applies again. A start after a cut is covered directly by its entry bound.

For larger starting heights put $n=m+2$ with $m\ge19$, $Z=8^m$ and $Y=8Z$. If present at $Y$, the path has height at most $Y-Z/2$. Indeed, consider the last excursion above $7Z$ ending at $Y$. At $7Z$ the early hit is forbidden. A crossing from below contributes excess at most $7m$ since the clock prefix contributes seven and a position below $7Z$ has digit sum at most $6+7m$. Removing $7Z$ from both time and position preserves the rule and all the exclusions. The [translated path](../../classification/lean/Classification/Third/Prefix.lean) therefore admits the induction hypothesis at order $m$. If the path starts after $Y$, its original height already fits the bound.

Choose $p=3$ through $m=60$ and $p=\lfloor m/8\rfloor$ thereafter. The [length inequalities](../../classification/lean/Classification/Third/Length.lean) give
$$
 7(m+2)+4\le8^p,\qquad 2(7(m+2)+4)8^{2p+10}<Z.
$$
Consequently the path cannot recover the gap $Z/2$ in the next $8^{2p+10}$ steps. The remaining clock blocks of this length have prefix weight at least two. Above $Y$ the position prefix adds one, leaving effective coefficient at most zero. The [return estimate](../../classification/lean/Classification/Third/Floor.lean) gives endpoint at most $Y+8^p$. This proves the [lag bound](../../classification/lean/Classification/Third/Lag.lean) by induction in steps of two.

## The last interval alone

If $w_Q$ is nonnegative, trace its last uninterrupted nonnegative portion backwards as far as $7R$. Either it starts at $7R$ with arbitrary height or it starts later at a reset or a sign change with height at most $7h+4$. Once it attains $R$, [retention](../../classification/lean/Classification/Third/Retain.lean) gives the large alternative. Below the threshold the complementary deficit evolves with reverse coefficient three.

Suppose the path avoids $R$. On the first $L$ clocks of this interval replace the clock origin $7R$ by $4L$, leaving all positions unchanged. The prefix weights differ by three. The resulting coefficient is one and this change of clock stays valid through local time $4L$. A hit of any aligned $C\le5L$ by its corresponding clock would force attainment of $R$ by clock $R$ in the new coordinates, using the aligned lower comparison. Transferring back contradicts the hypothesis. In particular a state at the old left endpoint must be below $4L$. This is why the earlier intervals can be omitted. See [the clock change](../../classification/lean/Classification/Third/Start.lean).

Subtract $4L$ in both coordinates on the last excess. The initial allowance $7h+5=7(h-3)+26$ fits the lag bound. At $7R+L$ the height is at most $5L-L/2$. The same delayed return argument now applies at position $5L$ with $m=h-4$. A gap of just $8^m/2$ suffices. The clock prefix on the remaining blocks has weight at least nine and the position prefix has weight five. The [final bound](../../classification/lean/Classification/Third/Last.lean) is $5L+8^p\le5L+8^{h-17}$. A later start again fits the gap.

Together with [the first nonzero cycle](LeanLag.md), the only remaining hypothesis in [Third.classification](../../classification/lean/Classification/Third/Split.lean) is an eventual delay at coefficient three. From height at most $5L+8^{h-17}$, a tagged nonnegative path must stay below $P$ through clock $2Q+8^{h-8}$. The [hand argument](EightWindow.md) is the starting point for this last step.
