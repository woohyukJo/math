# Arbitrarily long intervals of decimal unit starts with a common visit

For $T_e(x)=x+s_{10}(x)+e$, let $e\ge0$ be fixed. The following result strengthens the [370-point theorem](LeanDecimalTerminal.md).

**Theorem.** For every natural number $n$ there exist $a>n$ and a point $z$ with $9\mid a+e$ such that
$$
 0\le t\le n,\quad 3\nmid t
 \quad\Longrightarrow\quad
 T_e^k(a+t)=z\quad\text{for some }k\ge0.
$$
All eligible starts in the interval visit the same point, with independent iteration counts. This is [Classification.Decimal.longIntervals](../../classification/lean/Classification/Decimal/Bands.lean). The location depends on $n$. An earlier orbit is not known to enter one of these intervals just because the lengths are unbounded.

## The two entry intervals

Use a placement of [LeanDecimalTerminal](LeanDecimalTerminal.md) and put $P=10^h$. The stronger theorem **bands** identifies a left endpoint $b$ with $b+e\equiv8\bmod9$. All starts $b+u$ with $3\nmid b+u+e$ and
$$
 0\le u\le P+9h,\qquad 8u\le81h\quad\text{or}\quad P\le u+10^{h-4}
$$
visit a common point, where the first bound on $u$ applies to both alternatives. The parameter $h$ can be arbitrarily large. Taking $a=b+1$ and $h\ge n+1$ proves the theorem.

The preparation and [aligned lower bound](LeanDecimalAscent.md) reduce the proof to an upper estimate. With $s=s_{10}$, consider nonnegative paths
$$
 x_{j+1}+s(j)\le x_j+s(x_j)+c
$$
whose residue $j+1-x_j-c$ doubles modulo nine and stays prime to three. This [path definition](../../classification/lean/Classification/Decimal/Track.lean) accommodates the inequalities obtained by removing a common prefix. For the last block, $c=2$, the starting clock is at most two and the starting height at most $10^{h-4}$. We prove that all heights through $I=P-10000$ are below $P$, with endpoint at most $I$. These bounds meet the hypotheses of the earlier reduction.

## One finite price calculation

Let $r=7/8$, $\Lambda=\sum_{j=0}^9r^j$ and $w(t)=r^{s(t)}$. Charge cells of width $B=10000$. A cell with index $A$ is good if
$$
 v+s(v)\le BA+s(A)+72\qquad(0\le v<BA).
$$
The [passage inequality](../../classification/lean/Classification/Decimal/Cell/Passage.lean) charges each completely traversed good cell $2108000\,w(A)$. The total budget over clocks $i$ through $j-1$ is
$$
 10004\,r^{5-c}\sum_{t=i}^{j-1}w(t),\qquad c\le5 .
$$
Every step pays 5000 times its scaled clock weight at each endpoint. The additional four cover skipped good cells by a geometric bound. Lean clears the common denominators in the [rate inequalities](../../classification/lean/Classification/Decimal/Cell/Rate.lean).

For clock $100J+t$ and position $BA+z$, put $b'=c+s(A)-s(J)$ and $v=b'-s(t)$. The new local height is at most $z+s(z)+v$. The half-price in cell units is rounded down to $\lfloor5000r^{5-v}\rfloor$. A single half-step pays the full fee for $v\ge51$. If $b'<-35$ the position cannot increase while it stays in the cell. A first entry from below has height at most $72+v$.

The [checker](../../classification/lean/Classification/Decimal/Cell/Data.lean) uses height bins of width 24. At each clock the envelope takes the largest value of $z+s(z)$ among heights at most the bound in the required residue class modulo nine. A complete word starts at the upper end of a bin rounded to that phase. A partial word starts immediately after the entering step. The [certificate](../../classification/lean/Classification/Decimal/Cell/Certified.lean) checks all 100 remaining lengths and the transitions between the 417 bins. The [accounting proof](../../classification/lean/Classification/Decimal/Cell/Account.lean) justifies combining bins with identical required credit.

The [weight induction](../../classification/lean/Classification/Decimal/Cell/Weight.lean) retains at least $999/1000$ of the total weight on a power interval of cell indices of order at least four. Discarding the initial hundredth of the space costs a further fraction $\Lambda^{-2}$. For $c=2,3,4$ the strict comparison is
$$
 2108000(999/1000-\Lambda^{-2})
 >10004\,r^{5-c}\Lambda^3(1+r/\Lambda^2).
$$
Consequently a path starting at any clock at height at most $10^{k-3}$ stays below $10^k$ through clock $101\cdot10^{k-3}$ for $k\ge8$. See [the budget](../../classification/lean/Classification/Decimal/Cell/Budget.lean) and [the delay theorem](../../classification/lean/Classification/Decimal/Cell/Delay.lean).

## The descent to the terminal window

For $V=10^k$, $k\ge8$, use the delay with $c=2$. On the remaining blocks of length $10^{k-3}$, every clock prefix has digit sum at least two. Taking excess above $V$ adds one digit, so the effective coefficient on this excess is at most one. For $k\le26$ the [finite bound](../../classification/lean/Classification/Decimal/Scan.lean) allows entries of height 240 with peak 1330 and return to 240. For larger $k$ take $p=\lfloor(k-13)/2\rfloor$. The [long bound](../../classification/lean/Classification/Decimal/Floors.lean) allows entries of height $10^p$, with peak $2\cdot10^{p+4}$ and return to $10^p$. Both estimates cover the injection height $9k$. They give the [word estimate](../../classification/lean/Classification/Decimal/WordBound.lean)
$$
 \max x_j<2V,\qquad
 x_V\le V+
 \begin{cases}
 240,&k=8,\\
 10^{k-4},&k>8.
 \end{cases}
$$
The larger error for $k>8$ is still within the starting allowance of the next scale.

For $k=h-1,\ldots,8$ take nine such words from $P-10^{k+1}$ to $P-10^k$, moving the clock and the position origin together. Complementation at $P$ bounds fresh crossings of these origins. The [descent](../../classification/lean/Classification/Decimal/Cascade.lean) gives height at most $P-10^8+240$ at clock $P-10^8$. The [last 9999 words](../../classification/lean/Classification/Decimal/Endgame.lean) have length 10000, starting allowance 240, peak at most 19999 and endpoint at most 10000 after removing the two origins. This proves the stated upper estimate at $I$.

The [independent verification](verify_decimal_cells.py) recomputes the envelope, half-prices, bin credits, strict price inequalities and both sets of six short paths. For the global decimal classification the [remaining conditions](../../classification/lean/Classification/Decimal/Bands.lean) are entry from the three preceding physical blocks and the separate class of shifted residues 3 and 6.
