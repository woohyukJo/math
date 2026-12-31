# A finite descent for the width-one endpoint

This is a direct proof of the ordinary endpoint estimate in [EntranceChain §4](EntranceChain.md). The proof uses a finite cover of deficits and does not require a permutation of all hits and misses. The Lean statement is [CutGap.split_ordinary](../../lean/Classification/General/OrdinaryExit.lean).

## Statement

Fix a checked group of the negative stable lift at base $b\ge11$. Put $D=b-1$, $s=s_b$. An ordinary portion on this group consists of nonnegative integers with

$$
 x(t+1)=x(t)+s(x(t))+a-s(t),\qquad
 x(t)-t+a-1\equiv 2^t p\pmod D
$$

for an allowed normalized phase $p$. Let $a$ be the group's certified floor. Use the following assumptions.

1. At every coefficient below $a$ the peak is at most $K$ times the starting height plus $K$, uniformly in the starting clock.
2. At coefficient $a$ there is early exit on this group as defined in [WeightedBridge §1](WeightedBridge.md).
3. At coefficient $a$, from height at most $(r+2)^2$, first passage of $b^{r+1}$ cannot occur by $2b^r$ at large $r$.
4. The inequalities $a\le D$ and $a+D\ge\min(b-2,\lceil b/2\rceil+8)$ hold.

Write $Q=b^k$, $h=k+1$ and $P=bQ$. There exists $K'$ such that for all sufficiently large $k$, for every $2\le n<b$, a portion starting at height at most $bh$ and present through clock $nQ$, with all states below $P$, satisfies

$$
       x(nQ)\le Q+K'h \quad\text{or}\quad x(nQ)\ge nQ-3Dh/2.
$$

In the application there is no new time test in item 3. If the available exclusion is at $C\ge a$ with deadline $(C+2-a)b^r$, add $(C-a)b^r$ to the clocks of a hypothetical early hit. The time digit sum increases by $C-a$ since $C+2-a\le b$. Undo the rotation within the group. The translated portion violates the test at $C$. See [LowerTiming](../../lean/Classification/General/LowerTiming.lean).

## Two estimates at a simple cut

At a simple cut $T=jQ$, $1\le j<b$, call the path close if

$$
 x(T)\ge T-1-\lfloor5Dk/4\rfloor .
$$

A crossing in $[T-Q,T]$ guarantees closeness by [the reverse waiting estimate](../../lean/Classification/General/WaitLevel.lean). From a close cut the [common launch at equal prefixes](../../lean/Classification/General/CellLaunch.lean) attains the next target by its clock. A close cut at $Q$ therefore gives the upper alternative at every later simple cut. The allowance $1+\lfloor5Dk/4\rfloor$ fits within $3Dh/2$.

By [the quadratic delay theorem](../../lean/Classification/General/DelayedWord.lean), from an input at most $F$ at a clock at least $U(F+1)^2$ the peak at $a$ is at most $L(F+1)$ for some constants $U,L$. Set

$$
                       G(h)=U(bh+1)^3 .
$$

Write $t_0$ for the first clock. If $x(\max(t_0,T))+G(h)<T$, the entire remaining peak is at most $T+L(bh+1)$. Indeed the jump at each input is at most $bh$. Whenever the path crosses $T$, the starting excess is at most $bh$ and the elapsed time since $T$ is at least $U(bh+1)^2$. Subtract $T$ in both coordinates on the final uninterrupted excess through the endpoint being tested. The coefficient stays $a$ over the whole interval up to $P$, since the leading digit of the two inputs remains less than $b$. This proves the bound, also after repeated crossings. See [CutGap](../../lean/Classification/General/CutGap.lean).

## The exceptional sets

Let $E_k$ consist of deficits $y=b^k-x(b^k)$ of portions starting at height at most $k^2$, remaining strictly below $b^k$ through its deadline, with

$$
             1+\lfloor5Dk/4\rfloor < y \le G(k+2).
$$

For large $k$ we have $h^2+L(bh+1)+G(h+2)<Q$. Two facts hold.

* Every $y\in E_{k+1}$ has a predecessor $v\in E_k$ with $v\le G(k+1)$. At fixed $k$ this predecessor determines the successor $y$.
* If $y\in E_{k+1}$ and $y\le G(k+2)$, then $y\in E_k$.

For the first fact take the penultimate cut $T=(b-1)Q$ in the portion for $y$. The endpoint $P-y$ exceeds $T+L(bh+1)$, so the portion starts by $T$ and $T-x(T)\le G(h)$. Closeness would force a hit of $P$, hence $v=T-x(T)>1+\lfloor5Dk/4\rfloor$. The path did not cross $T$ in the preceding cell. On the last nonnegative excess above $T-Q$ through $T$, starting no earlier than $T-Q$, remove the matching prefixes $T-Q$. The entry is at most $k^2$ by the [matched grid bound](../../lean/Classification/General/MatchedIteration.lean) at a positive pivot, or by the jump bound at a fresh crossing. This gives $v\in E_k$. At clock $T$ the original state was exactly $T-v$. Its next $Q$ updates determine $y$, regardless of the history leading to $T$.

For the second fact remove $T$ on the last nonnegative excess above $T$ through $P$. This retains $y$ and fits the entry allowance by the same argument. The lower bound on $y$ only weakens at the smaller order. The formal steps are [MissProjection](../../lean/Classification/General/MissProjection.lean) and [MissPredecessor](../../lean/Classification/General/MissPredecessor.lean).

Choose a shortest finite list covering $E_k$ for any sufficiently large $k$. At the next order a cover is obtained by discarding entries above $G(k+1)$ and applying the deterministic successor map to the rest. Minimality implies that nothing was discarded and the new cover is again shortest. Repeat. From this order on every member of $E_k$ is at most $G(k+1)$. The second fact now gives $E_{k+1}\subseteq E_k$ at every step. The lower bound tends to infinity, so these sets eventually vanish. [MissCover](../../lean/Classification/General/MissCover.lean) treats this argument without enumerating the sets.

## Conclusion

A portion starting after clock $Q$ has the small outcome by the large-gap estimate. Otherwise test closeness at $Q$. If it fails, no earlier input reached $Q$. A deficit at most $G(k+2)$ would give an element of $E_k$, since $bh\le k^2$ at large $k$. Thus the deficit exceeds $G(k+1)$ and the small outcome follows. The close case was settled by propagation. This proves the assertion.

[StartCriterion](../../lean/Classification/General/StartCriterion.lean) uses this argument on all 1,094 width-one requests. The [checked roster](../../lean/Classification/General/DirectRoster.lean) still distinguishes 29 requests of width three. Their early coefficient is one above the floor, so the quadratic delay estimate at the early coefficient is not an input available from item 1. The early exits themselves also remain separate obligations.
