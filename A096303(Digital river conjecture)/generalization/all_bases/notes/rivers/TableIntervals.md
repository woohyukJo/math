# Testing several terminal coefficients on the same rank function

Fix a sufficiently large radix and one nonzero label, with $D=b-1$, $m$ the odd part of $D$ and $\ell=gu$ as in [RecordRuns](RecordRuns.md). Write $C$ for the raised coefficient, $L=\log b$, $R=\lfloor(L/\log L)^{1/3}\rfloor$ and $S=\lceil L^a\rceil$ for a fixed real $a\ge1$. Assume the coefficient condition (1) and any of the period conditions (2) of [HeightDensity](HeightDensity.md).

## 1. Many terminal tables

**Theorem.** All the coefficients
$$
                            A=C+i,\qquad 0\le i\le S
$$
have the following two properties.

1. For each there is a single stable table $E_A$ of $\ell$ early pairs, one for each deadline tag, as in [RankIntervals, Section 1](RankIntervals.md).
2. There is a common set of heights of lower density at least $1-O_a(1/R)$ which are good for **all** these tables. For each $A$ the definition of goodness uses $J_h=P+Dh-A$.

The first assertion follows from the same proof as at $C$. The lower comparison of [FasterMargin](../comparison/FasterMargin.md) holds at all the indicated coefficients since the costs only get smaller and stay within its stated range. The early count argument of [RaisedCoefficient, Section 2](RaisedCoefficient.md) is unchanged. The upper cell bound, positive leads and transfer permutations use $\Delta+i+5\le J_b$, which holds since $S=o(J_b)$ and $\Delta=o(J_b)$.

For the second assertion **keep the original block indices** relative to coefficient $C$. Thus for the terminal choice $i$ the available preceding blocks have indices $j=i,i+1,\ldots,j_*$ and coefficients $C+j$. Their activation clocks relative to the raised coefficient $C$ are still $jQ$, with $P=b^h$ and $Q=P/b$. This is a comparison of possible placements. A different terminal choice changes the cut.

Use the common entrance widths in [RecordRuns, (5)](RecordRuns.md). An acceptable entry at any index $j\ge i+2$ gives an early pair for the chosen terminal table. In fact reduce through index $i+2$ using Section 2 of that note. From there apply Section 3 of RaisedCoefficient to the last three blocks with $A$ in place of $C$. Its left interval only becomes larger with $A$ and its simultaneous time allowance fits since $\Delta+i+5\le J_b$. The delayed comparison uses the high coefficient $A+D$ with $|1-A|\le b/5$ for large $b$. This proves the assertion about acceptable entries.

If any table fails at height $h$, choose one witness. At every block $j=S+4,\ldots,S+R+3$ it and the next block have unacceptable entries, and each of them has exactly one repetition. The core facts of [HeightDensity, Sections 1–3](HeightDensity.md) hold on these same $R$ indices. In detail, use the translated clock from $jQ$ and the original gap $C-c_r$. No repetition by $jQ$ followed by one at or beyond $(j+1)Q$ would already give an acceptable exit, since $C-c_r\le1$. Thus $(jQ,(j+1)Q)$ is still the only possible interval. The upper timing estimate in the following block now uses $S+R+3$ in place of $R+3$. Take $\varepsilon=100(a+1)\log L/L$ in its proof so that $D_* e^{\lambda_0D_*/2}/100>S+R+3$ there, and enlarge $W$ by the factor $a+1$. Its coefficient is $C+j-1$, independently of the chosen terminal index. Consequently the estimates of (5) and (8) in HeightDensity are unchanged. They only use the differences between the indices.

In particular all failed heights, taking the **union** over the terminal choices, are bounded by the same upper mean in (6) of HeightDensity and by the same period test. The partial functions there depend on the normalized coefficient $c_r+1$ and the rotation orbit, and the calculation charges only one witness per failed height. For shorter cycles the indicator estimate in [IntermediateCounts](../comparison/IntermediateCounts.md) at the fixed block $j=S+4$ replaces the one at block 3, as in RecordRuns, Section 4. No factor $S+1$ is needed for the different choices. This proves the theorem. $\square$

One can instead use any family of coefficients having these two properties, even when the proof of goodness is different or the good heights are selected separately for each coefficient. Only positive lower density for each one is needed below.

## 2. A test using the ordering of the ratios

For each $A$ let $V_A(S)$ be the union of the admissible lag ratios of [RankIntervals, Section 2](RankIntervals.md) for pairs in $S\subseteq E_A$. For $2\le r\le\ell$ and $0\le t\le1$, define
$$
 F_{A,r}(t)=\max_{S\subseteq E_A,\ |S|=r}
         \min\big(\{1\}\cup\{v\in V_A(S):v>t\}\big),\qquad
 F_r(t)=\min_A F_{A,r}(t).
$$
These are nondecreasing functions and $t\le F_r(t)\le1$. Start at $x_{\ell+1}=0$ and recursively put
$$
                           x_r=F_r(x_{r+1})\qquad(r=\ell,\ldots,2). \tag{1}
$$

**Criterion.** If $q\ge2$ permanent classes occur at any drift, then $q\le\ell$ and $x_q=1$. In particular $x_2<1$ proves coalescence at every drift on the label. These tests are finite once the tables are known.

**Proof.** The rank function $r(v)$ of RankIntervals is defined solely by the label and the natural first-exit maps. It does not depend on $A$. It is nonincreasing on $(0,1)$ with values in $[q,\ell]$. Let $t_{r+1}$ denote the total length on which this function is strictly greater than $r$, and $t_r$ the length on which it is at least $r$. Thus $t_{\ell+1}=0$ and $t_q=1$.

If $t_r>t_{r+1}$, every open subinterval with closure inside $(t_{r+1},t_r)$ misses the pairwise ratios of some $r$-element subset of each $E_A$ by the common-image argument in RankIntervals. For a fixed $A$ use a nested exhaustion and a constant subsequence of the finitely many subsets. This gives a single subset missing the open interval. Hence $t_r\le F_{A,r}(t_{r+1})$. If the value $r$ is skipped, the same inequality holds by $F_{A,r}(t)\ge t$. Taking the minimum and using monotonicity in (1) gives $t_r\le x_r$, as claimed. $\square$

The strict inequality $v>t$ in the definition is needed. A ratio precisely at a jump of the rank function need not give two drifts inside one interval of constancy.

## 3. Easier sufficient bounds

Let $w_{A,r}$ and $d_{A,r}$ be the largest missing length and the minimum lead diameter in RankIntervals. Then
$$
         x_r-x_{r+1}\le\min_A w_{A,r}
                            \le\min\left(1,\frac{\ell}{\max_A d_{A,r}}\right),
$$
where the right side is one for denominator zero. Hence the sum of either sequence of upper bounds for $r=2,\ldots,\ell$ being less than one suffices. The favorable table can change with $r$. Criterion (1) also uses the positions of the intervals, which need not be favorable in the same order as the possible decreases of rank.

The calculation in (1) can be done with a graph for each table. At a trial endpoint $v>t$, join two entries when they have some ratio in $(t,v)$. The endpoint is possible for that table at rank $r$ exactly when the graph has $r$ pairwise nonadjacent vertices. This remains a test on **independently chosen subsets** of the different tables. We have no identification of their actual rank representatives. Nor have we proved $x_2<1$ for every family arising from the arithmetic.

The [finite examples](verify_table_intervals.py) compare the recurrence with the graph test on synthetic tables and check the change of block origins. They are not computations of stabilized lead tables.
