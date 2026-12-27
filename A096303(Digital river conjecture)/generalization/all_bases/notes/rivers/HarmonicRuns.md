# The sharp simultaneous allowance and the depth before a repetition

Use $D=b-1$, $P=b^h$, $Q=P/b$ and the nonzero negative stable lift of a physical label. Assume its normalized measures satisfy $\liminf_b\int\|x\|\,d\mu_b(x)>0$. This includes bounded periods and also every sequence of periods $\ell\ge b^{3/4}$, by [FrontCount](FrontCount.md) and [GroupSpeed](../comparison/GroupSpeed.md). Put
$$
              K=\frac{\beta b}{\log b},\qquad
              \beta=\Xi(\mu_b)+\Lambda(\mu_b).
$$
Keep $a_0,C,\Delta=C-a_0$ of [RaisedCoefficient](RaisedCoefficient.md). In particular $\Delta=o(K)$. As in [HarmonicPassage](../comparison/HarmonicPassage.md), take height to infinity first at each base. The normalizations here refer to a **whole** period of $Q$ steps.

## 1. The constant in the simultaneous allowance

At any fixed $0<s<2/3$ use $J=\lfloor sK\rfloor$. For every $0\le j\le J$, the ordered upper comparison of [ExponentialGrid](ExponentialGrid.md) at coefficient $a_0+j$ from height at most $JQ+o_h(P)$ cannot attain $P-o_h(P)$ by clock $JQ$ along an unbounded sequence of heights. At **every** fixed $s>2/3$ the statement with the same allowances fails, even for the exact comparison.

Indeed the normalized parameter in [HarmonicBound](../comparison/HarmonicBound.md) is at most $2s$. For its extended function $\Phi$,
$$
           \Phi(2s)>s\quad (s<2/3),\qquad
           \Phi(2s)<s\quad (s>2/3).
$$
The equality point lies on the segment $\Phi(x)=2-x$, $1\le x\le3/2$. The lower bound on time proves exclusion. In the opposite direction take $j=J$ and a start at clock zero within $D$ below $JQ$ of an allowed phase. Then $a_0+J\ge C$ and $x=2s+o(1)>1$. The upper estimate of HarmonicPassage gives the actual passage in time. This is sharp for the simultaneous test with the **same** allowance on coefficient, entry and time. It does not assert necessity of this test for a river.

A second sharp constant concerns speed. For each fixed $\epsilon>0$, if $0\le j\le(1-\epsilon)K$, every limiting ordered upper record from zero at $a_0+j$ satisfies $f(t)\le t$ at all times. Indeed the proof of HarmonicBound, Section 3, from zero gives $m(j)\ge b-2$ with the notation there. In particular $m(j)> j+1$. If a limiting record strictly exceeds one before clock one, the last passage of one has digit sum at most $j+1$, contradicting the first digit bound. Now use [PhaseBridgeGrid, Section 3](PhaseBridgeGrid.md) with equal-prefix translation. In contrast, at $j=\lceil(1+\epsilon)K\rceil$ an exact limiting record from zero violates this inequality. Start at a fixed admissible height at least $3b$ and use (2) of HarmonicPassage. There is a hit by a fixed fraction below one of the clock $P$ for every sufficiently large base. Thus the least increment admitting such a violation is $(1+o(1))K$, for either the ordered upper or the exact rule.

## 2. The coarse positions along an exceptional run

Use the blocks $C+j$ of [RecordRuns](RecordRuns.md) in decreasing order, with the usual local drift $P-Dh-C-j$. A nonnegative depth $y$ has ordinary rule $y'=y+s_b(y)+C+j-s_b(t)$ until the first tentative hit of $P$. Thus the input clock at the first hold is one less than the hitting time. Write $T_j$ for the tentative hitting time, the clock before the hold is implemented.

A failed run can now use all block indices down from $\lfloor sK\rfloor$ for any fixed $s<1$. More precisely take the usual stable entrance in the first such block and suppose its path fails to reach a listed point of the terminal $C$-table. In every block with $3\le j\le\lfloor sK\rfloor$ it has one repetition, with
$$
                         jQ<T_j\le(j+\Delta)Q+1 .                  \tag{1}
$$
To see this for $s\ge2/3$ also, use a **separate** right entrance allowance $J'=\lfloor(1-s)K/3\rfloor$. A fresh portion entering with at most $J'Q+o_h(P)$ has parameter at most $s+(1-s)/3+o(1)<1$. Thus a first attainment before $(\lfloor sK\rfloor+\Delta+5)Q$ is excluded by HarmonicBound. The same argument applies to every small entry after a repetition. The proof of RecordRuns, Section 2, now applies. Its left entrance is unchanged, so a left entry repeats before $Q$. A repetition at or after $(j+\Delta+1)Q$ leaves only small signed depths. In the absence of a repetition after $jQ$ the origin shift to coefficient $C$ gives the accepted left entrance. All of these conclusions have the required room since $J'\gg\Delta+1$ and $sK=o(b)$. At block two use the same left and right reasoning followed by the small-entry table argument of RaisedCoefficient, Section 3. The sharper upper bound on the remaining clock follows from RecordRuns, Section 3. The lower estimate in (1) only needs the weaker bound displayed.

Write $y_j(t)$ for the depth on the first part of block $j$ before the repetition. For any fixed $0<\epsilon<s<1$, simultaneously at all **integer** period indices $u$ with $0\le u\le j-\epsilon K$, put $z=(j-u)/K$. Then
$$
       \boxed{\qquad
        \frac{y_j(uQ)}{KQ}=\Psi(z)+o(1),\qquad
              \Psi(z)=1+H_k-(k+1)z
                      \quad\left(\frac1{k+1}\le z\le\frac1k\right).
            \qquad}                                                \tag{2}
$$
In particular the entry depth at block $j$ is determined to $o_b(KQ)$ in this order of limits. The depth left by block $j+1$, when present, is this same input. On the first segment $1/2\le z\le1$ the function is $2(1-z)$. On $1/3\le z\le1/2$ it is $5/2-3z$.

Remove the clock prefix $uQ$. It adds exactly on the remaining inputs in question, all before clock $P$. The resulting coefficient is $C+j-u$, and both the initial phase and any signed negative rule are preserved with this shift. A zero or negative depth here could not reach $P$ by (1), since each new nonnegative portion would have normalized parameter at most $s+o(1)<1$. The same argument excludes a negative excursion from here to the proposed hit. The time in the new coordinates is $(z+o(1))KQ$.

The depth is $O(KQ)$ uniformly. Otherwise remove a spatial pivot $\lfloor M K\rfloor Q$ for a fixed $M$ so large that $\Phi(M)<\epsilon/2$. The excess begins at least at $Q$ along the putative subsequence. As in HarmonicPassage, Section 3, the larger coefficient on this excess forces the target strictly earlier than (1). The same argument works with $u=0$.

Now the parameter in (1) of HarmonicPassage is $x=z+y_j(uQ)/(KQ)+o(1)$. It stays separated above one, since $\Phi(1)=1>s$ and the time lower bound holds even in a neighborhood of one. If the height is below $3b$ the lower time bound at $x\le s+o(1)$ already gives a contradiction. Thus the two sides of (2) there force $\Phi(x)=z+o(1)$. Inverting on the compact range gives $x-z=\Psi(z)+o(1)$, exactly (2). This also proves uniformity by subsequences.

The function in (2) specifies many internal positions at once. The $o(1)$ error in these units does not specify a particular $Q$-cell. In particular a slope of $-k-1$ in (2) cannot yet be used to subtract positions at two consecutive values of $j$ with an error smaller than $Q$.

The [checks](../comparison/verify_harmonic_passage.py) include the inverse segments and the simultaneous boundary. They do not decide which limiting records are realized by a physical river.
