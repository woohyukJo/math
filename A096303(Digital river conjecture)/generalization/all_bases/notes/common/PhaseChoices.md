# Several critical coefficients in a single row construction

Use $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$. Fix a nonzero physical doubling cycle $\mathcal R$ modulo $m$, of length $l$. Partition the **negative** cycle $-\mathcal R$ into $g$ sets $\mathcal P_r$, indexed cyclically modulo $g$, with
$$
 2\mathcal P_r=\mathcal P_{r+1},\qquad g\mid b^s\ \text{for some }s .
$$
There is always the choice $g=1$. One may also take the largest divisor of $l$ supported on the prime factors of $b$, as in [PhaseSymmetry](PhaseSymmetry.md).

For each $r$ take the computable unit-stride upper threshold $a_r$ of [GrowthEquivalence](../comparison/GrowthEquivalence.md) at modulus $m$ on $\mathcal P_r$. Let $A=\max_r a_r$ and $a_-=\min_r a_r$. We make two assumptions.

1. On each $\mathcal P_r$ the exact exit conclusion of [FiniteExit](FiniteExit.md) holds at $a_r$, including its aligned checkpoints.
2. At each transition at least one of the following holds:
$$
 a_{r+1}=a_r-1,\qquad a_{r+1}=A . \tag{1}
$$

The second hypothesis is a finite test on the thresholds. In general one always has $a_{r+1}\ge a_r-1$, by the clock translation of [GrowthGap, Section 4](../comparison/GrowthGap.md). Thus (1) asks that every transition not ending at the maximum be a strict decrease. This includes the alternating pattern of [FiniteAlternation](FiniteAlternation.md) and allows descents of different lengths.

**Theorem.** In the first large block described below every retained entrance reaches a small signed offset with its normalized comparison phase in one of the sets of maximal threshold. This yields a bound, uniform in the external drift $e\ge0$, of
$$
 l+\sum_{r:\ a_r=A} r_{0,r-1}(Dk_0-1) \tag{2}
$$
on the number of meeting classes on $\mathcal R$, for every sufficiently large fixed $k_0$. Here $r_{0,j}$ is the signed count from [SignedChoice](SignedChoice.md) for physical phases $-\mathcal P_j$ and coefficient $a_j$. In particular, a single descending sequence of distinct thresholds followed by a jump back to the maximum leaves only one phase set in the signed count. No separate lag test is used.

## 1. The signed convention and the phase

Keep $H,P_0,L_*$ and the height range $h$ from [HeightChoices, Section 1](HeightChoices.md), and put $P=b^h$, $d=P-Dh-A$. Use a block of local drift $d$ extending past $(b+1)P^2$. For each entrance $L_*<X\le2P_0$ with $X+d$ on $\mathcal R$, use the same $O_b(\log H)$ exceptional heights as in Section 2 there, with a common constant $C_1$ large enough for all the finitely many checkpoint words. Initially $i=\lfloor X/P\rfloor$ and
$$
 X=(i+1)P-1-w,\qquad 0\le w<P .
$$
Allow negative $w$ afterwards. At $i=jP+t$ with $0\le t<P$ the current coefficient is $c=A-j$. For $w\ge0$ the tentative update is
$$
 W=F(w)+c-s(t).
$$
If $W\ge P$ keep $i$ and replace $w$ by $W-P$, counting a repetition. Otherwise use $w'=W$ and advance $i$ by one. If $w<0$, use
$$
 w'=w+Dh+A-s(i+1)-s(-1-w)
$$
and advance by one. Indeed $y=-1-w\ge0$ has $y'=F(y)+s(i+1)-Dh-A$. All new entries in either sign and all resets have magnitude $O_b(h)$. More precisely $y\le Dh+o_b(h)$ throughout by [AnyStride](../comparison/AnyStride.md) after complementing $i+1$ in $bP$. Its fresh entries are at most $Dh+O_b(1)$ and the reverse coefficient is fixed. Negative $w$ therefore stays in its chart and cannot give a repetition. The indices used are below $bP-1$, since $A-a_-\le g-1$ and $g\le l\le b-2$.

Let
$$
 p=2^{-i}(w-i+A-1)\equiv-2^{-i}(X+d)\pmod m .
$$
The phase $p$ is unchanged on a usual advance and is replaced by $2p$ at each repetition. The local comparison phase on clocks $t$ is $2^{jP}p$, in the same $\mathcal P_r$ as $p$ since $g\mid P$. Call $r$ the current index.

## 2. Processing a coefficient

Process the complete blocks at $c=A,A-1,\ldots,a_-$, allowing the first one to start at the entrance clock. At the start of each block we have one of the following two descriptions.

* The path has already reached an index $r$ with $a_r=A$ and $|w|=O_b(h)$, and every remaining block has coefficient less than $A$. Such a path stays small to the end by the bounded test at $A-1$ on this set, including all returns from a negative $w$.
* The current index satisfies $a_r\le c$. Its height is otherwise arbitrary in the stated chart.

In a block starting at local clock zero, if $a_r=c$ a repetition is compulsory. A nonnegative input uses the exact exit condition. A short negative output in $w$ gives a bounded $y$ and returns to $w=Dh+O_b(1)$ within the early test range. If $w<0$ initially, $y\le Dh+o_b(h)$ gives either a nonnegative $w$ at clock one or $y=o_b(h)$ there, followed by $w=Dh-o_b(h)$ at clock two. This uses $s(jP+1),s(jP+2)=O_b(1)$. The small entry at clock one, if present, can use the same short-loss alternative. In each case the large-entry part of FiniteExit gives the required hit. When $a_r<c$ we require no assertion about passage.

For the initial partial block, when $a_r=A$ apply the three cases of [HeightChoices, Section 2](HeightChoices.md). They give either a late first repetition or a negative output at a late clock, in the latter case followed by small states on the same maximal set. When $a_r<A$ the first repetition, if any, is still late. Indeed either the initial clock exceeds $H^{10}-1$, or $X/P<H^{-10}$ and the gap to the upper end exceeds $L_*$. In the latter case the path must spend more than $H^5$ steps before a repetition since gains in $w$ are $O_b(h)$, also on its negative side. Thus **every** repetition in the first block is late enough for a reset of height $O_b(h)$ at the critical coefficient of a maximal set.

Each time a repetition ends on a maximal set, the small reset remains small through all later clocks. In the first block this uses lateness, and later it uses $c<A$. There are no further repetitions. Otherwise (1) decreases the threshold by one. Such a reset has new threshold strictly below $c$. A further repetition either ends on a maximal set or again decreases the threshold. Thus no more than $g$ successive repetitions are needed to reach a maximal set, if that many occur.

At a block end, the only way to remain in the second description is to have threshold at most $c-1$. Indeed a nonmaximal last reset has that property, and with no reset equality would have forced passage, except for the already small alternative of the initial block. This proves the induction. At the end of the block $c=a_-$ every path has reached the first description.

## 3. Taking the signed output at the correct time

For an eventual maximal set $\mathcal P_r$, take $c_r=a_{r-1}$. A path that reached this set by a last repetition did so in a block with $c\ge c_r$, since immediately before the repetition its threshold was $a_{r-1}$. The path was already small by the end of that block. The only other case is the small maximal alternative of the first block.

Consequently we can count these paths at the assigned row
$$
 N_r=(A-c_r+2)P,\qquad X=(i+1)P+y,\quad y=-1-w ,
$$
which includes one further block after coefficient $c_r$. They have small coordinates throughout that last block. In its final signed interval use $t'=N_r-i-1$. Then
$$
 s(i+1)=A-c_r+1+Dh-s(t'-1),\qquad
 s(i)=A-c_r+1+Dh-s(t').
$$
Equation (1) of SignedChoice applies with $K=Dh$, $\epsilon=1$, $C=1-c_r$, and the signed tag is $\chi=2^{t'}(X+d)$. We have $-\chi=2^{N_r-1}p\in\mathcal P_{r-1}$. This explains why the **predecessor** of the final index supplies the threshold for the signed word.

SignedChoice applies also to any phase set $\mathcal P_j$ used here in place of the whole negative cycle. All its local clock origins $(2b-1)b^k,b^{k+1}$ and shifts $D b^{k-1}$ preserve these sets for sufficiently large $k$. The checkpoint and bounded tests and the smaller copy in FiniteSigned are already stated for sets invariant under these rotations. Take the union of the exceptional sets from SignedChoice over the finitely many indices at each step of its height construction. This is still polynomial in $k$ and gives one common sequence of heights for all the required signed counts.

For each such height the total number of retained positions, counted at the respective $N_r$, is bounded by the sum in (2). All these positions are inside the local block and give at most as many first exits. Now [HeightChoices, Sections 4–5](HeightChoices.md) applies unchanged with this sum in place of $R_*$ and the residue $1-A$ for the chosen drifts. The small-input option still costs at most $l$ representatives. This proves (2). $\square$

The [finite examples](verify_phase_choices.py) check the phase shifts, the signed endpoint tag and the abstract transition argument for short lists of thresholds. They do not assume that a numerical list is the physical list of thresholds of a particular base.
