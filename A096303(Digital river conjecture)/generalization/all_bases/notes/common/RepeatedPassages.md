# Repeated passages and a bound by the number of phases

Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, and write $s=s_b$, $F(X)=X+s(X)$, $T_e(X)=F(X)+e$. A meeting allows different numbers of iterations. Fix a nonzero doubling cycle $\mathcal R$ modulo $m$, of length $l$.

The construction below replaces the final signed output count of [PhaseChoices](PhaseChoices.md) by a count of residues. In particular it gives a sufficient condition for **one class on a whole label**, with no initial singleton calculation in the signed coordinates. The result is conditional. The exact exit hypothesis below remains open in general. No pattern of rises or falls in the coefficients is needed.

## 1. Hypotheses and statement

Partition $-\mathcal R$ into $g$ sets $\mathcal P_r$, cyclically indexed, with $2\mathcal P_r=\mathcal P_{r+1}$ and $g\mid b^s$ for some positive integer $s$. We use the ordinary comparison at unit stride with phase
$$
 w-t+a_r-1\equiv2^t p\pmod m,\qquad p\in\mathcal P_r .
$$
Let $a_r$ be the computable upper threshold of [GrowthEquivalence](../comparison/GrowthEquivalence.md) for this choice. Thus the upper bounded test at $c=a_r$ in [FiniteBounds](FiniteBounds.md) is available on each set. Set
$$
 A=\max_r a_r,\qquad
 \mathcal M=\{r:a_r=A\},\qquad
 \mathcal S=-\bigcup_{r\in\mathcal M}\mathcal P_{r-1}.
$$
For $r\in\mathcal M$ put $c_r=A$. For $r\notin\mathcal M$ choose any integer $a_r\le c_r<A$.

**Exit hypothesis.** On each $\mathcal P_r$, the exact rule $w'=F(w)+c_r-s(t)$ with $w-t+c_r-1\equiv 2^t p\bmod m$ has the early exit conclusion of [FiniteExit](FiniteExit.md). We use only the version for target $P=b^h$ for large $h$. From clock zero or one it hits $P$ by clock $P$ or gives a negative output by a fixed early clock $I-1$. At each clock $0,\ldots,I$, inputs above a fixed bound $R$ and below $P$ hit $P$ by clock $P$ without a previous negative value, where $I\ge2$. The constants may depend on the phase set.

**Theorem.** For every fixed integer $e\ge0$, the number of meeting classes among the permitted starts $X+e\bmod m\in\mathcal R$ is at most
$$
 \boxed{|\mathcal S|=\frac{l}{g}|\mathcal M|.} \tag{1}
$$
In fact at arbitrarily large scales we will bring all earlier orbits to a short common interval with their phases in $\mathcal S$ and then merge all arrivals of the same phase.

In particular we may take $c_r=a_r$ throughout. For $g=1$ this gives at most $l$ classes from just the early exact exit condition at the upper threshold. For $g=l$ and a unique maximizing index the conclusion is the conjectured single class. No separate test for lag or signed output cardinality is required.

## 2. The repeated blocks

Fix a large $h$ and put
$$
 P=b^h,\quad d=P-Dh-A,\qquad
 B_j=b^jP^2,\quad N_j=D b^jP,\qquad j_*\le j\le J=\lfloor h^{1/3}\rfloor .
$$
Here $j_*$ is a sufficiently large constant to be chosen in Section 3. In local coordinates first follow the single drift $d-1$ from all starts in $[0,2P)$ of the prescribed label at this drift. Write $x_j$ for the offset of the first point at or above $B_j$. All these offsets satisfy
$$
 0\le x_j\le P+Dh+Dj+O_b(1),\qquad x_j+d\bmod m\in\mathcal R . \tag{2}
$$
This follows by the digit length before $B_j$ and $B_j\equiv1\bmod m$. The interval from $B_j$ to $B_{j+1}$ has length $N_j P$. Since $s(B_j+X)=1+s(X)$ for $0\le X<D B_j$, the local drift there is always $d$.

For an offset $x$ with label $\mathcal R$ at drift $d$, call it acceptable if
$$
 0\le x\le P^\eta,\qquad x+d\bmod m\in\mathcal S,\qquad
 \eta=1/32768 .
$$
We establish two facts.

* At $B_{j_*+1}$ there are only $O_b((1+\log h)^p)$ possible offsets, for some fixed $p$.
* For $j_0=\lceil10\log_b(h+2)\rceil\le j<J$, if $x_j$ is unacceptable **or** $x_j\ge h^5$, then
$$
 h^5\le x_{j+1}\le P^\eta,\qquad x_{j+1}+d\bmod m\in\mathcal S . \tag{3}
$$

A single path can therefore be unacceptable at **most one** index from $j_0$ through $J$. After such an index it enters the invariant range in (3). Prior to this event it is allowed to stay indefinitely in the smaller part of the acceptable interval. This distinction is why we need a choice of the last block.

## 3. Passing the first part of one block

In a block starting at $B_j$ use $i=0$ and $w=P-1-x_j$ initially. Keep the coordinates
$$
 X=(i+1)P-1-w,\qquad p=2^{-i}(w-i+A-1)\equiv-2^{-i}(X+d)\pmod m \tag{4}
$$
for its local position. Negative $w$ is allowed. On $w\ge0$ put
$$
 W=F(w)+A-s(i).
$$
If $W\ge P$ retain $i$ and replace $w$ by $W-P$, a repetition. Otherwise use $W$ and advance $i$ by one. For $w<0$ advance $i$ by one with
$$
 w'=w+Dh+A-s(i+1)-s(-1-w).
$$
On every usual advance $p$ is unchanged. On every repetition it doubles, increasing the phase index $r$ by one. These are the exact identities of [PhaseChoices, Section 1](PhaseChoices.md).

Use a fixed initial number of intervals $kP\le i<(k+1)P$. Include $k=0$. For each nonmaximal $r$ choose $g$ distinct positive $k$ with
$$
 s(k)=A-c_r .
$$
Order these indices in $g$ successive groups, each containing one choice for every nonmaximal $r$. This is possible by appending sufficiently many zeros to a word of each required positive weight. Write $K$ for one plus the largest index used, taking $K=1$ if all sets are maximal. Choose $j_*$ so large that $D b^{j_*}>K+2$.

At $i=kP+t$ the local coefficient on $w\ge0$ is $c=A-s(k)$ and the local phase is $2^{kP}p$, in the same set as $p$. All resets have depth $O_b(h)$ and every sign change gives a fresh entry of magnitude $O_b(h)$. On $w<0$, $y=-1-w$ obeys
$$
 y'=F(y)+s(i+1)-Dh-A .
$$
By (2) and the decreasing estimate [AnyStride, (2)](../comparison/AnyStride.md) after complementation in a fixed power-of-$b$ multiple of $P$ larger than $(K+1)P$, all such positive offsets stay at most $Dh+o_b(h)$ on the part now being used. These estimates hold up to a first chart failure and preclude it.

Call a path captured if it reaches a maximal set at $i\ge h^3$ with $|w|\le C_1 h$. Take $C_1$ large enough to include all resets and sign changes in these intervals. This clock is past every quadratic late-entry threshold needed at these floors. Once captured, all later nonnegative portions of $w$ are bounded by $O_b(h)$ by the late estimate for the full clock $i$ at coefficient $A$ on this maximal set. No further repetition occurs. We make the extension to the entire block explicit in Section 4.

Here are sufficient conditions on the original entrance for capture by the end of the indicated intervals:
$$
 \begin{array}{ll}
 {\rm (i)}&x_j\ge h^5,\\
 {\rm (ii)}&0\le x_j\le 2Dh,\\
 {\rm (iii)}&0\le x_j<h^5,\quad x_j+d\bmod m\notin\mathcal S .
 \end{array} \tag{5}
$$

An uncaptured path entering an interval at $t=0$ with $c_r=c$ must repeat in this interval. A nonnegative input uses the assumed exact exit property. A short lower exit in $w$ gives bounded $y=-1-w$ and a new entry $w=Dh+O_b(1)$ one step later within the tested range. If the initial $w$ is negative, $y\le Dh+o_b(h)$ first gives a nonnegative $w$ at clock one or leaves $y=o_b(h)$ there, in which case $w=Dh-o_b(h)$ at clock two. This uses bounded $s(kP+1),s(kP+2)$. The exceptional short loss at clock one is treated as above.

A repetition reaching a maximal set captures the path whenever $i\ge h^3$. Otherwise it suffices, after the first interval, to have an uncaptured path on a nonmaximal set. In each successive group, unless there is already a repetition before the chosen index for the current set, the index is unchanged and its chosen interval forces a repetition. Each repetition advances the phase index by one. At most $g$ such advances must therefore reach a maximal set. This argument does not require a threshold comparison between consecutive sets.

It remains to handle a possible early repetition in the first interval.

* In (i), if $w\ge0$ initially, the distance to $P$ is at least $h^5$. From $w<0$ the first nonnegative entry is $O_b(h)$. All positive gains are $O_b(h)$, so every repetition has $i\ge h^3$ for large $h$.
* In (ii) and (iii) there is a first repetition within $h^5+1$ steps. Until then set $z=X-iP=P-1-w$. From $z=x_j$ we have $z'=F(z)+s(i)-Dh-A$ until the first negative output in $z$, which is precisely a repetition. At these early clocks the decrease is at least $Dh-O_b(\log h)$ while $0\le z\le h^5$. The new threshold index is that of $-2(x_j+d)$. In (iii) it is **not** maximal by the definition of $\mathcal S$, so the induction continues. Any second repetition is late because the reset has height $O_b(h)$.
* In (ii), more specifically, the first repetition is at index $0,1$ or $2$. Indeed if the first and second outputs of $z$ are still nonnegative, they are at most $Dh+O_b(\log h)$ and $O_b(\log h)$ respectively. At index two the reset therefore has $w=Dh-O_b(\log h)$. If the first repetition reaches a maximal set, its reset uses the exact exit condition there at clock zero or one, or the large-entry clause at clock two. A short loss again returns within the early test. This forces a second, late repetition. A nonmaximal destination is covered by the successive groups above.

In particular, at the end of interval zero any uncaptured path in (5) is on a nonmaximal set. A maximal starting set with no repetition is excluded by the exit hypothesis, and the only possible early entrance to a maximal set still under consideration in (ii) has just been treated. This proves capture in (5) by the time $i=KP$. The bounds used here depend on $b$ and the fixed data, uniformly for $j\le J$.

## 4. After capture

Write $n=i+1$ for the assigned row and $y=-1-w$ for the signed offset. On a negative offset the depth $w$ uses the full increasing clock $i$. On a nonnegative offset up to row $N_j$ the rule can be written
$$
 y'=F(y)+D(j+1)-A-s(b^{h+j+1}-1-n). \tag{6}
$$
Every sign change gives magnitude $O_b(h)$ since $j\le J$. On each fresh nonnegative portion of $w$ the normalized phase is still on the maximal set, hence the late bound at $A$ gives peak $O_b(h)$. On positive portions of $y$ from an $O_b(h)$ floor, [AnyStride, (9)](../comparison/AnyStride.md) gives
$$
 \log_b(2+\max y)=O_b\big(1+j^2+(j+\log_b^* h+1)\log(2+h)\big)=o(h)
$$
uniformly for $j\le J$. Here $\log_b^*$ counts iterations of the base-$b$ logarithm to reach at most one. These bounds justify both charts through row $N_j$, and preclude a repeated or skipped row after capture. For $j=j_*$ the stronger fixed-coefficient estimate gives $|y|=O_b(h)$ throughout the remainder.

When $j\ge j_0$, during the last $2h^5$ input rows both $s(n)$ and $s(n-1)$ are at least
$$
 D(h+j)+D-1-D\big(1+\lceil\log_b(2h^5+1)\rceil\big)
$$
by complementation below $N_j=D b^{h+j}$. A depth $w\ge0$ of size $O_b(h)$ therefore decreases by at least $Dh/2$ per step until returning to $y\ge0$. All nonnegative $y$ increase by at least one at every remaining step by the uncomplemented rule. Thus at assigned row $N_j$ the offset belongs to $[h^5,P^\eta]$. All earlier positions are below $N_jP$. This is the first exit to the next block.

At that visit $i=N_j-1$ and $X=N_jP+x_{j+1}$. Since $m\mid N_jP$ and $g\mid N_j$, (4) implies
$$
 -(x_{j+1}+d)\equiv 2^{N_j-1}p\ \in\ \mathcal P_{r-1}
$$
where $r\in\mathcal M$ is the index at capture. This proves (3) by (5). It makes no assertion about what happens to an input below $h^5$ already on a phase in $\mathcal S$.

## 5. Only a short list needs to be followed

At $j=j_*$ the initial offset $x_{j_*}$ is an arrival at $B_{j_*}$ from below under drift $d-1$. The trajectories start below $2P$. In the range $2Dh\le x_{j_*}\le h^5$ there are only $O_b((1+\log h)^{p_1})$ possibilities by [SmallTerminal, Section 3](../rivers/SmallTerminal.md), with a fixed change in its coefficient. Indeed before the boundary use $B_{j_*}-uP+y$, $0\le y<P$. The tentative update is
$$
 y'=F(y)+Dj_*-1-A-s(u-1).
$$
The starts are far before the final $2b^f W$ rows there, with $W$ a power between $2h^5$ and $2b h^5$. A last skip yields at most $Dh+o_b(h)$ if followed by ordinary advances, and a last repetition inside the final $b^f W$ rows cannot fall from near $P$ to this range. Thus the common list of that lemma applies. Each such $x_{j_*}$ determines just one $x_{j_*+1}$.

All remaining inputs meet (i) or (ii) of (5) in block $j_*$. By Section 4 they reach the last $P$ assigned rows of this block with $|y|=O_b(h)$ and stay in that range. Indeed the block has $D b^{j_*}P$ rows and capture is complete by $i\le KP$, leaving the required interval just before $N_{j_*}$. In its last $P$ rows subtract $q_0P=(D b^{j_*}-1)P$ from the row number. For the rows strictly inside this interval the two digit sums $s(n),s(n-1)$ lose the same prefix weight $s(q_0)$. Thus [SecondaryCompression](../rivers/SecondaryCompression.md) applies with its coefficient $a=A-s(q_0)$, using the fixed initial bound just proved. Its two short words give at most $O_b((1+\log h)^{p_2})$ positions at a common assigned row before $N_{j_*}$. All prior arrivals at these positions may have used different numbers of steps. They determine at most that many first exits through $N_{j_*}P$ in this block. This proves the bound at $B_{j_*+1}$ with $p=\max(p_1,p_2)$.

## 6. Choosing the last block and realizing the meetings

The entire list at $B_{j_*+1}$ was constructed for the single local drift $d-1$. Continue each of its members at this drift up to all the cuts $B_j$, $j_*+1\le j\le J$. There are at most $O_b((1+\log h)^p)$ indices in $[j_0,J]$ at which any candidate is unacceptable, by (3). For large $h$ this is less than $J-j_0+1$. Choose one index $j$ where all are acceptable. The local orbits are unchanged by the choice.

Use [PowerDrift](../rivers/PowerDrift.md) with size $\lceil P/3\rceil$ to choose $P/3\le d_*<3P/4$ congruent to $d$ modulo $D$. At this drift all inputs up to $P^\eta$ in the same residue modulo $m$ meet in one common number of steps, since $P^\eta<\lceil P/3\rceil^{1/16384}$ for large $P$.

To implement the two drifts at the fixed external $e$, take a repunit $U$ of length $d_*-e$ and set
$$
 \tau=(d-d_*)/D,\qquad
 Y=(U b^\tau-1)B_j,\qquad Z=Y+B_j .
$$
The effective drift on $[Y,Z)$ is $d-1$ by the final nonzero digit of $U$, and on $[Z,Z+b^\tau B_j)$ it is $d_*$. There is ample room for the final PowerDrift steps, since $\tau\gg P$. At $Z$ the actual shifted phase is $x_j+d_*\equiv x_j+d\bmod m$, in $\mathcal S$.

The total digit length up to $Z$ is $O_b(P)$, so any prescribed finite set of earlier starts enters the block of width $B_j$ just before $Y$ when $h$ is sufficiently large. Its prefix has weight one less than the prefix at $Y$ because $U b^\tau-1$ ends in digit $D$. The first offsets at $Y$ are therefore below $d-2+D(2h+j)<2P$ and have the required local label. They were all included before choosing $j$. Consequently the finite set is represented by at most $|\mathcal S|$ points after the last meetings. Applying this to a hypothetical collection of $|\mathcal S|+1$ disjoint orbits proves (1). $\square$

The [integer tests](verify_repeated_passages.py) check the coordinates at the cuts, the two counts of actual steps, and the rule that excludes at most one index per candidate. These tests do not check a universal exit hypothesis or claim that a particular small example lies above the asymptotic cutoffs.
