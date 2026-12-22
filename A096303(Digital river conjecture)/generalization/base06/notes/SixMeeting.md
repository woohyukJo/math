# The two nonzero representatives meet in base six

**Status.** The theorem is now [proved in Lean](LeanSixComplete.md). Its last step uses the signed comparison already developed for this base. The three exclusions of [SixWindows](SixWindows.md) share a single finite inequality on 1296 heights with a separate [integer verifier](verify_six_windows.py). Lean proves the [sorting reduction](LeanSixReduction.md) and the [speed-six estimate](LeanSixLaunch.md). The [finite clock budget](LeanSixCells.md) now proves the first passage in Lean. [All three time exclusions](LeanSixGrid.md) are proved in Lean for the entry sizes needed here. The [final-row reduction](LeanSixRows.md) tracks both branches through the successive resets. [The signed induction](../../all_bases/lean/Classification/Six/Signed/Scales.lean) discharges the final hypothesis.

Write $s=s_6$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$ and take any fixed integer $e\ge0$. Starts are nonnegative integers with $x+e>0$. They meet when some forward iterates agree, with possibly different counts.

**Theorem.** Two starts meet if and only if either both shifted starts are divisible by 5 or neither is. In particular $R_6(e)=2$.

The shifted residues double modulo 5. Their two cycles are $\{0\}$ and $\{1,2,4,3\}$. The [zero-cycle theorem](../../zero_cycle/notes/AlignedZero.md) deals with the first one and the modular obstruction separates them. We prove the remaining assertion for the nonzero residues.

## 1. The two clocks

Take $l$ tending to infinity along the sequence in [SixSigned](SixSigned.md) for which $S_0(5l-1)$ holds. Set
$$
 h=6^l+11,\quad P=6^h,\quad Q=P/6,\quad K=5h,\quad d=P-K-4 .
$$
By [SixLaunch](SixLaunch.md), Section 4, it suffices to take $T_d$ on offsets $0\le x\le K+o(h)$ of shifted residue $r=x+d\bmod5$ in $\{1,4\}$. These are offsets at a common boundary in the original river. We need only the first $6P$ steps, which remain inside the translated suffix as verified below.

For $X_n=T_d^n(x)$ use the assigned index $i$ and number of repeats $j$:
$$
 n=i+j+1,\qquad X_n=(i+1)P-1-w .
$$
With $i=j=0$ we have $w=K+3-F(x)$. The tentative update is
$$
 W=\begin{cases}
 F(w)+4-s(i),&w\ge0,\\
 w+K+4-s(-1-w)-s(i+1),&w<0 .
 \end{cases} \tag{1}
$$
When $W\ge P$, take $w=W-P$, increment $j$ and retain $i$. Otherwise take $w=W$ and increment $i$. Each update takes one actual step. The normalized phase is
$$
 p=2^{-i}(w-i+3)=-2^{j+1}r\pmod5 . \tag{2}
$$
It doubles at each repeat. We will obtain the following counts and phases **on first arrival at each assigned index**.

| Index | $r=1$, $(j,p)$ | $r=4$, $(j,p)$ |
|---|---|---|
| $Q$ | $(1,1)$ | $(1,4)$ |
| $P$ | $(2,2)$ | $(2,3)$ |
| $2P$ | $(3,4)$ | $(4,2)$ |
| $3P$ | $(4,3)$ | $(5,4)$ |
| $4P$ | $(4,3)$ | $(6,3)$ |

In particular the count difference on the last line is two. The fact that the counts are different at $2P$ does not yet settle the phase question.

### Bounds used throughout

Call a value small when its absolute value is $O(h)$. A positive output after subtracting $P$ at a repeat is small, and a new nonnegative portion after a sign change starts small. Indeed $s(w)\le K$ for $0\le w<P$.

For $i<5P$ every negative magnitude is at most $K+o(h)$. On putting $y=-1-w\ge0$ the negative branch reads
$$
 y'=F(y)+1-s(6P-2-i).
$$
This follows by complementation in $6P=6^{h+1}$. A fresh entry into $y\ge0$ has size at most $K+O(1)$, as does the initial value when present. The reverse estimate of [SixExit](SixExit.md) and [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex) gives the bound, which validates $-P<w$ by first crossing. Thus skips do not occur. At an index with a fixed small prefix and zero suffix of length $h-O(1)$, an initial negative $w$ becomes nonnegative within two steps. In fact $s(i+1),s(i+2)=O(1)$, so if the first output is still negative its magnitude is $o(h)$ and the second is $K-o(h)$ up to a bounded term.

On $i=mP+t$ the nonnegative coefficient in (1) is $4-m$ for $0\le m\le4$, $0\le t<P$. Removing any aligned clock prefix subtracts its digit sum from the coefficient, and removing an aligned position prefix adds its digit sum. A removal where the two low parts fit gives the exact rule on the suffix. The phase is unchanged since the clock shifts used here are multiples of four, and digit sums represent residues modulo 5.

Use $A=\{1,4\}$, $B=\{2,3\}$ for **comparison phases**. [SixForward](SixForward.md) and Section 1 of [SixIntervals](SixIntervals.md) give the following facts, allowing fresh small entries.

* At coefficients at most 0 in $A$ or at most 1 in $B$, nonnegative portions remain small.
* At 1 in $A$ or 2 in $B$ the same holds for entries later than a sufficiently large polynomial in $h$.
* At 1 in $A$ or 2 in $B$ the upper bound from a small entry at any clock of a word is $t+O(h)$, where $t$ is its local clock. For this last fact use [CrossingCost](../../all_bases/notes/comparison/CrossingCost.md), [SixWindows](SixWindows.md) and [LogarithmicError](../../all_bases/notes/comparison/LogarithmicError.md).

The first fact can be applied on a fixed number of consecutive aligned subblocks whose clock prefixes lower the coefficient enough. All new negative entries are already covered by the reverse estimate. A small initial value at each block gives a small end value, with a change only in the implied constant.

## 2. The path from 9

SixLaunch gives $w=9$ at $i=Q$, with $j=1$ and $p=1$, for $r=1$. Until the next repeat the positive comparison has coefficient 3 on the local clock $t=i-Q$ for $0\le t<5Q$. By [SixHalf](SixHalf.md) its second repeat occurs no later than the input $Q+5P/12+1$. By exclusion II of SixWindows it is strictly later than $2Q+\delta P$, with $\delta=6^{-7}$.

At the reset the phase becomes 2. The state remains small to index $P$: in $[2Q+\delta P,P)$ all aligned prefixes of seven digits have sum at least 3, so the effective coefficient is at most 1 in $B$. In fact the last prefix of sum at most 2 before $P$ begins at $2Q$ and has length $\delta P$. All uses of a seven-digit prefix refer to a block of length $P/6^7$.

At $P$ we have a small input in phase 2 and coefficient 3. On the local clock $u=i-P$ the first nonnegative input is at 0, 1 or 2. The [double addition lemma](SixDoubleExit.md) forces a repeat by the input $2P-1$. By exclusion III of SixWindows this third repeat is at
$$
 u>Q+Q/6+\delta P .
$$
The new phase is 4. If $u<2Q$, every remaining seven-digit clock prefix before $2Q$ has sum at least 3 because the last one of sum at most 2 starts at $Q+Q/6$. Thus the state remains small up to $2Q$ on this local clock. On $2Q\le u<P$ remove the prefix $2Q$. The coefficient becomes 1 since $s(2Q+v)=2+s(v)$ for $0\le v<4Q$. From a small entry, also if the repeat was already in this subinterval, the upper bound is $v+O(h)$. No further repeat occurs before $2P$. The value on arrival there is at most $4Q+O(h)$.

At $2P$ the coefficient is 2 in phase 4. A nonnegative input at local index 0 or 1 satisfies the checkpoint condition $w\ge t-1$, as does the large entry if the first nonnegative input is at 2. Thus [SixShiftExit](SixShiftExit.md) forces the fourth repeat by $3P-1$. It is late because the gap to $P$ is at least $2Q-O(h)$ and each gain before the exit is $O(h)$. In particular the delay exceeds every fixed polynomial in $h$. The new phase is 3. The coefficient-two late bound applies until $3P$, then the coefficient-one bounded case until $4P$. This proves the first column of the table.

## 3. The path from 7

For $r=4$, SixLaunch gives $w=7$ at $i=Q$. Its periodic displacement proves the second repeat at $i=2Q-1$, and at $2Q+1$ we have $w=11$ in phase 3. On the local clock $t=i-2Q$ the coefficient is 2 through $t<4Q$. Apply [SixExit](SixExit.md) with target $P$ and the unit-speed upper bound of Section 1. The comparison stays nonnegative and cannot reach $P$ before the end of this portion. With target $4Q$ its exit theorem also gives an attainment of $4Q$ by the end.

We record how to use a level that was reached earlier. In a local word $x'=F(x)+c-s(t)$, let $X$ be a positive level and $I$ a clock, each a fixed digit times $6^{h-O(1)}$. Suppose $X$ was attained by $I$. On a portion below $X$ after attainment, $z=X-1-x$ satisfies
$$
 z'\le F(z)+s(I-1)-s(X-1)-c-s(I-1-t).
$$
The coefficient before the last cost is bounded. Entries into $z\ge0$ are at most $K+O(1)$ by the clock bound. Thus $z\le K+o(h)$ through $I$, and the original state cannot have become negative on that portion. If the following word begins below $X$, its first two updates have small clock costs after prefix subtraction. An input $X-1-z$ has digit sum at least $s(X-1)-s(z)=K-O(\log h)$ there. Hence it reaches $X$ by local clock 2, with a large excess if it first reaches it at 2. We always stop if the required repeat has already occurred. We will apply this observation three times.

### The third repeat

At $i=P$ the position $w$ is at least $4Q-K-o(h)$ by the observation at $I=X=4Q$. Use $u=i-P$. On entering $w\ge4Q$ at $0\le u\le2$, put $v=w-4Q$. Until the repeat or $u=Q$, the coefficient of $v$ is 7 and the phase is 3. The target for $v$ is $2Q$.

For clarity, $z=v+3$ satisfies
$$
 z'\ge F(z)+4-s(u),\qquad z-u+3\equiv2^u\cdot3\bmod5.
$$
The lower comparison of [SixFast](SixFast.md) therefore brings $z$ to $2Q$ by $Q/3+2$. The extension to the displayed inequality is as in Section 1 of SixHalf: all displacement estimates there are upper bounds. Nonnegativity of $v$ up to this attainment can also be checked directly on the first block. The lower comparison for $v$ from zero at clock 2 has consecutive six-step bounds $55,115,182,227,269,324$ through clock 38. Earlier starts remain nonnegative through 2. After 38 the ordinary targets for $z$ are at least 432, with displacement at most 215, and the targets obtained from a fall have displacement less than the target minus 3 by Section 2 of SixFast. Thus $z\ge3$ is preserved there.

If the attained state only gives $P-3\le w<P$, the next update suffices: $s(w)\ge K-2$ while $s(u)\le K-9$ through $Q/3+2$ for large $h$. The third repeat therefore takes place at an input $u\le Q/3+2$, changing the phase to 1.

### The fourth repeat

Exclusion II of SixWindows prevents another repeat through $u=Q+\delta P$: every new nonnegative portion after the third repeat has coefficient 3, phase 1 and small entry on the clock $u$. We prove that a fourth repeat must occur before $u=P$.

Use the prefix beginning at $u=Q/3$ and ending at $u=Q$. The local coefficient is 1 since $Q/3=2\cdot6^{h-2}$ and the suffix has room for $2Q/3$ clocks. If the third repeat happens just after this prefix begins, start at that reset. Otherwise a nonnegative entry is present at local index 0, 1 or 2 by the signed bound. In phase 1 the inputs at 0 and 1 are checkpoints. At 2 the only possible subdiagonal value is 1. It has outputs $1,0,-3$ at clocks $3,4,5$. On the negative branch of (1) the next output is $K-5$, a checkpoint at 6. Thus SixExit gives attainment of $2Q/3$ by $u=Q$.

If there has been no fourth repeat, apply the observation at the start of Section 3 to this attainment. At $u=Q$ the new coefficient is 2 after subtracting $Q$ from the clock. The level $2Q/3$ is available by local index 2. By [SixTwoThirds](SixTwoThirds.md) at scale $Q$, we reach $2Q$ by $u=2Q$, or the repeat has already occurred.

Next use the same observation with $X=2Q$ at local clock $I=Q$ of this coefficient-two word. Subtract $2Q$ from both $w$ and $u$. The coefficient is 3 and the phase is 1. There is a nonnegative start by local index 2, which stays nonnegative through index 12 unless the target is reached. The scalar lower bounds at 12 from indices 0, 1, 2 are $71,41,41$, respectively, by the rule in SixHalf. Assertion A there at scale $P$ forces attainment of $P$ by local time $5P/12+2$ in the extended comparison. Only the earlier target $P-2Q=4Q$ is needed. Until that target the translation is exact and there are $4Q$ clocks available. Thus the fourth repeat occurs with
$$
 Q+\delta P<u\le 2Q+5P/12+1<P .
$$
Here and below upper times for outputs are decreased by one for the responsible input. The new phase is 2. Every remaining seven-digit prefix of $u$ has digit sum at least 2, hence the upper coefficient on those subblocks is at most 1. This puts the path at $2P$ with a small value.

### The fifth and sixth repeats

At $2P$ use coefficient 2 in phase 2. The first nonnegative input at index 0, 1 or 2 is eligible for SixExit, with the entry at 2 large if needed. Thus the fifth repeat occurs by the last input of the word. The unit-speed bound gives its local input index at least $P-O(h)$. Its new phase is 4. Until $3P$ the remaining inputs have a nonzero leading digit of weight at least 2, making the coefficient at most zero on the last aligned block. Thus the path is small at $3P$.

At $3P$ the coefficient is 1 in phase 4. Every nonnegative start at local index 0 or 1 is a checkpoint, and the entry at 2 is large if needed. SixExit gives the sixth repeat by $4P-1$. Now the phase is 3, bounded at coefficient 1. This proves the second column of the table.

## 4. Equal coordinates at different times

At $4P$ both trajectories are small in phase 3. The remaining coefficient is 0 through $5P-1$, so there are no more repeats on this segment. Set
$$
 t=5P-1-i,\qquad y=-1-w .
$$
On $t\ge1$, (1) becomes
$$
 y'=\begin{cases}
 F(y)-s(t-1),&y\ge0,\\
 y+K-s(-1-y)-s(t),&y<0.
 \end{cases}
$$
Indeed $s(i)=4+K-s(t)$ and $s(i+1)=4+K-s(t-1)$. Its signed phase is
$$
 2^t(y-t+2)\equiv-2^{5P-1}p\equiv1\pmod5 .
$$
At $t=6^{\lfloor K/10\rfloor}$ the magnitudes are $O(h)$, within the starting window of [SixSigned](SixSigned.md). The required assertion is $S_1(5h)$. It follows from Section 4 of [SixIntervals](SixIntervals.md) with its leading digit 5, base exponent $l$ and perturbation $5(h-6^l)=55\le4l$ for large $l$. In particular both $y$ values at zero agree.

At that time $i=5P-1$ and the common physical position is $5P^2+y$. The two step counts measured from the starts in Section 1 are $5P+4$ and $5P+6$, respectively. They differ by exactly two as required. The movement through the proof remains within $6P^2$ for large $h$ since the assigned indices are at most $5P-1$ and $|w|<P$. The suffix supplied by SixLaunch is larger than this. The initial ranges there tend to infinity, so any two prescribed nonzero-label starts belong to one of them and meet. The zero-label theorem completes the proof. $\square$
