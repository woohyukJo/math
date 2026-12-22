# Upper bounds from a single delay inequality

The [Lean reduction](../../classification/lean/Classification/OctalLaws.lean) separates the first three block transfers from the remaining task in the last block. The latter is a delay inequality, denoted by `DelayLaw` below. The reduction is verified. The [delay inequality](LeanDelay.md) has since been proved. The preceding transfers are hypotheses.

## 1. Local comparison and hypotheses

Let $s=s_8$, $F(x)=x+s(x)$ and $a=1$ or $2$. A comparison with coefficient $c-d$ is a finite path of nonnegative values satisfying
$$
 x_{i+1}+s(i)+d\le F(x_i)+c,\qquad
 q_{i+1}\equiv2q_i\pmod7,\qquad q_i=i+1+d-x_i-c\bmod7 .
$$
Require $q_i$ in $(3,6,5)$ for $a=1$ and $(1,2,4)$ for $a=2$. These are the physical labels. The exact comparison satisfies both conditions. The [path formalism](../../classification/lean/Classification/OctalTrack.lean) also admits inequalities obtained by stripping off common prefixes.

**Delay hypothesis.** For $k\ge10$ set $V=8^k$ and $T=4097\cdot8^{k-5}$. For $c=a,d=0$, every such path beginning at any time with height at most $8^{k-7}$ has height strictly below $V$ at every subsequent time through $T$, including the initial time if it is in range.

**Entry hypothesis.** Put $P=8^h$, $H=7h$ at the octal placements. For sufficiently large placement parameter $l$, after the preceding three physical blocks the offset $u$ at entry to the final block satisfies
$$
 8u\le9H\quad\text{or}\quad P\le u+8^{h-8}.
$$
The earlier [first-passage theorem](../all_bases/common/LeanClock.md) already gives $u\le P+H$. In particular a polynomial allowance at the right end would suffice.

With both hypotheses for each cycle, the full octal classification follows for every fixed external drift.

## 2. Finite bounds

For $z<8192$, the maximum of $F(y)$ over $0\le y\le z$, $y\equiv z\pmod7$, is the larger of $F(z)$ and $F(t)$, where
$$
 t=\max(0,z-7(\lfloor (z\bmod512)/7\rfloor+1)).
$$
Within a 512-block, $F$ is nondecreasing along a fixed residue, by prefix removal and the three-digit monotonicity lemma. The point $t$ is the last eligible point of the preceding block when that block exists. Inputs in still earlier blocks are too far below $z$ to catch up with a digit sum at most 35. This proves the [two-candidate formula](../../classification/lean/Classification/OctalEnvelope.lean).

At clock $i$ and phase $q_i$, replace the previous bound by its maximum with the entry floor and round down to the prescribed residue. Evaluate the two candidates and apply the clock cost. The [kernel checker](../../classification/lean/Classification/OctalEnvelopeCheck.lean) processes all twelve paths, starting with each of the three phases for each coefficient on each cycle. The bounds hold for a fresh input at any time. Indeed doubling is invertible modulo 7 with inverse 4, so every eligible entry phase occurs in a tested schedule.

| Coefficient | Entry floor | Length | Peak bound | Final bound |
|---|---:|---:|---:|---:|
| $a$ | 120 | 4096 | 8191 | 4095 |
| $a-1$ | 140 | 4096 | 1200 | 133 |

The second endpoint bound applies after at least one step. For an additional cost $d$, translate by $\delta=d\bmod7$. If the final value is at least $\delta$, then so was each earlier one, by $s(x)\le x$ and $a-1\le1$. Subtracting $\delta$ preserves phase and gives a valid upper comparison at coefficient $a-1$ because $s(x+\delta)\le s(x)+\delta$. Thus with arbitrary extra cost we have peak at most 1206 and return to 140. These bounds concatenate on all longer powers. See [translation](../../classification/lean/Classification/OctalShift.lean), [scan correctness](../../classification/lean/Classification/OctalScan.lean) and [concatenation](../../classification/lean/Classification/OctalBlocks.lean).

## 3. Raising the entry floor

At coefficient at most $a-1$, for $p\ge3$ an entry bound of $8^p$ implies peak at most $2\cdot8^{p+4}$ and return to $8^p$ at time $8^n$ for $n\ge2p+10$. It suffices to work at equality in the length condition.

Write $b=p+4$. For $p\le15$ take blocks of length $L=4096$. The first block cannot reach $8^b$ since $8^p+(7b+1)L<8^b$. In each later block the excess above $8^b$ gains one digit of position weight and loses at least one digit of clock weight. Each crossing from below injects height at most $7b\le140$, so Section 2 applies.

For $p\ge16$ set $t=\lfloor(p-7)/3\rfloor$ and $L=8^{2t+10}$. Then $3\le t<p$, $7b+1\le8^t$, $3t+10\le p+3$. Hence $8^p+(7b+1)L<8^b$. The same argument uses induction at floor $8^t$ and peak $2\cdot8^{t+4}<8^b$. In both cases the final $2\cdot8^b$ inputs have clock cost at least $7(b+1)$ and position digit sum at most $7b+2$, so every step strictly decreases. This proves return. The [peak lemma](../../classification/lean/Classification/OctalPeak.lean) handles arbitrary entry clocks and the [floor theorem](../../classification/lean/Classification/OctalFloors.lean) implements this induction.

## 4. From delay to the last interval

For $V=8^k$, the delay hypothesis excludes a crossing by $T$. All remaining aligned clock prefixes of length five have sum at least two. The excess over $V$ therefore has coefficient at most $a-1$ and injection height at most $7k$. If $k\le20$ use Section 2. Otherwise set $p=\lfloor(k-15)/2\rfloor$ and apply Section 3, since $7k\le8^p$ and $2p+10\le k-5$. The excess peak is less than $8^t$, with $t=4$ in the first case and $t=p+5$ in the second, and $2t+1\le k$. In the last $8^t$ steps any output above $V+7k$ requires a strict decrease. This gives a peak at most $2V-8193$ and final height at most $V+7k$. See [OctalWordBound](../../classification/lean/Classification/OctalWordBound.lean).

Use the seven words of length $V$ from $P-8V$ to $P-V$, in descending order of $k=h-1,\ldots,10$. At word origin $J$ the translated excess over $J$ still has coefficient $a$. For a crossing from below, $s(x)\le7h$ and $s(J)\ge7h-7(k+1)$ give injection at most $7k+8\le8^{k-7}$. The preceding final bound fits too. Thus every prefix through clock $P-8^{10}$ has height below $I=P-8192$ and the value at that clock is at most $P-8^{10}+70$.

From there use 4096-words with floor 120 and coefficient $a$. The peak bound 8191 prevents reaching $I$ before the last such word. The endpoint bound 4095 gives a height below $I$ at time $I$. The height stays below $P$ throughout. These are the three estimates required in [LeanWait](LeanWait.md). See the [descending induction](../../classification/lean/Classification/OctalCascade.lean) and [final strip](../../classification/lean/Classification/OctalEndgame.lean).
