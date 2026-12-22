# A sufficient upper bound for the decimal descent

> **Historical note.** This descent assumes $B(k)$ and a starting case. [DecimalThree](../../notes/base10/DecimalThree.md) proves the meeting theorem by a different induction.

**Alternative route.** [DecimalThree](../../notes/base10/DecimalThree.md) now proves the meeting theorem on this cycle by keeping the added 1 in the signed map. The argument below concerns an earlier sufficient condition. The separate inequality $B(k)$ remains open here.

We retain the phase 3 in [the physical reduction](../../notes/base10/DecimalReduction.md). This note gives a **conditional** induction step. It isolates a question about the coefficient **two** on a single increasing clock. A starting case for the induction would also be needed.

Let $P=10^k$, $Q=P/10$, $T=9P$. Use the following hypothesis at $k$.

**$B(k)$.** An actual nonnegative run, beginning at any index in $[0,P]$ with value at most $k^4$, of
$$
 b_{i+1}=F(b_i)+2-s(i),\qquad
 b_i-i+1\equiv 6(-1)^i\pmod9
$$
does not exceed $7P$ through clock $P$. A negative output terminates the run.

For a parameter pair $(K,e)$, use the signed word
$$
 y'=\begin{cases}
 F(y)-s(t-1),&y\ge0,\\
 y+K-s(-1-y)-s(t-1+e),&y<0,
 \end{cases}\qquad
 (-1)^t(y-t+2)\equiv3\pmod9 .
$$
Write $S(K,e)$ if all $|y|\le10^{\lfloor K/45\rfloor}$ in this phase at $t=10^{\lfloor K/18\rfloor}$ have a single output at zero.

**Conditional step.** For all sufficiently large $k$,
$$
 B(k)\quad\text{and}\quad S(9k-1,0)
 \quad\Longrightarrow\quad S(9P-1,0)\quad\text{and}\quad S(9P,1).
$$

## 1. A shifted clock

The following slight extension of [DecimalExit.md](../../notes/base10/DecimalExit.md) will be useful. The conclusion remains true if the right side of the update $w'=F(w)-s(i)$ is increased by a nonnegative multiple of 9 constant on each ten-clock block. Such an increase may vary from block to block. We need only initial indices $0,1,2$.

Here are the checks in the original proof. The residue is unchanged. At a long boundary of order $l$ with point $C$, each displacement formula acquires a nonpositive extra term. Keep the same priority rule, with one further stopping condition: if before $C$ the state is at least $C+10^l$, stop that passage at this new checkpoint. This keeps the local formulas valid. For a pre-boundary input $r\le0$, only the injection bound when $r'>0$ is needed. It remains valid without a bound on the size of the added term. For $r>0$ the upper comparison also remains valid, so the first nonpositive post-boundary displacement occurs by time $C+10$ if there has been no earlier stop.

In the short list of pairs $(j,r)$ on the right, a decrease by a multiple of 9 in an output either gives a checkpoint or leads to another pair in the list. For clarity, the additional nonterminal arrows from the nonpositive inputs are
$$
 (5,0)\to(6,-4),\qquad (7,-2)\to(8,-6),\qquad
 (9,-4)\to(10,-8).
$$
At the positive tails only the original successors or earlier checkpoints occur. Thus the bound $C+11$ is unchanged.

A one-digit loss requires the added term to vanish. Hence it vanishes throughout its preceding ten-clock block, including the five predecessor inputs at a possible exceptional loss. The short repairs are unchanged until the first clock in the next block, when an increase can only improve the final recovery. In the predecessor argument write $L$ for the lower end of the exceptional 100-element block. An earlier priority passage with boundary at most $L$ still ends before the five clocks. One with boundary at least $L+100$ could now end early. But if it overlaps the five clocks and finishes by the putative loss, it must end at an inspected checkpoint outside the block. Accordingly there is still a last outside predecessor, and that last predecessor is inspected. If no earlier passage overlaps the five clocks, use the original predecessor argument directly. In either case priority from the last outside predecessor cannot end by the loss, since an early end would be an even later outside value. This proves the extension.

In particular, for $i=Q+j$,
$$
 1-s(Q+j)=-s(j)+\big(1+s(j)-s(Q+j)\big).
$$
The bracket is a nonnegative multiple of 9, constant on ten-clock blocks when $10\mid Q$. This allows a start near a high decimal prefix without assuming equality in digit subadditivity.

## 2. The part where $B(k)$ enters

Use either larger parameter in the conditional step. The initial reduction and reverse comparison in [DecimalRanges.md](DecimalRanges.md) give $y\le T+9k+o(k)$, with every negative state in the portion below of size at most $9k+18$ in absolute value. Write $v=T-1-y$ and $z=y-T=-1-v$.

At $t=10P$ the sharper version of the two-range lemma gives either
$$
 -1\le y\le P+9k+o(k)\quad\text{or}\quad
 8P-O(k^2)\le y\le9P+9k+o(k).
$$
Here the small bound on $v$ in the second case is $P+O(k^2)$ since the forward estimate has peak below $2\cdot10^{2r+3}$ for $r=\lceil\log_{10}(30k)\rceil$ and large $k$.

Use the clock $t=10P-i$ for $0\le i\le P$. In the interior $0\le v<T$ the update is $v'=F(v)+1-s(i)$ in phase 6. For $z\ge0$ it is $z'=F(z)-9k+s(i)$. A negative $y$ resets to a small nonnegative $v$ on the next update.

In the first case there is a negative $y$ by clock $i=Q$. If not already negative, this follows from the first translated application of [the acceleration lemma](DecimalAcceleration.md), starting at $v\ge8P-9k-o(k)$. In the second case we begin with $v\le P+O(k^2)$.

In the first case start immediately after that first reset. In the second start at $i=0$. Until any further negative $y$, the excess $b=v-P$ when nonnegative follows exactly the comparison in $B(k)$, since $s(P+b)=1+s(b)$ for $0\le b<8P$. Its initial value if present is $O(k^2)$ and all later upward entries are at most $9k+1$. Consequently $B(k)$ gives $v\le8P$ through $i=P$. This precludes another negative $y$. **This is the only use of the hypothesis $B(k)$.**

On the subinterval $i=Q+j$ through $i=P$, the interior $v$ follows $v'=F(v)-s(j)$ in phase 6. At $j=0$, if present it is automatically a checkpoint. If $y<0$ at this clock, the reset at $j=1$ is a checkpoint by its residue. If $z\ge0$, its bound $9k+o(k)$ and the excess update give entry by $j=2$. Entry at 1 has residue 5. A surviving $z$ at 1 is $o(k)$, so an entry at 2 is large enough as well. The coefficient-zero theorem now prevents a drop below zero in $v$, and the sharper displacement at $9Q$ from the acceleration note gives, at $t=9P$,
$$
 9Q-9k-o(k)\le v\le8P . \tag{3}
$$

## 3. Reaching the final negative input

Read $t=9P-i$ on $0\le i<T$. Inside $[0,T)$ the variable $v$ now obeys
$$
 v'=F(v)-s(i),\qquad v-i-1\equiv6(-1)^i .
$$
We show that $v\ge T$ occurs by $i=8P+Q$, with no prior negative $v$. If $v_0\ge P$, then $w=v-P$ follows the coefficient-one update in phase 6 starting at a checkpoint. It reaches $8P$ by clock $8P$.

Otherwise (3) and the second translated application of the acceleration lemma give $v\ge P$ by $Q/10$. Until $i=Q$, stop if $v\ge T$. At any intermediate fall below $P$, the deficit $r=P-1-v$ is injected at size at most $9k$. On its nonnegative portions
$$
 r'=F(r)-9k+s(i)=F(r)-9-s(Q-1-i).
$$
Thus $r\le R_0(9k)=9k+o(k)$ by the unrestricted reverse estimate, and $v$ stays nonnegative.

From $i=Q+j$, $w=v-P$ follows the shifted rule of Section 1 until it reaches $8P$. If it starts negative, the preceding bound on $r$ and $r'=F(r)-9k+s(i)$ give nonnegative entry by $j=2$, again at a checkpoint. At $j=0$ or 1 the residue itself suffices, and at $j=2$ a surviving preceding deficit was $o(k)$. The shifted exit with target $8P$ proves the claim.

This upper exit of $v$ gives a negative $y$. It occurs late since (3) leaves a distance at least $P$ and each increment was at most $9k+8$. The reset and all further nonnegative entries of $v$ are of size at most $30k$. By late entry for coefficient zero in [the forward estimate](../../notes/base10/DecimalForward.md), subsequent nonnegative values of $v$ have polynomial size. In particular there cannot be a second upper exit. The positive excess $z$ remains at most $9k+o(k)$ as before.

## 4. Copy of the smaller word

The last exit just proved leaves at least $9P/10$ clocks. Take
$$
 t=9P/100+u,\qquad 1\le u\le10^{\lfloor(9k-1)/18\rfloor}.
$$
Here $s(t-1)=9+s(u-1)$. We have $|z|$ polynomial in $k$, so $y=T+z>0$. The two sides of the pivot give
$$
 z'=\begin{cases}
 F(z)-s(u-1),&z\ge0,\\
 z+9k-1-s(-1-z)-s(u-1),&z<0 .
 \end{cases}
$$
Both $T$ and $9P/100$ are even multiples of 9 for large $k$, hence $(-1)^u(z-u+2)\equiv3\pmod9$. The starting magnitude is below $10^{\lfloor(9k-1)/45\rfloor}$. This is exactly $S(9k-1,0)$, which gives agreement for either larger word. The remaining deterministic updates preserve agreement. $\square$

In particular, a starting case at a sufficiently large $k_0$ and the bounds $B(k)$ on the tower $k_{j+1}=10^{k_j}$ would suffice for the decimal meeting class of 3 and 6. This argument alone establishes neither of these two premises.
