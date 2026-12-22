# Feeding the terminal carry from the preceding block in base seven

Let $h,H,P,B,d,d',M$ be as in [SevenTerminal](SevenTerminal.md) and set $Q=P/7$. Use the prefix $M=N7^\tau-1$ of that note. For large levels $\tau>0$, so
$$
 s(M-1)+e=d-1=P-H-2.
$$
The preceding block of width $B$ therefore has comparison coefficient 2.

**Proposition.** Each nonzero-label orbit entering this preceding block at an offset in
$$
 [0,Q+8H]\quad\text{or}\quad[P-\eta(P)P,\ P+H+o(H)],\qquad \eta(P)=o(1),\ \eta(P)\ge0, \tag{1}
$$
reaches the common point of SevenTerminal. The allowances may be any prescribed functions of the indicated orders. The left interval now has length comparable to the step of the original river in this block.

More generally the same conclusion holds if the first repetition of an assigned row in the proof below takes place at an index $i\le P/49$ or $i\ge Q+\delta P$, for any fixed $\delta>0$, provided the path before that repetition is represented in the stated chart. These are sufficient conditions. No restriction of arbitrary earlier arrivals to (1) is assumed.

## 1. The clock

Write $Z$ for position relative to $(M-1)B$. At clock $i$ put
$$
 Z=(i+1)P-1-w_i .
$$
Begin at $i=0$ with $w_0=P-1-Z$. A single step in this block has the tentative update
$$
 W=\begin{cases}
 F(w_i)+2-s(i),&0\le w_i<P,\\
 w_i+H+2-s(-1-w_i)-s(i+1),&-P<w_i<0 .
 \end{cases} \tag{2}
$$
If $W<P$, advance $i$ by one and set $w_{i+1}=W$. Otherwise replace $w_i$ by $W-P$, without advancing $i$. This is the repetition counted at index $i$. Its reset height is at most $H+2$ by the maximum of $F$ below $P$. On any uninterrupted part the phase is given by $w_i-i+1\equiv-(Z+d-1)\bmod6$ and doubles at each step. After one step the residue is aligned. When an initial input is not aligned we include that step in the first part of the argument explicitly.

The formulas use only inputs inside the block. If the first arrival at its upper boundary is already made with $i=P-1$ and $w_i<0$, stop there. On negative portions $y=-1-w$ satisfies
$$
 y'=F(y)-2-s(P-2-i),\qquad i\le P-2 .
$$
At a fresh entry the height is at most $H$, and the allowed initial negative state has $y\le H+o(H)$. By the reverse estimate in [AnyStride](../../all_bases/notes/comparison/AnyStride.md), all such heights are at most $H+o(H)$. Thus $w>-P$ until stopping. In using the exit lemma of [SevenLate](SevenLate.md) we may provisionally extend (2) one step past an arrival. If that lemma forces a repetition by the last input, the preceding early arrival could not have occurred, since a negative input there cannot repeat the row.

## 2. Early and late repetitions

After a repetition at $i\le P/49$, the reset state is an aligned nonnegative input to (1) of SevenLate at $\epsilon=1$, $B=P$. Hence another repetition occurs by index $P-1$. This further repetition must be late. Indeed from the reset up to it, including all subsequent entries from below, [SevenSpeed](SevenSpeed.md) gives on the nonnegative portions
$$
 w_j\le j+O(H)
$$
including the first output through $P$. No negative input can produce such an output. Thus the further repetition has index at least $P-O(H)$.

After any repetition at $i\ge Q+\delta P$, all subsequent nonnegative portions through clock $P$ have polynomial size in $h$. To see this, on the remainder of the block $Q\le i<2Q$ with local clock $i-Q$ the comparison has coefficient one and all its entries are delayed by at least $\delta P$. On $jQ\le i<(j+1)Q$, $2\le j\le6$, it has coefficient at most zero. The bounds in [SevenHand](SevenHand.md), Section 3, apply successively. Entries from negative inputs and the first reset have size $O(H)$. The phase sets are unchanged up to interchange after each clock translation. This proves the polynomial bound by first crossing and rules out any additional repetition.

The offset of first arrival at the next boundary is therefore in the set (1) of SevenTerminal. Indeed an arrival with $i=P-1$ has offset at most $H+o(H)$ as above. Otherwise at $i=P$ the offset is $P-1-w_P$ with $w_P$ at most polynomial on the positive side, and a negative $w_P$ arising on this last step from $w_{P-1}\ge0$ has magnitude at most $H+1$. This proves the assertion under the general timing conditions.

## 3. Verifying the two sufficient input intervals

For $Z\le Q+8H$ the initial state satisfies $w_0\ge6Q-1-8H$. As long as $w<6Q$ in the first ten steps, the deficit $r=6Q-1-w$ satisfies
$$
 r'=F(r)-H-1+s(i).
$$
In fact $s(6Q-1-r)=H-1-s(r)$ for $r<Q$. Until recovery this gives loss $H-O(\log H)$ per step from a starting deficit at most $8H$. Thus within ten steps we have reached $6Q$, or already repeated. Above $6Q$ the excess follows the rule with coefficient 8 until hitting $Q$. Section 3 of [SevenCheckpoints](SevenCheckpoints.md) gives this hit by clock $Q/7=P/49$, with the unrestricted phase convention there. Hence the early condition in Section 2 holds.

In the other interval $w_0=o(P)$ when nonnegative. The first step gives $w_1\ge2$ in that case, so Section 2 of SevenCheckpoints forces attainment of $P$ by clock $P$. If $w_0<0$, $w_1=H+1-F(-1-w_0)$ is either nonnegative or has magnitude $o(H)$ on the negative side. In the latter case $w_2=H-o(H)$ up to a bounded correction. Thus a checkpoint for coefficient 2 occurs at clock 1 or 2, in an aligned phase. The upper bound of SevenSpeed from this entry is $w_j\le j+o(P)$, including the first hit. This gives the late condition, completing the proof. $\square$
