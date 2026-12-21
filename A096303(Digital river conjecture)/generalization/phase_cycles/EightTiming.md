# Two necessary repetition times in the remaining octal band

Keep the placement and notation of [EightFifth](EightFifth.md). In the coefficient-five block the input offset is $Z$, $0\le Z\le P+H+o(H)$, and $w_0=P-1-Z$. We use the first value at each clock before an optional repetition. Let
$$
 I=Q+2R,\qquad p=\max(3,\lceil\log_8(H+6)\rceil),\qquad J=8^{2p+10}.
$$
We say that a path is **unresolved** here if it is not covered by the two sufficient ranges in (1) of EightFifth, taking the left cutoff exactly $4L$. In particular
$$
 4L<w_{2Q}<6L-5K_R .
$$
This definition does not imply failure of an eventual meeting.

**Proposition.** For all sufficiently large levels every unresolved path has exactly two repetitions before clock $2Q$. Their input indices are respectively
$$
 R+j,\quad I+k,\qquad 3\le j\le 8(H+5)/7,\qquad 2\le k<J .
$$
In particular $j=O(h)$ and $k=O(h^2)$. The input to the block and the height at $Q$ satisfy
$$
 5Q<w_0<7Q-5H,\qquad 4Q<w_Q<6Q-5H .
$$

There is also a necessary condition throughout the last nonnegative portion of the interval from the first repetition to clock $Q$. For each power $C$ of eight with $2(H+5)\le C\le R$ one must have
$
 7C<w_{R+C}<8C .
$

The restriction on $w_0$ enlarges the directly covered input set in this block to include both $Z\le Q+5H-1$ and $Z\ge3Q-1$ in the allowed range.

## 1. Two time exclusions

Use the cost factor $\gamma>0.88$ of [EightFourth](EightFourth.md), Section 2, with $r=13/14$ and the same comparison residue set. Moving from coefficient 4 to 5 multiplies the local price at fixed effective coefficient by $r$ and multiplies the skipped-cell allowance by $1/r$. Thus the adjusted lower factor is at least $r\gamma$. In units making the clock interval $[0,R)$ cost 1, we have
$$
 r\gamma(r^5+r^6+r^7)>1,\qquad
 \gamma(r^4+r^5+r^6+r^7)>1+r .
$$
The strict inequalities hold already at $\gamma=0.88$. They give the following exclusions with a fixed $\delta>0$, by continuity of the clock mass at the two cuts.

1. At coefficient 5 from height at most $5Q+o(P)$, a hit of $P$ by clock $R+\delta P$ is impossible.
2. At coefficient 4 from height at most $4Q+o(P)$, a hit by $2R+\delta P$ is impossible.

Each may start at any nonnegative clock. In particular the exclusions apply after a reset or to a new nonnegative portion from below. As throughout the octal arguments, negative heights have magnitude at most $H+o(H)$ and resets have height at most $H+5$.

## 2. The repetition after $Q$

On clocks $Q+u$, $0\le u<Q$, the coefficient on nonnegative states is 4. In particular from $I$ through the last input before $2Q$ it is 2 on the clock beginning at $I$. Suppose there is no repetition on this latter interval. Then the coefficient-two test of [EightExit](EightExit.md), Section 1, forces a hit of $6R$ by $2Q$. Indeed a negative input at $I$ gives a nonnegative input by local clock 1 or a large positive one at 2, by the same first-step estimate as in EightFifth. The hit is retained up to an error $H+o(H)$ as in [EightCycle](EightCycle.md), Section 1. Here the complement for a deficit below $6R$ uses $s(6R-1-z)=7\log_8 R+5-s(z)$, and complementing the clock below $P$ gives a fixed reverse coefficient. Thus the state at $2Q$ is too large.

The last repetition in $[I,2Q)$ cannot be at $I$ or $I+1$, since its reset would give exactly the same exit and retention. If it is at $I+k$ with $k\ge J$, all subsequent nonnegative heights are polynomial in $h$. On the local clock at $I$ divide into length-$J$ blocks. The nonzero prefixes lower the coefficient to at most 1, so the floor $8^p$ in EightExit, Section 2, applies successively from the reset. All fresh entries fit this floor. This contradicts $w_{2Q}>4L$. We have proved the second time window.

Since $J=o(P)$, exclusion 2 rules out any preceding repetition on $[Q,I+k)$ and forces $w_Q>4Q$. On the other hand if $w_Q\ge6Q-5H$, then $6Q$ is attained within nine steps. While below $6Q$ the local deficit $z$ updates by $F(z)-H-2+s(u)$ since $s(6Q-1-z)=H-2-s(z)$. At $6Q$ the local excess has coefficient 10 up to $P$, so the unrestricted speed-eight estimate in [EightGate](EightGate.md), Section 1, gives the remaining $2Q$ by $2R$ on the local clock. As in EightFifth, a target twice a power is allowed by the same highest-digit proof. This would give a repetition before $I$. Hence $w_Q<6Q-5H$.

## 3. The first repetition

In the interval $[R,Q)$ use local clock $t=i-R$ and coefficient 4. If no repetition occurs in that interval, an input at $R$ starts the speed-eight comparison at $t=0,1$ or 2, with the usual allowance for an initial negative value. It forces attainment of $7Q$ by local clock $7R+2$ by Section 1 of EightFourth. The target clock $7R$ is a multiple of 64. The same assertion holds after a last reset at $t=0,1$ or 2. For a possible two-step extension beyond $Q$ the true clock prefix changes, but we can continue the auxiliary comparison at coefficient 4 for these two steps. This requires only $O(H)$ gain above the value at $Q$. If the target was reached before $Q$, retention again gives at least $7Q-H-o(H)$ at $Q$. Both conclusions contradict $w_Q<6Q-5H$. Thus there is a last reset in $[R,Q)$ at $R+j$ with $j\ge3$.

Use the last nonnegative portion ending at $Q$, which exists since $w_Q>4Q$. Its initial local clock $j'$ is at least $j$ and its entry is at most $H+5$. Let $C\le j'<8C$ be the bracketing power of eight. Suppose $7C\ge H+5$, so $C$ tends to infinity. On $C\le t<8C$ delete the prefix 1. The nonnegative comparison has coefficient 3. The proof of Section 3 of EightFourth at scale $64C$ shows that from height at most $7C$ the peak through local clock $7C$ is less than $23C$ for all sufficiently large $C$, since $64\cdot177/512<23$. The same bound applies from a later starting clock. This argument propagates to the next power since $23C<7(8C)$. Apply this bound successively through the power $R$, stopping the final interval at $t=7R$. All input clocks before that endpoint obey the coefficient-four rule. The bound is uniform in the number of intervals because the conclusion $23C$ fits the next allowance, and all the powers are above the same fixed threshold. This gives $w_Q\le23R<4Q$, a contradiction. Hence $7C<H+5$ and $j\le j'<8(H+5)/7$.

Exclusion 1 now implies that $R+j$ was the first repetition, and that $w_0>5Q$. For $w_0\ge7Q-5H$ the same recovery as in Section 2 reaches $7Q$ within nine steps, and coefficient 12 on its excess forces the remaining $Q$ by $R$. This contradicts the first repetition time and proves the other bound.

For the further necessary condition, $j'<2(H+5)$ places each indicated $C$ in the last nonnegative portion. If $w_{R+C}\le7C$, the same successive bound through $7R$ is a contradiction. If $w_{R+C}\ge8C$, use the moving targets of EightFourth from this aligned checkpoint. In detail, either the target $7Q$ is already attained or one follows the level $8C$ up to local clock $C+2$. A fall there invokes the new target rule at a multiple of 64 and recovery by its clock plus two. Otherwise the ordinary advance to $8(C+64)$ starts at $C+2$. Thus $7Q$ is attained by clock $7R+2$ in the auxiliary comparison, again impossible by retention or the bound on two final gains. $\square$

The remaining task is to rule out these two short delays occurring together, or to join the resulting offsets by another argument.
