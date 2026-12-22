# Meeting classes in base eight

Write $s=s_8$ and $T_e(x)=x+s(x)+e$ with $e\ge0$ fixed and $x\ge0$, $x+e>0$. Two starts meet when forward iterates agree, allowing different iteration counts.

**Theorem (proof candidate).** Two starts $x,y$ meet exactly when the residues of $x+e$ and $y+e$ modulo 7 belong to the same one of
$$
 \{0\},\qquad\{1,2,4\},\qquad\{3,6,5\}.
$$
In particular $R_8(e)=3$ for every fixed $e$.

This is a proof with finite integer calculations, pending independent mathematical review and Lean formalization. The computations cover local comparisons and charges. They are not a test of all starts up to some cutoff.

## 1. Proof structure

Doubling the shifted residue at each step proves necessity, and all three cycles occur. The [zero-label theorem](../../zero_cycle/notes/AlignedZero.md) gives sufficiency on $\{0\}$. [EightCycle](EightCycle.md) gives it on $\{3,6,5\}$, using comparison coefficients $4,3,2,1$. Here we complete the remaining case $\{1,2,4\}$ using coefficients $5,4,3,2$ before the final change of drift. Each nonzero label has its own choice of the distant boundary. The negative of the physical residue occurs in the comparison, so the present comparison phases are $3,5,6$.

The common final construction in [EightTerminal](EightTerminal.md) uses two different digit sums within a suffix. Three paths with different first passage times acquire different offsets. At a prescribed large carry, the new drift makes the three paths agree in a single orbit. For the present label the additional numbers of steps are $26,7,0$. [EightExit](EightExit.md) proves the first passages from the permitted early entries, and [EightGate](EightGate.md) treats the preceding block.

## 2. The block of coefficient five

Use the parameters $a=2$ of EightTerminal. Thus $h$ tends to infinity along the prescribed sequence,
$$
 H=7h,\qquad P=8^h,\qquad Q=P/8,\qquad R=P/64,\qquad L=P/512 .
$$
The prefix $M=N8^\tau-1$ satisfies $s(M)+e=P-H-2$, with $\tau$ tending to infinity. Take $N$ of least value having the required digit sum. The blocks of width $P^2$ with prefixes $M-3,M-2,M-1,M$ have respective comparison coefficients $5,4,3,2$. Their local drifts are $P-H$ minus the coefficient. The final block, of prefix $M+1$, uses the new drift in EightTerminal.

Every permitted start below $(M-4)P^2$ reaches this cutoff with overshoot less than $P^2$ at large levels. Indeed the digit length up to it is $O(P)$ by the choice of $N,\tau$. In the next interval the drift is $P-H-6$ and the suffix digit sum is at most $2H$. Thus the first arrival in the block of coefficient 5 has offset at most $P+H$. This is the whole input requirement of [EightFifth](EightFifth.md).

In this block the relative position is $(i+1)P-1-w_i$, and the nonnegative step gives $F(w_i)+5-s(i)$ where $F(v)=v+s(v)$. A tentative value at least $P$ is reduced by $P$ and the input clock repeated. Use the first state at each index when needed. [EightFourth](EightFourth.md) and EightFifth send the orbit to the common point unless
$$
 4L<w_{2Q}<6L-35(h-2). \tag{1}
$$
We show this exception is impossible.

## 3. The contradiction

Suppose (1) holds. By [EightTiming](EightTiming.md) the first repetition has input index $R+j$, where $3\le j\le8(H+5)/7$, with no further repetition through arrival at $Q$. We have $4Q<w_Q<6Q-5H$. Use the last uninterrupted nonnegative portion ending at $Q$. In the local clock $t=i-R$ write $x_t=w_{R+t}$. This portion begins at $j'\le8(H+5)/7$ with height at most $H+5$, as proved in Section 3 of EightTiming. For $j'\le t<7R$ the rule is
$$
 x_{t+1}=F(x_t)+4-s(t),\qquad x_t-t+3\bmod7\in\{3,5,6\}.
$$
The prefix identity is $s(R+t)=1+s(t)$. In particular this portion contains clock $R$ and satisfies
$$
 x_R>7R
$$
by the necessary condition in EightTiming. Equivalently, if $x_R\le7R$, removing the next clock prefix 1 gives coefficient 3 through clock $7R$ and the bound $x_{7R}\le23R<4Q$ of that note.

On the other hand the path through clock $R$ avoids every checkpoint of [EightLag](EightLag.md), equation (1). Indeed suppose some $x_t\ge8C$ at $C-64\le t\le C+2$ for a positive multiple $C\le R$ of 64. Begin the moving-target proof of EightFourth, Section 1, at that already attained target. Wait for clock $C+2$ if necessary. A fall before that clock adopts a target at least as large and the same two-step recovery applies. From the attained target at its clock plus two one advances by 64 in the target clock, so the auxiliary coefficient-four comparison must attain $8\cdot7R=7Q$ by clock $7R+2$. If it has already attained $7Q$, use that hit. An attainment by $7R$ gives $w_Q\ge7Q-H-o(H)$ by retention. An attainment on either of the two extra auxiliary steps requires $w_Q\ge7Q-O(H)$ since the gains there are $O(H)$. Both contradict the strict upper bound on $w_Q$.

Now $R=8^{h-2}$ and
$$
 H+5=7(h-2)+19\le J_{h-2}.
$$
The lag theorem applies from $j'$ through $R$ and gives $x_R\le7R$, the desired contradiction. Thus every input from the cutoff is covered. Since the cutoffs tend to infinity, any two fixed starts on the remaining label reach a common point at a sufficiently large level. This proves sufficiency on all three labels. $\square$

## 4. Reproducing the finite parts

Run the following scripts from this directory with Python. They use only the standard library.

| Script | What it checks |
|---|---|
| [verify_eight_terminal.py](verify_eight_terminal.py) | The finite terminal word and the six residual paths. Use `--direct` to also check the full octal arithmetic at one level. |
| [verify_eight_exit.py](verify_eight_exit.py) | Aligned exits, reverse bounds, costs, and the last approach. |
| [verify_eight_gate.py](verify_eight_gate.py) | Delayed entry and two weighted passage inequalities. |
| [verify_eight_early.py](verify_eight_early.py) | Early passage and lag comparisons for the first nonzero cycle treated. |
| [verify_eight_window.py](verify_eight_window.py) | Cell costs and digit inequalities for that cycle. |
| [verify_eight_fourth.py](verify_eight_fourth.py) | The larger-offset range and the coefficient-four timing test. |
| [verify_eight_fifth.py](verify_eight_fifth.py) | Acceleration and transfer tests for the remaining cycle. |
| [verify_eight_lag.py](verify_eight_lag.py) | The finite lag induction, including the twelve inequalities for large scales. |

The proof uses the estimates in the linked notes in addition to the numerical checks. The direct example in the first script is a diagnostic and is unnecessary for the infinite family.
