# Second passage on the base-six branch from 9

Put $P=6^h$, $Q=P/6$, $d=P-5h-4$ and $X(i,w)=(i+1)P-1-w$. The [previous reduction](LeanSixLaunch.md) leaves two physical points. For the one at $X(Q,9)$, the following statement is now verified in Lean for $h\ge96$.

**Second passage.** From $X(Q,9)$ the map $T_d$ reaches $X(I,v)$ with
$$
 2Q+P/6^7<I\le7Q/2+1,\qquad 0\le v\le5h+3,
 \qquad v-I+3\equiv 2^I\cdot2\bmod5 .
$$
The input at index $I$ causes the first reset after $X(Q,9)$. The proof combines the lower deadline and the second of the [three time exclusions](LeanSixGrid.md). The [final Lean module](../../classification/lean/Classification/Six/Half/Second.lean) separates the first-hit statement from the physical reachability statement.

## Three lower bounds

Write $s=s_6$. Use the comparison
$$
 x_{i+1}=x_i+s(x_i)+c-s(i),\qquad x_i-i+c-1\equiv 2^i\bmod5 .
$$
For $T=6^k$, $k\ge3$, each of the following targets is attained by clock $T$, with nonnegative states up to attainment.

| Claim | $c$ | Entry clock | Lower bound at entry | Target |
|---|---:|---|---:|---:|
| A | 3 | 12 | 0 | $3T/2$ |
| B | 3 | 0 through 12 | $T/2$ | $5T/2$ |
| C | 2 | 0 through 12 | $2T/3$ | $2T$ |

For A with $k\ge4$, the smaller target $T$ is attained by $5T/12+2$. The [paired induction](../../classification/lean/Classification/Six/Half/Pair.lean) proves A and B. The [third induction](../../classification/lean/Classification/Six/Half/Third.lean) proves C.

At $T=216$, the inputs for B and C stay above 108 and 144 respectively through clock 12. Below 216 the high digit pays for the difference between $c$ and the clock cost. Above that boundary one step leaves ample room. For each subsequent step, round the current lower bound up to the first eligible residue $z$. It suffices to minimize $u+s(u)$ at $z,z+5,z+10,z+15$ since $s(z)\le20$. The [kernel checks](../../classification/lean/Classification/Six/Half/Base.lean) give deadlines 129, 105 and 94. At coefficient six, an arbitrary eligible entry by clock 12 reaches 432 by clock 74. The speed-six result then gives $6C$ by $C+2$ for every multiple $C\ge72$ of 36.

## Passing from one word to the next

Set $U=T/36=6^n$ with $n\ge2$. Use the levels from [SixLevels](SixLevels.md) and [SixTwoThirds](SixTwoThirds.md). Their common rule is as follows. For a level $X=qU$ and a clock $I=dU$ put $m=n+b$, where $b$ is 0 or 1. The [row test](../../classification/lean/Classification/Six/Half/Row.lean) checks complementation below $I$ and
$$
 s(I-1)+2\le s(X)+c+5m,\quad
 s(I-1)+1\le s(X-1)+c,\quad
 s(I)+5m+2\le s(X-1)+c.
$$
With $f$ the reverse ceiling from the exit proof, the [retention argument](../../classification/lean/Classification/Six/Half/Hold.lean) propagates $X\le x_i+1+f(I-i)$ from attainment until $I$. The first inequality handles a step from above, and the second handles a continuing deficit. At $I$ the deficit $r=X-1-x_I$, if nonnegative, is at most the existing ceiling cap for $m$.

At $I+t$, while still below $X$, the next deficit is bounded by $r+s(r)+t-5m-2$ by the third inequality. For $m=2,\ldots,7$ the [recovery proof](../../classification/lean/Classification/Six/Half/Recover.lean) checks at most six steps. For $m\ge8$ the earlier digit budget bounds the cap by less than six guaranteed gains. This gives re-entry by $I+6$. If the next stage requires a checkpoint at coefficient one or two, only ten lagging inputs need the [additional short computation](../../classification/lean/Classification/Six/Half/Checkpoint.lean).

Each translated piece stops at its first target. The [lifting lemma](../../classification/lean/Classification/Six/Half/Lift.lean) requires digit separation only on the inputs. The proof at local clock 12 in C also uses $s(I)\le c+4$ to handle a large displacement with a carry. At the required point $I=12U$ we have $s(I)=2$. The [independent calculation](verify_six_half.py) reproduces the finite inputs and transition conditions.

## Reading the deadline

In the original comparison from 9 the height is 71 at clock 12. Apply A with $T=P$ and stop at the first output $P+v$ at local clock $t+1$. Then $t\le5P/12+1$ while the exact phase-one exclusion gives $t>Q+P/6^7$. Every preterminal input lies below $P$, so $v\le5h+3$. The shift of the clock by $Q$ adds one to its digit sum on all these inputs. This turns coefficient three into coefficient four in the physical coordinates. The reset keeps $I=Q+t$ and doubles the normalized phase, proving the statement above.
