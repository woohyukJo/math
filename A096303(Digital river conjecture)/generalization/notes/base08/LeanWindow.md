# The final 8192 rows in base eight

The two terminal mergers in [LeanOctal](LeanOctal.md) require six specific hits. Here we replace those hypotheses by arrival in a single short interval in each construction. The [kernel checks](../../classification/lean/Classification/OctalWord.lean) and [proof of their meaning](../../classification/lean/Classification/OctalWindow.lean) cover all heights of the two placements. The new interval begins later than the one in [EightExit](EightExit.md), Section 5.

## 1. A short interval in physical coordinates

Set $P=8^h$, $H=7h$, $B=4096$, $I=P-2B$, and $d=P-H-a$. Work in the last block before the carry. The local map is $T_d$. Use $a=1$ for the physical label $(3,6,5)$ and $a=2$ for $(1,2,4)$.

**Theorem.** For any scale of the corresponding construction, a path of the indicated label visiting
$$
 IP+8192+r,\qquad 0\le r\le105,
$$
hits one of the three prescribed positions $(P-t)P-1-w$. The possible $(t,w)$ are $(39,5),(44,7),(47,3)$ for $a=1$ and $(378,5),(405,12),(416,2)$ for $a=2$.

Indeed, at assigned clock $I$ the comparison value is $I-1-r$. Its comparison phase is $a-2-r$ modulo 7. This lies in $(1,2,4)$ for $a=1$ and $(3,6,5)$ for $a=2$, by invariance of the physical label. At local time $i$ encode the comparison value as $P-3B+x$. Thus the initial value of $x$ is $4095-r$. The digit identities for $0\le i<2B$ and $0\le x<3B$ are
$$
 s(I+i)=H-29+s(i),\qquad
 s(P-3B+x)=
 \begin{cases}
 H-30+s(x)&x<B,\\
 H-29+s(x-B)&x\ge B .
 \end{cases}
$$
These follow by complementation in $P$ and in the four low digits. Consequently $x$ advances by $a-s(i)$ plus $s(x)-1$ or $s(x-B)$ according to the branch. The [local step theorem](../../classification/lean/Classification/OctalLocal.lean) proves the physical update even for the step that exits the interval. At an output time $i$ with $x=3B+w$, the physical position is $(P-t)P-1-w$ with $t=2B-i$.

The checker tests all 106 deficits for the relevant phase. At times 64, 512 and 4096 it retains the sets in the table. Each next segment is checked for every member of the preceding set. An early exit cannot pass a test for a later checkpoint. The natural subtractions are checked for underflow.

| $a$ | $i=64$ | $i=512$ | $i=4096$ |
|---|---|---|---|
| 1 | 4143, 4147, 4148, 4211, 4213, 4217 | 4581, 4582, 4584 | 8144, 8161, 8166 |
| 2 | 4150, 4151, 4213, 4218, 4277, 4281, 4346, 4386 | 4596, 4598, 4599, 4690 | 8166, 8175, 8183 |

The remaining three paths per coefficient give the claimed hits. [OctalRun](../../classification/lean/Classification/OctalRun.lean) lifts every successful segment to a sequence of actual iterates. The [independent check](verify_octal_window.py) runs the physical map directly for $h=6,13$, with 15 inputs per signature. At width 4096 instead of 8192, three inputs for coefficient 2 give the extra signature $(2366,12)$ at $h=6$. This is an obstruction to that particular shortening.

## 2. Entering the last block

Let $2H\le M<P$, $h\ge40$. The broad first-passage theorem already guarantees $u\le P+H$ on entry. Assume additionally
$$
 8u\le9H\qquad\text{or}\qquad P\le u+M .
$$
For the first case take one step and use row zero with signed distance $H+a-1-u-s(u)$. In the second case use row zero directly with signed distance $P-1-u$. Both distances lie between $-H-1$ and $M$. The first case uses $8s(u)\le H$ for $u\le2H$.

If the distance is negative, apply the negative update. The output is at least $-H/8-2$ by the same digit bound. If it is still negative, the next step has distance at least 10. Every nonnegative output obtained this way is at most $M$. Thus [OctalEntry](../../classification/lean/Classification/OctalEntry.lean) gives a comparison input $0\le x\le M$ at clock $i=0,1$ or $2$, with $x\ge10$ in the last case. The physical label is read from $i+1+6(x+a)$ modulo 7.

## 3. Remaining estimates

[OctalBounds](../../classification/lean/Classification/OctalBounds.lean) gives a sufficient pair of estimates for each construction, with a common choice of $M$ at each scale.

* The first three blocks must imply the extra entry inequality of Section 2.
* From each allowed comparison input the recurrence $v(j+1)+s(j)=v(j)+s(v(j))+a$ must stay in $[0,P)$ up to clock $I$ and satisfy $I-106\le v(I)<I$.

For comparison with the hand proof, the aligned lower target remains a multiple of $B$. The upper argument in Section 4 of EightExit can use the same length-$B$ blocks for six further blocks, from $P-8B$ to $P-2B$. The six new origins have orders at most 5. The terminal target has order 4, so the ceiling 105 in Section 1 still applies. These earlier estimates remain to be formalized. The final word itself and both changes of coordinates are proved in Lean.
