# Exact first exit at coefficient four in base six

Let $s=s_6$, $F(x)=x+s(x)$, $P=6^h$, $Q=P/6$. Consider
$$
 w_{i+1}=F(w_i)+4-s(i),\qquad
 w_i-i+3\equiv2^i p\pmod5,\qquad p=2\text{ or }3 .
 \tag{1}
$$
Start at index 0, 1 or 2 with a nonnegative value of size $O(h)$. For all sufficiently large $h$, the **first** value at least $P$ is as follows.

| $p$ | Output index | Value | Index of the responsible input |
|---:|---:|---:|---:|
|2|$Q-13$|$P$|$Q-14$|
|3|$Q-5$|$P+6$|$Q-6$|

The constants are independent of the starting value within the stated bound. The argument first descends through comparison blocks with an upper estimate, then tracks the last two blocks of 216 clocks. [SixLaunch](SixLaunch.md) uses both the exact index and the exact excess.

## 1. Upper bounds at large blocks

Write $L=6^r$, $r\ge19$. On a clock of length $L$ consider the upper inequality of (1), with the same phase requirement at every input and output. Allow restarts at arbitrary clocks up to $5r+13$. We claim
$$
 w_L\le 6L+5r+8,\qquad \text{peak}<7L . \tag{2}
$$
A present endpoint is understood. For the first such block when $r=h-2$, an initial $O(h)$ value is also allowed for large $h$.

Use Section 5 of [CrossingCost](../../all_bases/notes/comparison/CrossingCost.md) with weight $8/9$ and write $\Lambda=\sum_{j=0}^5(8/9)^j$. To reach $6L$ would require crossing cost greater than $0.89\Lambda^r$. The initial cost at an entry $\le5r+13$ is at most $(9/8)\Lambda^{\lceil\log_6(5r+14)\rceil}<0.001\Lambda^r$. Here the exponent difference is at least 16 at $r=19$ and never decreases. The same relative bound holds for any fixed $O(h)$ initial ceiling as $r=h-2\to\infty$. Thus the required clock weight is greater than $0.889(8/9)^3\Lambda^r$, whereas that available through $19L/36$ is at most $0.622\Lambda^r+1$. No such early crossing is possible.

Write the remaining clocks $i=dM+t$, $M=L/36$, $19\le d\le35$, $0\le t<M$. The excess $z=w-6L$ when nonnegative has upper coefficient $5-s(d)\le1$ in clock $t$. Its phase set is still $\{2,3\}$ since the high coefficients preserve the residue convention and $4\mid M$. Every crossing from below injects at most $5r+8$ by $F(6L-1)$ and the added coefficient 4.

Take $r'=\lceil\log_6(5r+13)\rceil$ and use Section 2 of [SixForward](SixForward.md). With $a=8$ for $r'\le7$ and $a=3r'$ otherwise, the length exponent there is $l'=17$ or $6r'+1$. We have
$$
 l'\le r-2,\qquad r\ge2a+3,\qquad 2\cdot6^a<L .
$$
For $r'\le7$ use $r\ge19$. For $r'\ge8$ use $r>(6^{r'-1}-13)/5$. The comparison therefore returns to $6^{r'}$ at each subblock end and its peak stays below $2\cdot6^a$. On the final $6^{a+1}$ steps the original clock costs are at least $5(r-a-1)$, and the digit sum of the excess is at most $5a+1$. Its gain is at most $5a+1+5-5(r-a-1)\le-1$. Consequently an old excess must end, and fresh ones leave at most $5r+8$. This proves (2).

## 2. Approaching the last 432 clocks

For $I$ a multiple of $L$, use $w-6I$ at local clock $i-I$ on the interval $I\le i<I+L$. Subadditivity gives the same upper comparison, preserving $p$ when $4\mid I$. A crossing from below has size at most
$$
 5\nu_6(I)+7 \qquad(I>0).
$$
To verify this for all our blocks, write $Q-I=mL$. For large blocks $1\le m\le6$, and for the length-216 blocks $m\le6^{16}$. Thus $s(m)\le80<6L$. For $1\le d\le6L$ we have
$$
 s(6I-d)=5h-s(m)-s(d-1)
$$
by complementation below $P$. For larger $d$ use $s(6I-d)\le5h$ when $6I-d\ge0$. It follows that $F(6I-1)$ is the maximum below $6I$. Substituting $s(6I-1)=s(I)-1+5(\nu_6(I)+1)$ and $s(i)=s(I)+s(i-I)$ proves the entry estimate.

For $r=h-2,h-3,\ldots,19$, use the five consecutive blocks of length $L=6^r$ from $Q-6L$ to $Q-L$. Each starting index $I>0$ has $\nu_6(I)\le r+1$. The entry estimate is therefore within $5r+13$. The previous end bound is also within this floor, since the preceding block length is $L$ or $6L$. The first block begins at zero. This proves the successive bounds (2) down to $Q-6^{19}$. In particular all positions so far are below $P$, as every such block ends at least $L$ clocks before $Q$ and the peak above $6I$ is less than $7L$.

For the remaining approach to $I_*=Q-432$ use blocks of length 216. Their crossing estimate is at most $5\cdot19+7=102$, and the first end bound from above is $5\cdot19+8=103$. Use a common floor 110 for the translated upper comparison. The table gives the output excess **above $6t$** at the local clocks $t=6,12,\ldots,216$. Each line continues the preceding one for that phase.

| $p$ | Clocks through | Six-step ends |
|---:|---:|---|
|2|72|125, 154, 150, 149, 145, 134, 165, 184, 190, 194, 200, 209|
|2|144|225, 234, 240, 254, 260, 244, 260, 279, 305, 309, 300, 294|
|2|216|315, 344, 335, 304, 260, 219, 210, 184, 140, 99, 65, 29|
|3|72|129, 160, 159, 160, 159, 160, 189, 190, 194, 200, 209, 225|
|3|144|234, 240, 254, 270, 274, 265, 289, 305, 334, 330, 329, 325|
|3|216|359, 370, 339, 305, 274, 230, 214, 185, 154, 110, 64, 20|

Here is the scalar calculation. At local input $t$ take the larger of the preceding translated ceiling and 110, starting at 110. Round it down to $v\equiv t-3+2^t p\bmod5$. Use $\max_{0\le j\le4} F(v-5j)+4-s(t)$ as the next ceiling, subtracting $6(t+1)$ only for display. All inputs are below $6^5$ so the digit sum is at most 25, and arguments 25 or more below $v$ cannot improve $F(v)$. The peaks of the displayed excess including intermediate outputs are 360 and 388. This verifies the floor propagation and gives
$$
 w_{I_*}\le6I_*+29 .
$$
There is no earlier attainment of $6I_*$ before the last of these length-216 blocks, since the peak allowance 388 is less than $6\cdot216$.

## 3. The input at $I_*+2$

By [SixFast](SixFast.md), $6I_*$ is attained by $I_*+2$. We must check that a fall cannot leave the trajectory below it there. Write $I=I_*$. For $I-216\le i<I$, $i=I-u$, and $w_i=6I+z\ge6I$, the displacement $r=6I-1-w_i$ satisfies
$$
 r'=9-F(z)-s(u-1).
$$
This uses $\nu_6(I)=3$ and $s(6I+z)=s(I)+s(z)$ for $0\le z<2592$, since $6I=P-2592$. The peak just proved is within that range. If a fall occurs then $0\le r'\le9$. While below the target before $I$, the rule is $r'=F(r)-9-s(u-1)$ and this bound is preserved. At $i=I$ a remaining $r\in[0,9]$ gives $r'=F(r)-23<0$. An input on or above $6I$ at $i=I,I+1$ stays there by the same digit identities.

The upper estimate 29 at $I$ and the next two updates give at most 60 above $6I$ at $I+2$. Indeed an entry from below is at most 22, while an excess up to 29 gives at most 42 and the following step at most 60. We therefore have
$$
 0\le w_{I+2}-6I\le60 . \tag{3}
$$

## 4. The last 432 clocks

Use $i=I+t$ and $w_i=6I+z$. While $0\le z<2592$ and $0\le t<432$ both prefix sums cancel. Indeed $I=Q-2\cdot216$ and $6I=P-2\cdot1296$ leave room for the two final blocks in each coordinate. Thus
$$
 z'=F(z)+4-s(t),\qquad z-t+3\equiv 2^t p\bmod5 .
$$
At $t=2$, (3) gives $2,7,\ldots,57$ for $p=2$ and $1,6,\ldots,56$ for $p=3$. The following are the distinct values of $z-6t$. Equal values can be retained once.

| $t$ | $p=2$ | $p=3$ |
|---:|---|---|
|36|$-21,4,19,34,39$|$-20,5,30,40$|
|72|$4,19,34,39$|$-20,5,30,40$|
|108|$19,34,39$|$-20,5,30,40$|
|144|$34,39$|$-20,5,30,40$|
|180|$39$|$-20,5,30,40$|
|216|$4$|$-20,0$|
|252|$19$|$5$|
|288|$34$|$5$|
|324|$39$|$5$|
|360|$39$|$5$|
|396|$39$|$5$|

For detail, the first block sends the ordered list of twelve initial values to these displacements, retaining repetitions:
$$
 \begin{array}{c|rrrrrrrrrrrr}
 2&-21&4&4&19&19&19&34&34&34&39&39&39\\
 3&-20&-20&5&5&5&5&5&5&30&30&40&40 .
 \end{array}
$$
On blocks starting at $t=36j$ for $1\le j\le4$ the two rows of displacements have the maps
$$
 \begin{aligned}
 (-21,4,19,34,39)&\mapsto (4,19,34,39,39),\\
 (-20,5,30,40)&\mapsto (-20,5,30,40).
 \end{aligned}
$$
They can be computed once at $j=1$: throughout the blocks the local displacement relative to $216j$ is between $-21$ and $259$, and in this range $s(216j+v)-s(j)$ is independent of $j=1,\ldots,4$. For $v<0$ it is $14-s(-1-v)$, for $0\le v<216$ it is $s(v)$, and above that it is $1+s(v-216)$. The same rules apply at $j=7,\ldots,10$. At $j=5$ the maps on the present inputs are $39\mapsto4$ and $(-20,5,30,40)\mapsto(-20,0,0,0)$. At $j=6$ they are $4\mapsto19$ and $(-20,0)\mapsto(5,5)$. In each case one uses
$$
 v'=F(216j+v)-216j+4-s(j)-s(t-36j)
$$
for 36 steps starting with the listed displacement, then subtracts 216. All the values of $z$ remain nonnegative. No earlier $z$ reaches 2592.

On the last block at $396$, starting with $39$ and $5$, the displacements at six-step intervals through the last complete group before the crossing are respectively
$$
 (45,54,60),\qquad (9,10,14,20,29).
$$
The largest prior values of $z$ are 2583 at $t=418$ and 2585 at $t=426$, and the next outputs are 2592 and 2598. Since $I=Q-432$, the two output indices are exactly $Q-13$ and $Q-5$. This proves the table at the start. $\square$
