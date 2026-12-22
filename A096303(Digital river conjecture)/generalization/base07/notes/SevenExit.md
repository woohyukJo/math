# Exact first passage at coefficient one in base seven

Write $s=s_7$, $F(x)=x+s(x)$ and $P=7^h$. On the increasing clock use
$$
 v_{i+1}=F(v_i)+1-s(i),\qquad v_i-i\equiv(-1)^i p\pmod6,\qquad p=2,4. \tag{1}
$$
A checkpoint is an input with $v_i\ge i$.

**Theorem.** Start at a checkpoint with index and height bounded by a fixed polynomial in $h$. For sufficiently large $h$, the first output at least $P$ is given by
$$
 \begin{array}{c|cc}
 p&\text{output index}&\text{value}\\\hline
 2&P-228&P+4\\
 4&P-186&P+8
 \end{array} \tag{2}
$$
There is no negative output before this passage. In particular the two phases have different exact passage times even though they have the same critical coefficient and speed.

The proof reduces the approach to the target to two final blocks of 343 steps. The input heights on these blocks are controlled on both sides, so only seven possible displacements need to be checked in the final calculation. The [terminal application](SevenTerminal.md) uses the resulting fixed difference of 42 steps.

The [Lean version](LeanSevenExit.md) gives explicit hypotheses $h\ge8$ and $i\le x_i<7^{h-4}$, with a cell calculation for the delay.

## 1. Large blocks

For $r\ge7$ put $L=7^r$. In this section allow the upper inequality in (1) with the same phase rule and fresh entries of size at most $6r+6$. We claim
$$
 v_L\le L+6r,\qquad \text{peak}<2L \tag{3}
$$
on any present states in $[0,L]$. For $r=h-1$ we may allow any initial entry of polynomial size in $h$ instead, for sufficiently large $h$.

To see the delay before a first attainment of $L$, use [SevenCost](SevenCost.md) with weight parameter $w=6/7$ and $\Lambda=\sum_{j=0}^6 w^j$. Its jumps again apply, since the maximum allowed increases alternate between 3 and 5 modulo 6. Now the coefficient is one, so the cost in (2) there of a positive jump is at most $w$ times the weighted clock cost. Specifically the full allowed increase $l$ gives cost $w^{s(x)+2-l}$ times its alternating factor, with $l=s(x)+1-s(i)$.

The contribution to $C$ at entry is at most $(5/4)\Lambda^{r-4}$ since $6r+6<7^{r-4}$ and the single-step bound has multiplier $5/4$. The same size condition holds for the first polynomial entry at the largest scale. By (3) of SevenCost, attainment of $L$ therefore requires clock cost at least
$$
 \frac{1}{w}\left(\frac{201}{200}-\frac{5}{4\Lambda^3}\right)\Lambda^{r-1}
 >1.15\Lambda^{r-1}.
$$
Up to clock $L/7+L/343$, the available cost on the preceding steps is at most
$$
 (1+w/\Lambda^2)\Lambda^{r-1}+1<1.05\Lambda^{r-1}.
$$
Indeed the two aligned clock blocks have those unmodified masses and each alternating correction has absolute value at most $1/14$. Thus the indicated attainment cannot yet occur.

On the rest of the clock split into blocks of length $L/343$. Their high prefixes have digit sum at least 2. The excess over $L$ on a nonnegative portion has coefficient at most $2-2=0$ in the local clock, as long as this excess is less than $L$. Entries from below are at most $6r$ by $F(L-1)=L-1+6r$. Use $H_r,B_r$ from [SevenDelay](SevenDelay.md), Section 1. The peak and return in [SevenHand](SevenHand.md) apply with this floor on every block since $r-3\ge4$ and, for $r\ge21$, $r-3\ge 2l+1$ for the exponent $l$ there. Thus the excess has peak at most $B_r<L$ and the chart is valid.

For $7\le r\le20$, in the last 343 steps the clock sum is at least $6(r-3)\ge24$ while the sum of an excess at most 411 is at most 18. Its gain is at most $18+2-24=-4$, so an old nonnegative portion cannot persist and the output is at most the injection bound. For $r\ge21$ use the last $7^{l+1}$ steps. The sum of the excess is at most $6l+1$ and the clock sum at least $6(r-l-1)>6l+3$. This gives the same conclusion by strict decrease and $B_r\le2\cdot7^l$. This proves (3).

## 2. Descending to 343 clocks

Use successive scales $r=h-1,h-2,\ldots,7$. For each $L=7^r$ take the six blocks of length $L$ from $P-7L$ through $P-L$. In each block beginning at $I$, the excess $v-I$ when nonnegative satisfies the translated upper rule (1) by subadditivity. The phase after translation is again 2 or 4. At $I>0$ an entry from below in the block has height at most
$$
 6\nu_7(I)-1\le6r+5.
$$
Indeed $s(I-1)=s(I)-1+6\nu_7(I)$ and $F(I-1)$ is maximal below $I$. For the last assertion use the final block of length $L$ with a fixed prefix. An input farther back cannot be larger after $F$ since $s(I-1)=6h-s((P-I)/L)$ and $s((P-I)/L)<L$.

The preceding end bound in (3) fits the same floor, including at a change of scale. If the excess is absent at a block start, only the later entries need be considered. This proves by induction that no attainment of $P$ has yet occurred, since the peak above the start of each such block is strictly below $2L$.

From $P-7^7$ continue with blocks of length 343 through the clock
$$
 I_*=P-2\cdot343 .
$$
Their starting indices have order at most 7, and the same maximality proof uses $s((P-I)/343)\le24$. The first end bound brought into this portion is 42. In each block use floor 54 for the translated comparison. The following upper calculation gives the seven ends after successive groups of 49 steps, and the largest output within the block.

| Local phase | Ends | Peak |
|---|---|---:|
|2|197, 346, 379, 348, 333, 332, 329|401|
|4|225, 342, 365, 344, 337, 334, 333|400|

Here is a scalar rule to check the two rows. At local clock $t$ round the greater of 54 and the preceding bound down to $x\equiv t+(-1)^t p_{\rm loc}\bmod6$. Start at 54. The next bound is
$$
 \max_{0\le j\le3} F(x-6j)+1-s(t).
$$
All inputs used are below 412, with digit sum at most 18. Smaller eligible arguments cannot improve the maximum. The table justifies reuse of the same floor, and its peak excludes reaching $I_*$ before the block immediately preceding $I_*$. It also excludes reaching $P$ here.

## 3. A lower bound at the final two blocks

Every checkpoint in the theorem forces attainment of $I_*$ by clock $I_*$. We detail the target condition since $I_*$ is not a single digit times a power. In [OrderTwoReturn](../../all_bases/notes/comparison/OrderTwoReturn.md), Sections 4–6, any loss of a checkpoint at a highest differing digit $k$ is repaired around the separating multiple $C$ of $7^k$. If both clock and position are below $I_*$ then $C<I_*$. For $k\le2$ the space up to $C+7^k$ fits since $343\mid I_*$. For $k\ge3$ there are at least 343 places from $C$ to the target. The pre-boundary argument there is unchanged, and post-boundary recovery in base seven takes fewer than 20 steps, well within this room. The highest digit zero causes no loss. Thus the same advancing checkpoint proof applies until the target is attained. The identical argument works for any multiple of 343.

On the block preceding $I_*$, write $j=I_*-1-i$, $u=I_*-1-v_i$. After the first attainment of $I_*$ every entry into $u\ge0$ is at most $15-s(j)$ since $\nu_7(I_*)=3$ and the preceding peak permits $0\le v_i-I_*<343$ above the pivot. A nonnegative $u$ follows
$$
 u'=F(u)-1-s(j)
$$
while $u<343$. For the upper bound begin absent and allow the injection at every step. Write $G(x)=\max_{0\le z\le x}F(z)$, and read $j=342,\ldots,0$ with the upper update $\max(15,G(u)-1)-s(j)$, omitting $G$ for a negative input.

For a group $j=7a+6,\ldots,7a$ the following three lines suffice.

| $s(a)$ used | Initial ceiling | Successive upper values |
|---|---:|---|
|2|18|15,12,11,10,11,12,15|
|1|15|12,11,10,11,12,15,18|
|0|18|17,16,15,16,17,20,27|

The first line also covers greater costs. A group with $s(a)=1$ is preceded by one of cost at least 2. The last line occurs only at the end. This validates $u<343$ and gives $v_{I_*}-I_*\ge-28$. The upper table gives at most $-10$. Parity and the exclusion of multiples of 3 now leave exactly the following list of allowed displacements for our bound:
$$
 -28,-26,-22,-20,-16,-14,-10 .
$$

## 4. Identifying the first output

Use first $I=I_*$, then $I=P-343$. Put $z_t=v_{I+t}-I$. On inputs up to the crossing the rule is
$$
 z_{t+1}=z_t+1-s(t)+
 \begin{cases}
 s(z_t),&z_t\ge0,\\
 17-s(-1-z_t),&z_t<0.
 \end{cases} \tag{4}
$$
For negative displacements this uses order 3. In the first block the digit of $I$ in the 343 place is 5, so positive displacements below 686 have no carry in the prefix. In the last block only displacements below 343 are needed.

Here are the 49-step ends of (4) in the first block. The peak stays below 400, and the minimum is at least $-28$.

| Initial $z$ | Ends |
|---|---|
|$-28,-22$|35, 88, 187, 330, 333, 332, 323|
|$-26,-20$|39, 138, 287, 338, 337, 334, 333|
|$-16,-10$|89, 238, 343, 330, 333, 332, 323|
|$-14$|87, 246, 347, 338, 337, 334, 333|

Subtracting 343 leaves $-10$ at the last block for $p=2$ and $-20$ for $p=4$, since $P-343$ is even. Their seven-step ends up to the last complete group before the crossing are

| $p$ | Ends |
|---|---|
|2|23, 52, 61, 78, 99, 92, 89, 118, 151, 174, 195, 218, 245, 238, 271, 318|
|4|15, 42, 53, 50, 43, 40, 39, 72, 101, 110, 127, 148, 141, 138, 167, 200, 223, 244, 267, 294, 287, 320|

The greatest inputs before the crossings are 338 and 340. At local clocks 115 and 157 the outputs are respectively 347 and 351. Together with the preceding peak exclusions this gives (2). $\square$
