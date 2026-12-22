# An accelerated decimal comparison

> **Historical note.** This speed-ten estimate sharpens [DecimalRanges](DecimalRanges.md). [DecimalThree](../../base10/notes/DecimalThree.md) gives the current proof for residues 3 and 6.

For $F(x)=x+s(x)$ consider
$$
 w_{i+1}=F(w_i)+9-s(i),\qquad
 w_i-10i-1\equiv6(-1)^i\pmod9. \tag{1}
$$
The reference solution is $10i+1$. In particular, the difference from the reference doubles modulo 9.

**Lemma.** Let $E=d10^n$, $1\le d\le9$, $n\ge3$. From any checkpoint $10i+1\le w_i<E$, a value at least $E$ occurs by time $E/10$ without an intervening negative output. The same holds from any nonnegative entry in (1) at $i=0,1,2,3$ below $E$.

**Proof.** For the extra entry clocks and for re-entry to the right of a carry we use just two small lower paths:
$$
\begin{array}{c|l}
\text{Initial clock}&\text{Values}\\\hline
1&5,\ 18,\ 34\\
2&0,\ 7,\ 20,\ 27,\ 40,\ 47,\ 60,\ 67,\ 80,\ 96,\ 118,\ 134 .
\end{array}
$$
The second line includes the smallest entry at 3. The smallest entry at 0 is already 7. Each path reaches the reference by clock 13. This is a valid lower comparison until a checkpoint, since the inputs have the same residue and $F$ is nondecreasing on each residue below 1000.

Now take a checkpoint. If only the units differ from $10i+1$, the gap doubles exactly. Otherwise let $k$ be the highest differing digit, $C$ the next multiple of $10^k$ above $10i+1$, and write
$$
 i=C/10-u,\qquad w_i=C+z,\qquad H=9k,\quad r=C-w.
$$
We have $\nu_{10}(C)=k$, $C+10^k\le E$ and $s(i)=s(C)+H-10-s(u-1)$. Thus the first displacement is
$$
 r'=H-19-F(z)-s(u-1).
$$
Loss requires $r'>10(u-1)-1$, so $k\ge3$. If the checkpoint has not yet returned before $C/10$, all intervening inputs have $r>0$. At $j=u-1$ decreasing, $x=r-1$ obeys
$$
 x'=F(x)-18-s(j),\qquad x\equiv j-1-3(-1)^j .
$$
The injection is bounded by $H-20-s(j)$. In particular $r\le1+A_{-18}(H-2)$ in the notation of [the exit note](../../base10/notes/DecimalExit.md). All formulas can be used up to a first failure of the block bounds.

For $3\le k\le11$ the bound $r\le H-19$ is preserved since $s(x)\le18$ there. At clock $C/10+j$ with $r>0$, the update is
$$
 r'=r+s(r-1)-H-8+s(j). \tag{2}
$$
Thus the first step at $j=0$ gives $r'\le-9$. The congruence gives $-r'-11\equiv3\pmod9$, so this is already a checkpoint.

For $k\ge12$ we use $r\le7H/3$. Here are the details. Let $p=\lfloor\log_{10} H\rfloor$, $Q=10^p$, $a=\lceil H/Q\rceil$ and $P=aQ$. In (3) of the exit note the new coefficient $-18+s(P)$ is negative, so its bound is at most $A_0(B')+8$. For $p=2$, $a\le9$, we may take $B'=16$ since $G(P-1)=P+s(P)+16$. This gives $r\le H+137\le7H/3$. For $p=2$, $a=10$ take $B'=27$, giving $r\le1000+82+9$ by the pivot 10.

For $p\ge3$ take $B'=9(p+1)$ by the digit bound below $P$. Through $p=12$ use $A_0(117)\le172$ from the pivot 100. For $13\le p\le30$ use $A_2(1000)+8<10^{11}$. Thereafter $6\lceil\log_{10}(9(p+1))\rceil\le p-1$, and the power estimate proved before (5) of the exit note applies. Thus the excess in these last two cases is at most $Q/10$. Together with $P\le H+Q$ the stated bound follows.

For the first three positive-input steps of (2) the gain in $-r$ is at least $H-9(p+2)+6$, as $r\le7H/3<10^{p+2}$. Three such decreases exceed $7H/3$ for $H>135$ by $2H>81p+108$. For $108\le H\le135$ use $s(r-1)\le27$ instead, giving $3(H-21)>7H/3$. Hence $r\le0$ by $j=3$.

If that first nonpositive displacement is still below the reference in value, the coordinate $-r=w-C$ follows (1) at the new clock $j$, with the same phase since $C/10$ is even. The small lower paths complete the return. The displacement bounds are strictly below $10^k$ on the left, and on the right the values before a checkpoint lie below $10j+1$ in local coordinates. All returns therefore occur before the next block boundary, since $13<10^{k-1}$ for $k\ge3$. Advancing through the checkpoints proves the lemma. $\square$

## Crossings that start slightly below the translated origin

Here and below $o(k)$ refers to $k\to\infty$. Put $P=10^k$. A useful instance of the lemma occurs when $v$ in [the two-range comparison](DecimalRanges.md) begins at
$$
 8P-9k-o(k)\le v_0<9P.
$$
It reaches $9P$ by clock $P/10$. Indeed while $v<8P$ the deficit $r=8P-1-v$ has
$$
 r'=F(r)-9k-8+s(i).
$$
There are at most two such steps, since a surviving first output is $o(k)$ and the next one is negative. For $8P\le v<9P$ the value $w=v-8P$ satisfies (1), including its phase. The early-entry clause applies.

The same reasoning works at the next scale $Q=P/10$ for $x'=F(x)-s(i)$ in phase $x-i-1\equiv6(-1)^i$. From
$$
 9Q-9k-o(k)\le x_0<P
$$
it reaches $P$ by $Q/10$. Indeed the deficit $r=9Q-1-x$ below $9Q$ now satisfies $r'=F(r)-9(k-1)-8+s(i)$, again giving entry by time 2. The excess over $9Q$ satisfies (1).

## A sharper displacement when a decimal block ends

In both [DecimalExit.md](../../base10/notes/DecimalExit.md) and [DecimalDiagonal.md](../../base10/notes/DecimalDiagonal.md), consider a checkpoint continuation as in those proofs, up to a clock $m10^k$ with $m$ a fixed digit, and with target at most $9\cdot10^k$. Suppose it has not exited by that clock. Its value there is at least
$$
 m10^k-9k-o(k).
$$
Indeed the lag at a checkpoint is nonpositive. A one-digit return costs at most 11. During longer recoveries, the first displacement is at most $9k$, and the later pre-boundary displacements $r$ have $r-1$ bounded by the unrestricted reverse comparison $R_0(9k)$: both coefficients are nonpositive and new injections are at most $9k$. The post-boundary part lasts at most 12 steps with individual increases of the lag bounded by $O(\log k)$ whenever the displacement is positive, by the local formulas. The small repairs have bounded lag. Now apply $R_0(9k)=9k+o(k)$ from [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex). In particular the upper range in (2) of the two-range lemma improves to $[8P-9k-o(k),9P)$, justifying the first application above.
