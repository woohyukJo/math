# The octal delay window for coefficients two and three

With $s=s_8$, $F(x)=x+s(x)$ and $P=8^h$ take nonnegative portions of
$$
 x'=F(x)+a-s(i),\quad x-i+a-1\in\{1,2,4\}\bmod7.
$$
At $a=3$, from an entry at most $5P/512+o(P)$ at any nonnegative clock there is no hit of $P$ by $P/4+8^{-5}P$ for large $h$. The claim applies separately to any fresh entry. The proof uses a [finite cost calculation](verify_eight_window.py) and the translated last passages of [SevenWindow](../../base07/notes/SevenWindow.md).

## 1. Interval costs

Write $f$ for any limiting record, $g$ for the last passage function on $[f(0),f(T))$, and $S$ for digit sum of terminating expansions as in [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md). The local upper bound below coefficient one in [EightExit](EightExit.md) is linear in the entry height. Thus the last passage theorem, with both high prefixes subtracted and residue preserved modulo 7, gives termination and
$$
 S(8g(y))\le S(y)+a-1 .
$$
The mass $M_r$ of [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md) satisfies
$$
 M_r(8g(y))-M_r(8g(x))\ge k\big(M_r(y)-M_r(x)\big)\qquad (x<y)
$$
with $(r,k)=(5/6,21/20)$ at coefficient 2 and $(7/8,51/50)$ at coefficient 3.

For coefficient 2 use Section 3 of [EightGate](EightGate.md). Its cell inequality applies on each interval from $x$ to $y$ by retaining only the uninterrupted crossings of the intervening cells from clock $g(x)P$ through $(g(y)+\epsilon)P$. The bad-cell fraction bound is unchanged on each fixed aligned interval by factoring out the fixed high digits, then on arbitrary intervals by continuity, exactly as in SevenWindow. Normalize by $L^{h-1}$ with $L=\sum_{j=0}^7r^j$ and use $M_r(8u)=LM_r(u)$.

For coefficient 3 the spatial cell size is again 4096 and the entry allowance is 40. Keep the same bad-cell and skipped-cell formulas with $r=7/8$. Replace the clock word length by 512 and bin width by 128, giving 32 bins. Use **exact** dynamics within each word. The maximum over smaller inputs at each step of EightGate would give too much freedom here.

For clarity the finite recurrence in the verifier is as follows. Inside a cell at index $A$ and a word at index $J$ put $c=3+s(A)-s(J)$. At local clock $u$ update $z'=F(z)+c-s(u)$ with cost $r^{3-c+s(u)}$ after dividing by $r^{s(A)}$. Charge half the price on entry and exit, stop at a hit and discard negative paths. On entry at $u$ use all $-40\le v\le50$, $c=v+s(u)$, and all outputs $0\le z\le40+v$ with $z+c-u-2\bmod7$ in the allowed set. Start at $u+1$. At each word end pay into the resulting bin. Permit movement for free within a bin or downwards between words. Scan the bins in increasing order using their least cost from this or higher bins. Run a full word from every height $z$ of the current bin for $-27\le c\le50$ with $z+c-1$ in the allowed set modulo 7. A nonincreasing bin can be omitted. A lower coefficient gives no gain and higher coefficients or entry values already exceed the cap $1.5L^3$ at the first half-price. The price scale is $2\cdot7^{70}8^{70}$. The computed minimum divided by $L^3$ is
$$
 6192957350632729748/5935607703453229215 .
$$
The adjusted factor after both losses is greater than $1.036$, giving the stated $k$.

## 2. Grid conventions

On any power-of-eight grid write $h(u)=N\cdot8g(u/N)$, using $h$ here only for the scaled passage function. Write $(i,v)$ for $h(i)\ge v$. The mass inequality holds on this grid without a change of factor. A mass step to $(j,w)$ uses
$$
 k(M_r(j)-M_r(i))>M_r(z)-M_r(v)
$$
where $z$ bounds every possible time below $w$ of digit sum at most $S(j)+a-1$. The following table gives the comparison points. The last row uses the proposed bound itself, giving a strict inequality. All twelve comparisons use exact fractions in the verifier.

| $a$ | $i,v$ | $j,w$ | $z$ |
|---|---|---|---|
|2|14,64|16,65|$64+2/8$|
|2|18,72|24,80|74|
|2|26,88|32,96|90|
|3|0,0|13,14|$13+2/8$|
|3|13,14|16,17|$16+2/8$|
|3|17,24|24,32|26|
|3|27,56|64,128|80|
|3|5,0|8,2|$1+2/8$|
|3|9,8|16,16|11|
|3|14,64|16,65|$64+3/8$|
|3|18,72|24,80|75|
|3|36,128|37,$128+1/64$|$128+1/64$|

At coefficient 3 a translation at $(i,v)$ has local coefficient $3+S(i)-S(v)$. If $S(v)=S(i)+1$, the unit speed bound proved below gives $(i+b,v+8b)$, truncated at the next time carry. If the sums agree and $b$ is a power of eight, the bound $8g(1)\ge2$ from zero once established gives $(i+b,v+2b)$, provided the position increment permits a small extension beyond $b$. These are the translation rules of SevenWindow. The initial excess is $o(P)$ since the record at the translated clock origin is at most the translated position origin, or entry is by crossing. Until either prefix carries the translated paths retain equality, so these rules require only the exact versions of the comparison results. All the indicated steps below have these no-carry properties on their input intervals.

## 3. Unit upper speed at coefficient two

For a limit from zero exceeding 1 use $N=64$. Apply Section 1 of [SevenSpeed](../../base07/notes/SevenSpeed.md) with radix eight. Here $r^2L>1$ and $r^3+\cdots+r^7>r$. The power rule of DigitDelay gives $(8,16)$. From equal digit sums at $(i,v)$ an increment of one in position costs at least two in scaled time when neither prefix carries, by the same power rule after translation. With $S(v)=S(i)+1$ the next position unit instead forces at least the next multiple of eight above $v$, by the strict mass increase and digit budget. In detail $h(i+1)>v+1$, and if $v+1$ has no carry, every strictly intermediate point before the next multiple has weight greater than $S(i)+2$.

Using these rules and the first three mass steps gives
$$
 (8,16)\to(14,64)\to(16,65)\to(17,67)\to(18,72)
 \to(24,80)\to(25,82)\to(26,88)\to(32,96)\to(36,128).
$$
The long steps from 8 and 32 use successive single units. Hence $8g(1)>2$. If the record exceeded 1 before clock 1, $S(g(1))\le2$ would give $g(1)\le2/8$. This contradiction proves the bound at 1. The grid extension of SevenSpeed, Section 2, now gives $f(t)\le t$ at every clock. Indeed, for a carry-free digit addition from $u$ to $u+b$ with $f(u)\le u$, subtract $u$ in both coordinates and rescale by $b$. A strict excess over $u+b$ before its clock would give a limit from zero exceeding 1 before clock 1. Add terminating digits one unit at a time and use continuity.

## 4. Coefficient three

First take a limit from zero exceeding 1. On $N=64$ use the chain
$$
 (0,0)\to(13,14)\to(16,17)\to(17,24)\to(24,32)
 \to(27,56)\to(64,128).
$$
The steps ending at 17 and 27 use the unit speed rule, all others use mass. Hence $8g(1)\ge2$ for every such limit.

Now let $f(0)\le5/512$ and suppose $f$ exceeds $37/64$. At $N=512$ we have
$$
 (5,0)\to(8,2)\to(9,8)\to(16,16)\to(24,32)
 \to(27,56)\to(64,128).
$$
Use mass at 8, 16 and 64, unit speed at 9 and 27, and the equal-sum translation at 24. Change to $N=64$, obtaining $(8,16)$. Finish with
$$
 (8,16)\to(14,64)\to(16,65)\to(17,67)\to(18,72)
 \to(24,80)\to(32,96)\to(36,128)\to(37,128+1/64).
$$
The mass steps end at 16, 24 and 37. The equal-sum steps end at 17 and 32. The last bound is strict. Thus $g(37/64)>1/4+8^{-5}$. A family attaining $P$ by the claimed cut would yield a limit reaching 1 by then by the compactness of CriticalSpeed, contradicting this last passage inequality. $\square$
