# A delayed passage at coefficient three in base seven

Let $P=7^h$, $Q=P/7$, $s=s_7$, $F(x)=x+s(x)$. Consider nonnegative portions of
$$
 x'\le F(x)+3-s(i),\qquad x-i+2\equiv(-1)^i p\bmod6,\quad p=2,4. \tag{1}
$$

**Window theorem.** At any nonnegative clock start with
$x\le 4P/343+o(P)$. For all sufficiently large $h$ the state cannot reach $P$ by clock $2Q+7^{-5}P$. This is uniform for a specified little-oh allowance and permits restarts of the same size by keeping just the final portion.

The proof includes one computational inequality. Its [integer verifier](verify_seven_window.py) uses 97 height intervals and 49 clock residues. All subsequent comparisons of digit masses are included in the verifier as well.

The [finite-scale Lean proof](LeanSevenWindow.md) replaces the limit argument with 66 exact interval comparisons. It applies for $h\ge89$ and $x\le4P/343+P/7^{19}$.

## 1. The cost of crossing a cell

We adapt the cell argument of [SixWindows](../../base06/notes/SixWindows.md). Write
$$
 r=7/8,\quad L=\sum_{j=0}^6r^j,\quad w(i)=r^{s(i)},\qquad
 B=2401,\quad M=49,\quad H=34.
$$
A spatial cell $[BA,B(A+1))$ is good when $F(x)\le BA+s(A)+H$ for all $0\le x<BA$. Use the local state $y=x-BA$ and clock $i=MJ+u$. Within the cell, putting $c=3+s(A)-s(J)$, a step has
$$
 y'\le F(y)+c-s(u),\quad y-u+c-1\equiv(-1)^u p'\bmod6,\quad
 w(i)/w(A)=r^{3-c+s(u)}.
$$
Here $p'$ is either 2 or 4. At an entry from below at clock $u$ set $v=c-s(u)$. The output lies in $[0,H+v]$ and has the prescribed input residue at $u+1$ with the old $c,p'$, even if $u+1=M$.

For a passage from below a good cell through its upper edge with at least one intermediate state inside, charge half the weight of both endpoint steps and full weight of the intervening steps. We claim a lower bound $D L^3 w(A)$ where
$$
 D=2135091919900020656/2065895540103405529>1.033 .
$$
Here is the entire finite calculation, with costs divided by $w(A)$.

1. At the start of any new clock block allow a fresh phase and coefficient. Partition $0,\ldots,2400$ into consecutive bins of 25, truncating the last one. Allow any height in the current bin and any free decrease. Initialize the 97 bin costs and the goal cost to the cap $1.1L^3$.
2. To run a block from ceiling $b$ at clock $j$, start at the greatest $y\le b$ satisfying the residue there. Discard negative values. At each input $u=j,\ldots,48$ replace $y$ by $G(y)+k$ with $k=c-s(u)$, $G(y)=\max_{0\le z\le y,\ z\equiv y\bmod6}F(z)$. Discard if negative. At $y\ge B$ charge $r^{3-k}/2$, lower the goal cost and stop. Otherwise charge $r^{3-k}$ and continue. At clock 49 lower the cost of the bin containing the final height. Taking the greatest output is valid for any smaller input of the same residue. All maximizing outputs have the correct next residue, and an earlier crossing only reduces the charge.
3. Initialize by running from $b=H+v$ at $j=u+1$ with charge $r^{3-v}/2$ already paid, for $0\le u<49$, $-H\le v\le44$, $c=v+s(u)$ and either phase.
4. Scan the bins in increasing order. Run from each upper endpoint at clock zero with both phases and $-23\le c\le44$, using the least cost among this and higher bins. The final goal cost divided by $L^3$ is the stated $D$. The verifier scales by $2\cdot7^{53}8^{49}$, so the half-charge at $k$ is $7^{56-k}8^{46+k}$.

The scan suffices because a return to the same or a lower bin can be replaced by a free choice from the earlier bin. A full block with $c\le-24$ cannot increase the height, and the first half-charge at $v\ge45$ or $c\ge45$ exceeds the cap. In particular the entry ceiling is inside the cell in all retained cases. This proves the claim with the finite step specified above.

## 2. Last passages

Use the mass function $M_r$ of [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md). On aligned intervals $[a7^{-k},(a+1)7^{-k}]$ its increments are $w(a)L^{-k}$. Let $f$ be any record limit of (1) in the sense of [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md), on $[0,T]$, with $f(0)\le4/343$. At levels $f(0)\le x<f(T)$ let $g(x)$ be the last passage time and put $H_0=7g$. For terminating levels write $S$ for digit sum without the radix point. Then
$$
 S(H_0(x))\le S(x)+2,\qquad
 M_r(H_0(y))-M_r(H_0(x))\ge \frac{51}{50}(M_r(y)-M_r(x)),\quad x<y<f(T). \tag{2}
$$
Indeed the last passage argument of [SevenSpeed](SevenSpeed.md), Section 2, gives termination and the digit inequality, now starting at coefficient 3. Every translated coefficient must be at least 1 by the bounded estimate below it.

For clarity, the loss terms for the mass inequality are as follows. For $x=B(A-d)+z$, $0\le z<B$, failure of goodness requires
$s(A-d)-s(A)>11+(d-1)B$. For $d=1$ this needs at least three trailing zeros of $A$. For $d\ge2$ the highest differing digit position $j$ satisfies $6j-1>11+(d-1)B$ and $A\bmod 7^j<d<1+6j/B$. As in Section 2 of SixWindows the fractional mass lost on any fixed interval has limsup bounded by
$$
 \eta=L^{-3}+\sum_{j\ge403}(1+6j/B)L^{-j}.
$$
This follows on aligned intervals by counting the permitted low strings with weight at most one, then by approximation. Orders exceeding the number of free digits have negligible normalized weight at fixed depth since only boundedly many further orders occur and each permits $O(h)$ indices. A step skipping a whole good cell with overshoot $u$ has $w(A)\le r^{B-H-3+u}w(i)$. Its total skipped weight is at most $\zeta w(i)$ with $\zeta=r^{B-H-3}/(1-r^B)$.

Use the last entry before first crossing each cell in the segment from clock $g(x)P$ to $(g(y)+\epsilon)P$, with rounding and clipping to the available path. The initial record is at most $xP+o(P)$ and the later record exceeds $yP$ for fixed small $\epsilon>0$. The cell passages can share only endpoint steps. Dividing clock weights by $L^h$ and cell weights by $L^{h-4}$, then taking limits and letting $\epsilon$ tend to zero, gives the factor
$$
 \frac{D(1-\eta)}{1+D\zeta L^3}>\frac{51}{50}
$$
in (2), since $M_r(7t)=LM_r(t)$. Endpoint errors have vanishing mass by continuity.

## 3. Two rules for advancing lower bounds

For a power $N$ of seven, write $h_N(u)=N H_0(u/N)$. Suppress the subscript while working on one grid. Both parts of (2) are unchanged on this grid. Each assertion about $h(u)$ is made only if the corresponding level is in its domain.

A **mass step** from $h(i)\ge v$ to $h(j)\ge w$ uses the largest number $z<w$ of digit sum at most $S(j)+2$. For integer $w$ this is obtained by putting the remaining digits as far left as possible below the cut. It suffices to check
$$
 (51/50)(M_r(j)-M_r(i))>M_r(z)-M_r(v). \tag{3}
$$
The last row of the table below uses the proposed bound itself in place of $z$. Here are all the mass steps. The last two columns give the proposed bound and the comparison point in (3).

| $i$ | $v$ | $j$ | $w$ | $z$ |
|---:|---:|---:|---:|---:|
|0|0|13|14|$13+2/7$|
|13|14|14|15|$14+2/7$|
|15|21|21|28|23|
|24|49|49|98|63|
|4|0|7|2|$1+2/7$|
|8|7|14|14|10|
|12|49|14|50|$49+3/7$|
|16|56|21|63|59|
|31|98|32|$98+1/49$|$98+1/49$|

A **translation step** starts at $h(i)\ge v$. Subtract $i/N$ from position and $v/(7N)$ from clock in the limit, or the corresponding integers multiplied by $P$ in the approximating paths. Up to a carry in either addition the local coefficient is $3+S(i)-S(v)$. Two cases suffice.

* When $S(v)=S(i)+1$, advance $h(i+b)\ge v+7b$ by the unit speed bound [SevenSpeed](SevenSpeed.md). This may be truncated at the first clock carry.
* When $S(v)=S(i)$ and $b$ is a power of seven, advance $h(i+b)\ge v+2b$ once the bound $H_0(1)\ge2$ for all limits from zero has been proved. The position addition must allow a small extension beyond $b$.

For justification, the record at the translated clock origin is at most $i/N$ by monotonicity and the last passage bound. Any contrary earlier passage with subsequent increase would give, on the last uninterrupted portion above the position origin, an initial excess $o(P)$ and a fixed positive excess later. One can stop just above the proposed position level in the second rule, and at or just below it in the first. There are no carries before the proposed clock bound. Passing to a record limit yields a contradiction to the stated speed in the first rule. In the second, rescale by $b/N$ to get a limit from zero exceeding 1 before clock $2/7$. This contradicts the last passage bound at 1. This is the translated interval argument of SevenSpeed, including when the original path starts after the translated clock origin.

## 4. The grids

First suppose $f(0)=0$ and $1<f(T)$. Use $N=49$. The first two mass steps give $h(14)\ge15$. The following chain gives the bound needed for the second translation rule.
$$
 (14,15)\to(15,21)\to(21,28)\to(24,49)\to(49,98).
$$
A pair denotes a level and its lower bound. The arrows alternate the first translation rule and mass steps. In the first arrow the time increment is truncated at the carry from 15 to 21. Thus $H_0(1)\ge2$ for every such limit.

Now suppose $f(0)\le4/343$ and $f(T)>32/49$. On the grid $N=343$ we have
$$
 (4,0)\to(7,2)\to(8,7)\to(14,14)\to(21,28)\to(24,49)\to(49,98).
$$
These are mass, first translation, mass, second translation, first translation and mass, respectively. In particular the use at $(14,14)$ adds a power 7 to the position and twice that to the time bound, without a carry. Rescale to $N=49$ to obtain $(7,14)$. Finish with
$$
 (7,14)\to(12,49)\to(14,50)\to(15,52)\to(16,56)
 \to(21,63)\to(28,77)\to(31,98)\to(32,98+1/49).
$$
Here the mass steps end at levels $14,21,32$, and the second translation steps at $15,28$. The other steps use unit speed up to the next clock carry. All digit conditions can be checked by writing the displayed integers in base seven.

Consequently $g(32/49)\ge2/7+7^{-5}$, with strict inequality by the last mass step. A family hitting 1 by the stated clock would have a subsequential record limit reaching 1 by then, which contradicts the last passage bound for the strictly smaller level. This proves the window theorem. $\square$
