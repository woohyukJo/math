# Exact first passage for the decimal unit cycle

Use $s=s_{10}$, $F(x)=x+s(x)$ and $P=10^h$. The ordinary comparison is
$$
 v'=F(v)+2-s(i),\qquad v-i+1\equiv2^i p\pmod9,\quad 3\nmid p .
$$

**First passage theorem.** Start from a checkpoint $v_i\ge i$ at any clock and height bounded by a fixed polynomial in $h$. For all sufficiently large $h$ the first output at least $P$ occurs at $P-t$ with value $P+w$, as follows.

| $p$ | 1 | 8 | 5 | 4 | 2 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| $t$ | 672 | 742 | 744 | 746 | 747 | 762 |
| $w$ | 0 | 3 | 10 | 16 | 3 | 6 |

All six pairs feed the same construction in [DecimalTerminal](DecimalTerminal.md). The finite arithmetic below uses the [integer and rational verifier](verify_decimal_passage.py).

## 1. A common cost for coefficients up to four

Consider nonnegative portions of $x'\le F(x)+a-s(i)$ with $a\le4$ and $x-i+a-1\equiv2^i p$ for a unit $p$ throughout. Put
$$
 r=7/8,\quad L=\sum_{j=0}^9r^j,\quad B=10^4,\quad M=100,\quad H=52.
$$
Give each step cost $r^{s(i)}$. We use the cell argument of [EightGate](../../base08/notes/EightGate.md), Section 3, and [EightLag](../../base08/notes/EightLag.md), Section 2, with decimal parameters. In a spatial cell $[BA,B(A+1))$ and clock word $i=MJ+u$, write $y=x-BA$ and $c=a+s(A)-s(J)$. The rule in the cell is
$$
 y'\le F(y)+c-s(u),\qquad y-u+c-1\equiv2^u p'\bmod9
$$
for a unit $p'$. At $k=c-s(u)$ the cost divided by $r^{s(A)}$ is $r^{a-k}\ge r^{4-k}$.

Call a cell good when $F(x)\le BA+s(A)+H$ for every $0\le x<BA$. For an uninterrupted crossing from below through its upper end with at least one intermediate state in the cell, charge half of the entry and exit costs and the full interior costs. Here is the finite lower calculation in the function `passage`.

* For each possible entry clock $u$ and $-52\le v\le60$ take $c=v+s(u)$. The entering step costs $r^{4-v}/2$ and gives an upper height $H+v$. Begin at $u+1$ with the input residue there, using the old word parameters.
* To run a word, round the ceiling down to the greatest permitted input of the chosen residue. At each input use the greatest $F$ at or below this height in its residue and add $k=c-s(u)$. The maximizing output has the required next residue. Discard a negative ceiling, pay half on a hit and pay the full cost otherwise. A hit earlier than the actual one only reduces this charge.
* At word boundaries round up to the end of a bin of 64 heights, truncated at $B-1$, and allow free decreases. Scan the 157 bins in order using the least cost of the current and higher bins. Run from each upper endpoint at clock zero with $-35\le c\le60$ and each unit phase independently. Lower coefficients cannot increase the position, and the first half-cost at 61 already exceeds the cap $1.5 L^3$. A return to the same or a lower bin can be omitted.

Multiplying by $2\cdot7^{80}8^{80}$ gives half-prices $7^{84-k}8^{76+k}$. The minimum in units of $L^3$ is
$$
 D=201383865886565180051401951/176147275515499266579150000 .
$$
As usual, distinct passages use the last entry before the first attainment of the upper end. A common endpoint step is charged at most once in total.

For $x=B(A-d)+z$ with $0\le z<B$, failure of goodness requires $s(A-d)-s(A)>17+(d-1)B$. For $d=1$ this needs at least three trailing zeros of $A$. For $d\ge2$ the highest differing digit position $l$ has $9l-1>17+(d-1)B$ and $A\bmod10^l<d<1+9l/B$. Thus on $0\le A<10^{n-4}$, $n\ge7$, the bad fraction by weight is bounded by
$$
 \eta=L^{-3}+\sum_{l\ge1114}(1+9l/B)L^{-l}.
$$
The low strings each weigh at most one. A step skipping a good cell with overshoot $u$ has $r^{s(A)}\le r^{B-H-4+u}r^{s(i)}$ by goodness. The total skipped weight is bounded by $\zeta=r^{B-H-4}/(1-r^B)$ times the clock cost since the overshoots are spaced by $B$.

For $V=10^n$, $n\ge7$, discard also the first $V/100$ positions. These cost a fraction $L^{-2}$ of cell weight. From an entry below that cut, reaching $V$ therefore requires clock weight at least
$$
 L^{n-1}\frac{D(1-\eta-L^{-2})}{1+D\zeta L^3}>L^{n-1}(1+r/L^2).
$$
The right hand side is the total available on inputs before $V/10+V/1000$. The verifier checks the strict inequality. Without the initial discard the adjusted factor exceeds $1.13$. On fixed scaled intervals of levels the latter factor applies in the limit from an $o(V)$ endpoint allowance, by the digit-mass argument of [SevenWindow](../../base07/notes/SevenWindow.md), Section 2. Larger orders of the exceptional low strings beyond the free digits of an aligned interval cost negligible mass at fixed depth.

## 2. Descending to the last $10^5$ clocks

Return to $a=2$. On a block of length $V=10^n$, $n\ge7$, from arbitrary entries up to $9n+9$, the peak is below $2V$ and the endpoint at most $V+9n$. For the largest scale $n=h-1$ one may use any polynomial initial height. Indeed all these entries are below $V/100$ and the preceding delay applies. The rest of the interval splits into length-$V/1000$ blocks with clock prefix of digit sum at least 2. The nonnegative excess above $V$ has local coefficient at most $3-2=1$ until reaching $V$ itself. Entries from below are at most $9n$.

For $7\le n\le26$ use the peak 1330 and return to 240 of [UnitForward](UnitForward.md) on each such block. On the final 1000 steps the clock costs at least $9(n-3)\ge36$ and the digit sum of the excess is at most 27. Thus each continuing step loses at least 6. Old portions end and the final bound is at most the injection ceiling. For $n\ge27$ take $r_0=\max(3,\lceil\log_{10}(9n)\rceil)$ and $b=\max(6,r_0+1)$ in UnitForward. Then $n-3\ge2b+1$, the peak of the excess is below $2\cdot10^b$, and on the final $10^{b+1}$ steps the costs are at least $9(n-b-1)>9b+4$. This gives the same conclusion. Both estimates justify the digit ranges by first crossing.

For $n=h-1,h-2,\ldots,7$ take the nine blocks of length $V$ from $P-10V$ to $P-V$. At origin $J$ subtract $J$ from both coordinates on the nonnegative excess over $J$. Subadditivity gives the upper inequality and the coefficient and unit restriction are preserved. A crossing from below has height at most $9\nu_{10}(J)\le9n+9$, and the preceding end bound fits. In fact $F(J-1)$ is maximal below $J$ by the last length-$V$ block and $s(J-1)=9h-s((P-J)/V)$. This includes the case of a path absent at the beginning of a block. No block can reach $P$ since its peak above $J$ is less than $2V$.

From $P-10^7$ proceed in blocks of length $10^4$ to $I=P-10^5$. Their starting orders are at most 7 and the same maximum argument applies. Use floor 240 on the translated upper comparison. The function `approach` takes the greatest allowed input at the ceiling or floor, then the greatest $F$ in the same residue below it. The digit sums are at most 45, so only the last 46 arguments need be considered. It gives

| Local phase | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Endpoint | 9988 | 9986 | 9991 | 9980 | 9985 | 9983 |
| Peak | 10112 | 10111 | 10110 | 10110 | 10113 | 10112 |

The peak permits this translation at every block, and excludes attainment of $I$ before the block immediately preceding it. The endpoint is strictly below the next boundary.

## 3. The deficit at $I$

By [UnitExit](UnitExit.md) a checkpoint gives attainment of $I$ by that clock. Here the target is a multiple of $10^5$. To justify this extension of the stated single-digit target, use the highest differing position $k$ at a loss in that proof. The separating multiple $C$ is strictly below $I$ if the preceding state and clock are below it. For $k\le5$ the whole next length-$10^k$ block fits. For $k>5$ there are at least $10^5$ places from $C$ to $I$, more than the short recovery times of Sections 2–3 of UnitExit. The same argument applies to any multiple of $10^5$.

The attainment thus occurs on the last length-$10^4$ block before $I$. On a fall below $I$ put $z=I-1-v$. At clock $i$ in this block an entry gives $z'\le45-4-s(I-1-i)$ and continuation gives $z'=F(z)-2-s(I-1-i)$. The entry bound uses $\nu_{10}(I)=5$ and the fact that above $I$ the preceding upper peak still fits in the same $10^5$-cell. Thus $R_{-2}(100)\le148$ of UnitExit applies, validating this digit range. By the strict upper endpoint we have $0\le I-1-v_I\le148$.

At $i=I+j$ write $x=v-I$. Until reaching $10^5$ the rule is
$$
 x'=x+2-s(j)+
 \begin{cases}
 s(x),&x\ge0,\\
 44-s(-1-x),&x<0.
 \end{cases}
$$
At the entry deficit $z$, the local phase is $-z$ modulo 9, equal to the original $p$ since $6\mid I$. The function `final_word` retains the 99 unit cases among $0\le z\le148$ and gives precisely the table in the theorem. This proves the assertion. $\square$

## 4. Physical consequence

Use the prefix $M$, drift $D$ and exponent $h$ of [DecimalTerminal](DecimalTerminal.md). Put $H=9h$, so that $D=s(M)+e=P-H-2$. Inside the block with prefix $M$, the actual position is $MP^2+Z$ and the local update is $Z'=Z+s(Z)+D$.

**Signed rows.** Write $Z=qP+y$ with $0\le q<P$ for $0\le y<P$, or $1\le q\le P$ for $-P\le y<0$. Assign the next position tentatively to row $q+1$. Since $s(P-1-w)=H-s(w)$ for $0\le w<P$, its signed offset is
$$
 y'=Z'-(q+1)P=
 \begin{cases}
 F(y)+s(q)-H-2,&y\ge0,\\
 y+s(q-1)-s(-1-y)-2,&y<0.
 \end{cases}
$$
On the negative branch put $i=q-1$ and $v=-1-y$. Then $Z=(i+1)P-1-v$ and the tentative value $v'=-1-y'$ satisfies $v'=F(v)+2-s(i)$. The identity $v-i+1\equiv-(Z+D)\pmod9$ shows why the phase $p=2^{-i}(v-i+1)\bmod9$ is a unit for a unit arrival. If $v'\ge P$, the equality $(i+2)P-1-v'=(i+1)P-1-(v'-P)$ records the crossing as a repeated comparison row.

All unit-label arrivals at offsets in
$$
 [0,H+o(H)]\quad\text{or}\quad[P-h^b,P+H+o(H)],\qquad b>0\text{ fixed},
$$
at the beginning of the block with prefix $M$ visit the common point of that note. Indeed a left input $y$ enters the comparison at height $H+1-F(y)$ on clock zero or, if negative there, with height $H+o(H)$ on clock 1. A right input $P+y$ with $y<0$ starts at height $-1-y$ on clock zero. For $y\ge0$ the tentative signed offset on row two is $F(y)-H-1$. If this is negative its complement at clock 1 cannot be zero because the displacement $v-i+1$ is a unit. Otherwise a large checkpoint occurs at clock 2. The first passage theorem and the terminal calculation finish the proof. This still requires control of incoming positions from the preceding blocks.
