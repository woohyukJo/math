# A singleton zero-label exit at every sufficiently large height

Use $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. The zero label consists of $x+d\equiv0\bmod m$. We exclude $x=d=0$. It is already known from [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) that all these starts at a fixed drift meet. Here we bound the position of a common visit using a dense choice of reset scales.

**Theorem (hand argument).** For every sufficiently large $b$, take any sufficiently large integer $h$ at this base, and set
$$
 P=b^h,\quad H=Dh,\quad Q=P/b,\quad A=\lfloor4b/5\rfloor,\quad
                  d=P-H-A-1,\quad u=2h+3 .
$$
All zero-label starts below $P^2$ at drift $d$ visit
$$
                   b^2P^2+QP-1-(b-A) < b^u . \tag{1}
$$
In particular the natural rank $R(d,u)$ of [NaturalRanks](NaturalRanks.md) is one for this label. As a consequence, for all large $k$ and all $0\le e\le k-10b\lceil\log_b k\rceil$, the zero-label starts below $b^{k-1}$ at drift $e$ share a point below $b^k$. In particular their first exits there are identical. For a fixed drift and sufficiently large $X$, choosing $k=\lfloor\log_b X\rfloor+2$ gives a common point below $b^2 X$ for all such starts up to $X$.

The choice of $h$ in the older three-interval proof was tied to a sequence of successful signed words. Here we use the **first two** intervals of that argument. A longer string of nonpositive comparisons then leads to an exact straight line at speed $b$.

## 1. Two intervals with shifted prefixes

Index consecutive blocks of width $P^2$ by their prefix $v$. In such a block the effective drift is $P-H-a$, with $a=A+1-s(v)$. Before the step leaving the block, its value is still used. Set $p=Ab$. Then
$$
 \begin{array}{c|c|c|c|c}
 v & p-1 & p & p+1,\ldots,b^2-1 & b^2\\ \hline
 a & 2-D & 1 & \le0 & A .
 \end{array} \tag{2}
$$
All the starts reach block $p-1$ at offsets below $P+H+D$. Indeed every earlier step is at most $P+H+O_b(1)$ by the number of digits, and the immediately preceding block has prefix of sum $A+D-2$. More than $\alpha$ steps have elapsed. Thus $X+d\equiv0\bmod D$ at all positions used from now on. For a local offset the same congruence holds with its effective drift.

We detail the use of Section 9 of the [power-family proof](../../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex) with the phases of AlignedZero. Inside a block write the offset as $jP+y$. For nonnegative $y<P$ and for $-P\le y<0$ respectively the updates to row $j+1$ are
$$
 \begin{array}{ll}
 y'=F(y)-a-s(P-1-j),& 0\le j<P,\\
 w'=F(w)+a-s(j-1),\qquad w=-1-y,& 1\le j\le P .
 \end{array} \tag{3}
$$
They hold also on the step leaving the indicated branch. The phase on the second branch is $w\equiv j-a\bmod D$. On a nonnegative branch entered at most at $H+O_b(1)$ the peak is bounded by $H+o_b(h)$ by [AnyStride, (2)](../comparison/AnyStride.md) with coefficient $-a$. Here $o_b(h)/h\to0$ at each fixed $b$. This replaces the estimate involving $s(Dh)$ in the earlier proof, so we need no restriction on the digits of $h$. At a return from the second branch the new nonnegative entry is at most $H+O_b(1)$.

For $a=2-D$ use $v_j=P-1-y_j$ on the initial row-zero branch. The translated comparison lemma at the beginning of Section 9 there gives, if confined through row $P$,
$$
                      v_P\le DQ+B^4,\qquad B=b^{\lceil\log_b(4H)\rceil}.
$$
Its only size requirements here are $B^4+1<Q/(2b^2)$ and $2b^2(H+D+1)(bB^8+\alpha+5)<Q$, valid for all large $h$. The proof uses the diagonal checkpoint and strict-lag cap, with phase $v_j-(D-1)Q\equiv j$. If the complement leaves through the top, one gets a small negative coordinate. If it leaves through zero, advancing an extra row gives a nonnegative coordinate at most $H+D$. On the small branches use (3), the preceding reverse estimate and the aligned nonpositive forward bound of Section 2 there with floor $B$. In particular a negative coordinate stays within $B^4+1$ in magnitude until its branch ends. Row-one entries to the block already have small coordinates. The possible entrances to block $p$ are therefore
$$
 \begin{array}{ll}
 j=0:& Q-1-B^4\le y<P\quad\text{or}\quad 0\le y\le H+o_b(h),\\
 j=1:& 0\le y\le H+D .
 \end{array} \tag{4}
$$
In the last case one can also obtain $y$ from a negative input at row $P$ in the preceding block by (3). If the new coordinate at row $P+1$ is negative instead, it corresponds to the large row-zero range.

For $a=1$ a large entrance in (4) uses the diagonal checkpoint on $P-1-y$ from clock zero. It reaches the upper edge by clock $P$. The resulting negative coordinate is small and late because $y$ can decrease by at most $H+1$ per row. For a small row-zero entrance the first output, if nonnegative, is at most $o_b(h)+O_b(\log h)$ and is negative on the next step. For a row-one entrance the same assertion holds with $O_b(1+\log h)$ in place of the first bound. At its first negative coordinate the clock $i=j-1$ of $w$ is at most two. Thus $w\ge i$ by the alignment $w\equiv i\bmod D$. The diagonal checkpoint yields a hit of $P$ by clock $P$, with excess at most $H$. The resulting repetition starts late because growth is at most $H+1$ per step. In both cases the late-entry bound of Section 2 there applies to all subsequent small negative branches, since their clocks are greater than $bB^8$. Positive branches use the reverse estimate above.

Consequently every trajectory visits a position $(p+1)P^2+y$ with $|y|$ bounded by a polynomial in $h$ at fixed $b$. This includes a negative input still in block $p$. If $y<0$ apply one more step there, using the second rule in (3) at row $P$. Thus the first offset in block $p+1$ is within a polynomial in $h$ of zero or of $P$.

## 2. The intervening blocks

This last property persists through every block with $a\le0$ in (2). Start at row zero near zero or at row one with small signed coordinate near $P$. On $y\ge0$ the reversed estimate in (3) preserves a polynomial bound. On $y<0$ the nonpositive forward bound from a floor $b^l$ gives peak at most $b^{4l}$ with $l$ chosen minimally to cover the entry and at least one. All fresh entries after a sign change have size $O_b(h)$, since both digit sums in (3) have at most $h$ digits in the chart. Thus only the original entry and this common reset bound are needed within a block. All resulting bounds are $o_b(P)$, verifying the chart up to the final row. If the coordinate at row $P$ is negative take one further step as before. Iterating through a fixed number of blocks at the fixed base preserves a polynomial bound.

## 3. The final straight line

The last block in (2) has drift $P-H-A$. In the coordinates of [LinearRows, (4)](LinearRows.md) a row-one entrance gives depth $z=P-1-x$ at clock zero for offset $x$ near $P$. For an entrance near zero take a separate first step and use $z=H+A-1-F(x)$ at clock zero. Both depths have polynomial magnitude. The normalized phase $z-i+A-1$ is zero modulo $D$ and the signed depth satisfies
$$
 z'=\begin{cases}
       F(z)+A-s(i),&z\ge0,\\
       z+H+A-s(-1-z)-s(i+1),&z<0 .
     \end{cases} \tag{5}
$$
The target is $P$ at clock $Q$.

We justify the last projection since the lead here can be zero. The upper estimates of [FiniteSpeedB, Section 2](../comparison/FiniteSpeedB.md) at any fixed allowed $Z$ apply to every nonnegative portion. The full initial polynomial fits the fractional entry allowance, and fresh entries are $O_b(h)$. In particular a hit of $P$ is impossible before $Q-Q/b^3$. At each cut $I_j=jQ/b$, $Y_j=bI_j$, $j=b-2,b-1$, the excess at the cut, if present, is $O_b(h)$.

On the other hand [BoostedShift, Sections 1–2](../comparison/BoostedShift.md) gives $z(i)\ge bi-O_b(h)$ on the last half until the hit. Its proof only uses $A-1\ge\lceil b/2\rceil+8$ and a sufficiently large fixed boost order. As in LinearRows the negative step in (5) has the extra nonnegative multiple $1+s(i)-s(i+1)$ of $D$. The starting polynomial fits the first shifted allowance. In particular the depth remains in the chart, and is positive on the last half.

Starting at $I_{b-2}$, if below $Y_{b-2}$, the deficit is $O_b(h)$. The complementary step at bounded local clock $i$ decreases it by $D(h-1)-O_b(1+\log h)$ until return. Consequently it recovers in a bounded number of clocks at fixed $b$. Use the shifted barrier argument of [FiniteClasses, Section 1](FiniteClasses.md) from there to $I_{b-1}$. More explicitly take a fixed power of $b$ larger than this recovery time. At this shift, or within two further clocks, the excess is nonnegative since any fresh fall at a bounded clock has bounded deficit. Subtract this shift from the clock and use the speed-$b$ barrier with coefficient $A-1$. If $Y_{b-1}$ was never reached, its deficit at $I_{b-1}$ is bounded at this base. Even a watched level in a barrier recovery then lies strictly below $Y_{b-1}$ within bounded distance and has bounded order. If the level was reached and lost, use the $3D(h-1)$ deficit bound in FiniteSpeedB. In either case the nonnegative excess is recovered by local clock six, with entry $O_b(h)$.

Now remove $I_{b-1}$ from time and $Y_{b-1}$ from position. The resulting comparison until the hit is exact, has zero phase, and starts within the allowance of FiniteSpeedB, (3), at height $h-2$. Its first hit gives depth $P+(b-A)$ exactly at clock $Q$. The final input is positive, so (5) holds on the step giving this hit. Converting back via $(i+1)P-1-z$ gives (1).

## 4. Smaller drifts

Put $r=\lceil\log_b k\rceil$. First take the natural domain $[0,a+Dk)$ with $1\le a\le k-8br$. Choose $P$ the largest power of $b$ at most $a+Dk-4br$. Then $h\le r+1$, $P\asymp_b k$ and
$$
        P-a> (D/b)(k-a)-4r,\qquad
                  1\le d-a\le D(k-u)
$$
for large $k$. Indeed the first inequality leaves more than $Dh+A+1$ on the lower side, and $4br\ge D(h+3)$ on the upper side. Place a block of size $b^u$ at a prefix of $k-u$ digits of sum $d-a$, allowing leading zeros. It has positive index, the whole natural domain lies below $b^u$, and the earlier steps are at most $a+Dk\ll_b k\ll P^2$. Every input therefore enters the block below offset $P^2$ with zero label at drift $d$. By (1) the paths meet inside this block before the boundary $b^k$.

For $0\le e\le k-10br$, the first child of width $b^{k-1}$ sends all permitted starts below it to offsets below $e+D(k-1)$. The second child has drift $e+1\le k-1-8b\lceil\log_b(k-1)\rceil$ and the appropriate shifted label. Apply the preceding conclusion there and continue deterministically. This proves the theorem. $\square$

The [integer checks](verify_finite_speed_b.py) include the prefix placement, the signed updates and the zero-phase line.
