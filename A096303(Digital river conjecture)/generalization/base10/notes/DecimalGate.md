# Feeding the six decimal first passages

Use $s=s_{10}$, $F(x)=x+s(x)$, $H=9h$, $P=10^h$, $Q=P/10$. Choose the prefix $M$ of [DecimalTerminal](DecimalTerminal.md). The preceding block of width $P^2$ has prefix $M-1$, hence effective drift $P-H-3$.

**Proposition.** Among the unit-label paths, every arrival in that block at a nonnegative offset in
$$
 [0,Q+9H]\qquad\text{or}\qquad [P-o(P),P+H+o(H)]
$$
reaches the common point of DecimalTerminal. The error allowances may be any prescribed functions of the indicated orders. This is a sufficient entry condition, leaving the range between the two intervals to be addressed.

We use two lower comparisons, with [finite arithmetic](verify_decimal_gate.py), and the cost bound of [DecimalPassage](DecimalPassage.md).

## 1. A diagonal at coefficient three

For
$$
 x'=F(x)+3-s(i),\qquad 3\nmid x-i+2, \tag{1}
$$
a nonnegative input $x\ge i-1$ at $i<E$ gives attainment of $E$ by clock $E$ for $E=d10^k$, $1\le d\le9$, $k\ge2$, without prior negativity.

To prove this put $w=x+1$. Then
$$
 w'=F(w)+2-s(i)+9\nu_{10}(w),\quad 3\nmid w-i+1 .
$$
Follow the loss calculation in [UnitExit](UnitExit.md). At a checkpoint $w\ge i$, the added term preserves the checkpoint in the equality and units cases. In the other cases use the same separating multiple $C$ of order $l$ and $K=9l$. At $l=1$ the two losses with $w=C$ disappear by the added term and the two remaining recoveries are unchanged. At higher orders the first and continuing upper bounds on $r=C-w$ are unchanged, since on the left and on the right while $r>0$ the added term is subtracted from the displacement. In particular $r\le0$ occurs by local clock 3 or 4 for $l=2,3$ respectively and by 11 at all higher orders. These comparisons use upper envelopes over all smaller displacements, so no monotonicity of $F$ itself is needed.

For a lag above the boundary at $i=C+j$, put $y=w-C$. The extra term is $K$ at $y=0$, giving immediate recovery there for the possible clocks. Until that event or a negative output, the paths in Section 3 of UnitExit change only at positive multiples of 10. The two lines affected are
$$
\begin{array}{c|l}
 j& y\text{ and its successors}\\\hline
 10&1,3,6,11,11,10,16\\
 11&2,4,7,12,12,11,8,10,13,9,18,26 .
\end{array}
$$
The value 10 has boost 9. Any negative local output is repaired by the same bound as there. Thus the checkpoint proof gives attainment by $w$. If $w=E$ before clock $E$, the next update of $x=E-1$ reaches $E$. A first attainment with $w=E$ at clock $E$ cannot occur. From $x=E-u$, $2\le u\le10^k$, at clock $E-1$ the output is $E-u+3-s(u-1)$, never $E-1$. Larger $u$ are excluded by $s(x)\le s(E-1)$. This proves the assertion.

## 2. Speed ten

For $x'\ge F(x)+b-s(i)$ with $b\ge10$ and any nonnegative input at clock 0 through 11, the state reaches $10T$ by clock $T$ for $T=d10^k$, $1\le d\le9$, $k\ge3$, without earlier negativity. No residue restriction is needed.

First reach $x\ge10i$. From clock zero this is automatic. From clocks 1 through 11 the scalar lower iteration starting at zero, minimizing $F$ over all higher arguments before adding $10-s(i)$, reaches the line at clocks
$$
 12,22,22,32,42,52,62,132,132,132,132.
$$
The function `fast` checks this by scanning only through the first candidate value of $F$.

At or above the line, equality or a units difference alone preserves it. For a higher difference at position $l+1$ between $x$ and $10i$ let $C$ be the next multiple of $10^l$ above $i$, $K=9l$. Before the hit, $C+10^l\le T$. Write $x=10C+z$, $i=C-u$ and use deficit $r=10C-1-x$. The first update gives
$$
 r'\le K-b-2-F(z)-s(u-1).
$$
A loss requires $r'\ge10(u-1)$, so $l\ge2$. Continuing before $C$ while below the line we have $r'\le F(r)-9-b-s(u-1)$. At $C+j$ the upper rule is $F(r)-K-8-b+s(j)$ while $r\ge0$. For $l=2,3$ the respective left ceilings 6 and 15 persist and one step at $C$ restores the line. At $l\ge4$ use the ceilings in Section 2 of UnitExit on $r+1$, since the entering $r$ is at most $K-4$ and the reverse coefficient at most $-2$. These bounds keep $r<10^l$ and make $r$ negative within eleven steps after $C$. The scalar lower iteration restores the line by $C+132$. The local digit identities are valid up to recovery since a local lag above the boundary has height less than $10\cdot132<10^{l+1}$. This proves the estimate by advancing line crossings.

## 3. A delayed entry

For $V=10^n$ with $n\ge5$ extend (1) at negative inputs by
$$
 x'=x+9n+2+\epsilon-s(-1-x)-s(i+\epsilon),
 \qquad \epsilon=0,1. \tag{2}
$$
Both rules double the residue $x-i+2$ modulo 9. We claim that a nonnegative entry at any clock $i\le V/100$ forces attainment of $V$ by clock $V$, with $x>-V$ up to that event.

Put $U=V/10$, $R=V/100$, $m=n-2$ and $K=9m$. Unless we have already attained the target, reach clock $R$. Before then, a negative portion with $r=-1-x$ has entries at most $K-4$ and continuation
$$
 r'\le F(r)-20-s(R-1-i)
$$
by $s(i+\epsilon)\le s(i)+\epsilon$. At clock $R+j$ the continuing bound is $F(r)-K-19+s(j)$. For $m=3$ the ceiling 23 persists, giving a nonnegative input at $R$ or $R+1$. The base $n=5$ is completed by the function `delayed`. At either starting clock with lower bound 0 take the minimum of $F$ above the bound in the required residue before adding $3-s(i)$, doubling the phase at every step. In phase order $1,2,4,5,7,8$ the first crossings are
$$
 \begin{array}{c|rrrrrr}
 1000&92502&92501&93401&92503&92402&92504\\
 1001&92503&92502&92501&92402&92504&93401 .
 \end{array}
$$
All lower states remain nonnegative.

For $m\ge4$ use induction. The reverse bounds of UnitExit on $r+1$ give $r<R$ and a nonnegative input by $R+11$. On $i=R+j$, $0\le j<9R$, the nonnegative rule has coefficient 2 on $j$. A local checkpoint gives attainment of $9R$ by $U$ by UnitExit. All smaller nonnegative entries with $j\le11$ are covered by its Section 3. In case of a negative output with magnitude at most 7 by $j=22$, (2) gives an immediate checkpoint, since $9n\ge54$ and $s(R+j+\epsilon)\le1+s(j)+\epsilon$.

After this hit up to $U$, consider $r=9R-1-x$ on each fall. The falling input is below $10R$ because a loss is smaller than $R$. The deficit enters at most at $K-4$ and follows $F(r)-2-s(U-1-i)$ by $s(9R-1-r)=K+8-s(r)$. At $U+j$ the continuing rule is $F(r)-K-10+s(j)$. Again UnitExit keeps $r<R$ and gives $x\ge9R$ by $U+11$. These estimates validate all adjoining digit ranges.

Above $9R$ the local coefficient is 11 on $i=U+j$ up to $x=U$. Thus Section 2 gives attainment of $U$ by $U+R/10$. If already at least $U$ at one of the first eleven local clocks, take that attainment. Subtract $U$ from position and clock. The new state obeys (1)–(2) at scale $U$ with $\epsilon=0$, since $s(U+z)=9(n-1)-s(-1-z)$ for $-U\le z<0$. The start has local clock at most $U/100$. By induction we reach $2U$ by $2U$, staying positive in the old coordinate. This gives a global checkpoint for Section 1 and proves the claim.

## 4. Physical application

In the block with prefix $M-1$, write the relative position as $(i+1)P-1-x$ with $i$ initially zero. Until the first tentative output through $P$, the update is (1)–(2) at scale $P$ with $\epsilon=1$. At such an output repeat the clock, subtracting $P$ from the state. The new height is at most $H+3$, and all nonnegative entries from below are $O(H)$. On negative portions $-1-x$ follows $F(y)-3-s(P-2-i)$ before the last clock. Thus negative magnitudes are at most $H+o(H)$ by [AnyStride](../../all_bases/notes/comparison/AnyStride.md). The comparison residue is the negative of the physical shifted residue, hence a unit.

For an initial offset at most $Q+9H$, the initial height is at least $9Q-1-9H$. From below $9Q$ the deficit $r=9Q-1-x$ satisfies $r'=F(r)-H-2+s(i)$ on the first steps. This reaches $r<0$ within eleven steps by decrease $H-O(\log H)$ per step. From there the excess has coefficient 12, so Section 2 forces a repetition by $Q/10$. Apply Section 3 from the reset at the same clock. There must be another repetition by the end of the block. For the other input range the initial comparison height is $o(P)$ when nonnegative. Section 1 applies from clock zero, or after an initial negative height at clock 1 or 2 with the latter input large, as in DecimalPassage.

In both arguments the forced hit from the small state must have input index beyond $Q+P/2000$ by Section 1 of DecimalPassage, applied to its last nonnegative portion. From such a late reset all later nonnegative heights through the end are polynomial in $h$. Indeed on $[Q,2Q)$ the coefficient is 2 and all entries are delayed by at least $P/2000$ in the local clock. Later length-$Q$ blocks have nonpositive or unit coefficient. Apply [UnitForward](UnitForward.md) to each. No further repetition is possible.

The first arrival in the terminal block has small offset if $x<0$ at $i=P-1$. A negative input there cannot produce a repetition on a provisional last step. Otherwise at $P$ the arrival offset is $P-1-x_P$ with polynomial nonnegative $x_P$ or negative magnitude $O(H)$ bounded by $H+O(1)$ from the preceding nonnegative input. Thus both cases are admitted by DecimalPassage, proving the proposition. $\square$
