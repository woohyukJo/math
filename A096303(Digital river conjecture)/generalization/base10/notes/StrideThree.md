# The preceding decimal interval on the even clock

The direct reduction in [MovableClock](../../all_bases/notes/common/MovableClock.md) needs one exit in addition to [StrideExit](StrideExit.md). Write $s=s_{10}$, $F(x)=x+s(x)$, $t=2i$.

**Lemma.** Let $E=d10^n$, $1\le d\le9$, $n\ge1$. Let
$$
 w'=F(w)+3-s(t),\qquad w-t+1\equiv2^i p\bmod9,\qquad p\in\{2,5,8\}.
$$
Every input with $t\le w<E$ reaches at least $E$ by even clock $E$ and has no preceding negative value. There is no restriction on the last digit of the starting clock.

**Proof.** We use $w\ge t$ as the checkpoint. In the equality case the next value is $t+3$. At a strict checkpoint let $k$ be the highest differing digit of $t,w$. For $k=0$ the positive gap $w-t+1$ doubles. Otherwise put $H=9k$ and let $C$ be the next multiple of $10^k$ after $t$. Thus $t=C-u$, $w=C+z$, $u$ even, $z\ge0$, and $C+10^k\le E$.

At $k=1$, a loss of the checkpoint requires $u+z+1\le4$. Indeed for $z<10$ the new gap is $2(u+z+1)-9$, and for $z\ge10$ there is no loss by the digit formula. The gap is prime to 3, leaving only $u=2,z=1$. The next two displacements from $C$ are $-2,8$, recovering by clock $C+2$.

For $k\ge2$ consider a first loss and stop at any new checkpoint. With $r=C-w$, the first displacement satisfies
$$
 r'=H-5-F(z)-s(u-2)>u-2 ,
$$
so $u\le H$. While the lag continues before $C$, $r>0$ and
$$
 r'=F(r-1)-3-s(u-2).
$$
After $C$ at $t=C+j$, for positive $r$ the rule is
$$
 r'=F(r-1)-H-1+s(j).
$$
All three right sides are one smaller than those of Section 2 of StrideExit. The pre-boundary ceilings there use the nondecreasing upper envelope $G$ or its unrestricted reverse bound, so they still hold. The same is true of the upper bounds up to the first nonpositive displacement on the right of the boundary. Thus either an earlier checkpoint has occurred, or $r\le0$ by $j=6$. The displacement before reaching the boundary stays below $10^k$ as in that proof.

At this first nonpositive displacement write $x=-r$. If $0\le x<j$, then
$$
 x-j+1\equiv 2(-1)^{j/2}\pmod3 ,
$$
since $C/2$ is even. The only possibilities are $(4,2),(6,0),(6,3)$. For nonnegative $x$ the local update is $F(x)+3-s(j)$. Starting at $(4,2)$, the values, including the input and then the case $(6,3)$, are
$$
 2,\ 3,\ 3,\ 1,\ 4,\ 8,\ 14,\ 15,\ 15,\ 22 .
$$
The last value is at clock $C+22$ and is a checkpoint. The other case $(6,0)$ gives $-3,H-11$. This recovers at $j=10$ for $k\ge3$. For $k=2$ the value 7 there is followed by 16, a checkpoint at $j=12$. All the listed displacements fit in the adjacent blocks and the original states are nonnegative. These returns finish before $C+10^k$. Advancing from checkpoint to checkpoint proves the assertion. $\square$

## The early entries at both coefficients

At coefficient 3, every nonnegative input at $i=0,1$ in the stated phases is a checkpoint, since the residue at $i=1$ requires $w\equiv2\bmod3$. At coefficient 2 in phases $\{1,4,7\}$, every nonnegative input at zero is a checkpoint. At $i=1$ the only subdiagonal possibility is $w=1$. Its outputs are $2,2,0,-6$ through $i=5$. This is the short negative alternative of [TerminalOffsets](../../all_bases/notes/common/TerminalOffsets.md).

For both rules the large-entry condition can take $I=6$, $R=100$. At coefficient 2 the only indices among $0,\ldots,6$ without the required last clock digit in StrideExit are 3 and 4. A value at least 100 there remains above the clock through index 5, unless it has already reached the target. The theorem in StrideExit then applies at even clock 10. The lag and peak assertions at coefficient 2 are those of [StrideForward](StrideForward.md). The late peak at coefficient 3 in $\{2,5,8\}$ follows by removing a nonzero clock prefix on a block of length $10^L$ from part 3 of that note. This lowers the coefficient by at least one and rotates the phase within the same set.
