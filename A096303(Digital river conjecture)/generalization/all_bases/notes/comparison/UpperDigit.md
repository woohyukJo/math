# An upper comparison complementary to the one-third passage

**Status.** Hand proof with an integer certificate for the short comparison words. Fix any integer $b\ge11$, put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and
$$
                     B=\lceil3b/8\rceil,\qquad A=\lceil b/3\rceil .
$$
Use the upper comparison $x'\le F(x)-B-s(t)$ with consecutive **increasing** clocks, arbitrary nonnegative entry clock, nonnegative states and restarts up to a floor $H\ge1$. There is no constraint on the phases.

**Theorem.** At $H\le25D$ the peak is at most $8b^2$. For arbitrary $H$ the peak is at most
$$
                   b^{l+1},\qquad
             l=\max(10,\lceil\log_b(2H)\rceil).                    \tag{1}
$$
Consequently the first growing coefficients of the upper and exact comparisons on every phase set in [GrowthEquivalence](GrowthEquivalence.md) at stride one satisfy
$$
                      1-B\le a_0\le a_*\le A .                     \tag{2}
$$
For the right end use [ThirdPassage](ThirdPassage.md). The floor estimate in (1) is linear at fixed base, even without restrictions on phases. For example it precludes any macroscopic growth from $o(P)$ at the left excluded coefficient $-B$.

## 1. A passage of the scalar variable

We first prove the small-floor assertion for $b\ge4096$. For $0\le x<b^2$ and unit clock digit $u$ write
$$
        x=u+B+d+Dm,\qquad 0\le d<D,\qquad z=u+B-m .
$$
Consider the rule $x'\le F(x)-(B-1)-u$. As in [TwoDigitPassage, (2)](TwoDigitPassage.md) write $e\le0$ for the error from equality. With $u+1$ still used for the output we have
$$
 \alpha=\lfloor(2d+e)/D\rfloor,\quad d'=2d+e-D\alpha,\qquad
                 z'=z+1+\lfloor(z+d)/b\rfloor-\alpha.              \tag{3}
$$
The argument below bounds the motion in the direction of **increasing** $z$. Since $\alpha\le1$, $z$ cannot decrease when nonnegative.

Suppose an entry at $u_0$ has $m\le3$. Put $r=B-3$, $H_1=B+2$, $H_2=\lceil b/2\rceil+1$. Then $z\ge u_0+r$ at entry. A step with no increase requires $\alpha=1$, $D/2\le d<b-z$. In particular such a step is impossible from $H_2$ onwards.

* For $r\le z<H_1$ a step with no increase gives $d'\le2d-D<D/2$. The next step must increase $z$.
* For $H_1\le z<H_2$ a step with no increase gives $d'<D/4$. On the next input either $\alpha<0$, giving an increase of at least two, or $\alpha=0$ and the following residue is below $D/2$. In the latter case the next two steps each increase $z$ by at least one. Thus any three steps within this band gain at least two.

For an entry with $z<H_2$ these counts give time at most
$$
                      b-u_0-r+b/16+10                             \tag{4}
$$
to reach $z\ge b$. Indeed for the first band allow two steps per remaining level, for the second $3/2$ per level plus two steps for rounding, and from $H_2$ allow one per level. Relative to unit motion the first band costs at most five extra, and the second at most $(H_2-H_1)/2+2\le b/16+2$. Jumps across an endpoint can only save time.

On $z\ge b$ each step increases by at least one. An increase of exactly one requires $\alpha=1$ and $d<2b-z$. On $z\ge9b/8+2$ there cannot be three such increases in succession. Indeed the first gives $d'<3b/4-3$ and then the second gives $d''<D/2$. On $z\ge5b/4+2$ even two in succession are impossible. Therefore the time from $b$ to $b+B+3$ is at most
$$
        b/8+3+(3/4)(b/8+1)+3+(2/3)(b/8+2)+2
                             \le 29b/96+12 .                       \tag{5}
$$
Use respectively the ranges before $\lceil9b/8\rceil+2$, from there to $\lceil5b/4\rceil+2$, and the remaining range. The factors $3/4,2/3$ follow by grouping steps in threes and twos.

The sum of (4) and (5) is at most $95b/96+25-u_0<b-u_0$. A path starting below $H_2$ in this scalar coordinate must therefore end before or at the block boundary, since $z\ge b+B+3$ forces $m\le-3$ and $x<0$. While $z<H_2$ the increase of $m$ is at most one per step and the time in that band is at most $3b/16+15$ by the first two counts. At $z\ge H_2$, $m$ is nonincreasing. Thus all heights here are below $b^2/2$, also up to a first proposed larger output, verifying the two-digit chart.

At entry $x\le2D$ we have $m\le1$. If $z\ge H_2$ at entry, $m$ cannot increase in this partial block. At the next aligned clock rewriting $u=b$ as zero increases $m$ by at most two, so $m\le3$. If still present there, $z\le B+2<H_2$ since $x\ge0$ implies $m\ge-1$ at $u=0$. The just-proved count applies and the path ends by the end of this block. The true higher clock prefix only decreases the upper bound. Thus the peak from $2D$ with cost $B-1$ is below $b^2/2$. On the excess above the pivot $b^2$ with original cost $B$, the effective cost is at least $B-1$ and fresh entries are at most $2D$. Since $25D<b^2$ this proves the required small-floor assertion.

## 2. A common finite inequality

For $11\le b<4096$ the [integer certificate](verify_upper_digit.py) uses just $G(x)=\max_{0\le y\le x}F(y)$. Starting at $25D$, repeat the word of **increasing** clocks $0\le t<b^j$ for $j=1$ or $2$, with update
$$
                     x'=\max(25D,G(x)-B-s(t)).
$$
Require a word with identical initial and terminal values and with peak at most $8b^2$. The word is reached by starting with the floor and iterating full words. Its intermediate states dominate any allowed trajectory entering anywhere, since every higher clock prefix increases the cost. Formula (3) of ThirdPassage evaluates $G$ exactly throughout the tested range. The certificate succeeds at order one for 4076 values of $b$ and order two for the other nine. No condition on an infinite path is tested by enumeration.

## 3. All floors

Use strong induction on the integral floor $H$. For $H\le25D$ the preceding bounds suffice. Otherwise choose $Y=b^l$ with $l$ as in (1). A new crossing into the excess above $Y$ enters with at most $H'=Dl<H$ by the digit bound. Use these parameters:
$$
 \begin{array}{c|c|c}
        &V&j\\ \hline
 10\le l\le25 & 8b^2 &6\\
 l>25 & b^m,\quad m=1+\max(10,\lceil\log_b(2Dl)\rceil)&2m .
 \end{array}
$$
Then $V\le b^{j/2}$, $H+(b^j+1)Dl<Y$ and $Y+V<b^{l+1}$. To check the middle inequality use $H\le Y/2$. In the second range $b^j\le\max(b^{22},4b^4D^2l^2)$ and both terms times $2Dl$ are smaller than $b^l-2Dl$ from $l=26$ onwards since $b\ge11$.

No initial entry can reach $Y$ in the clock block $[0,b^j]$. On each later block of $b^j$ inputs a positive prefix pays for the extra unit of digit sum at $Y$. The excess, while nonnegative, satisfies the upper comparison on the low clock with cost at least $B$. For the first range of $l$ use the small-floor assertion at $H'$, and for the second use the induction at $H'$. Both give peak at most $V$. On the last $V$ inputs of the block the low clock cost is at least $Dj/2$ by complementation. Every continuing excess at most $V$ has digit sum at most $Dj/2$ and therefore decreases by at least one. Consequently at the next boundary the excess is at most $H'$ if present, including in case of fresh crossings. The same bounds cover an original entry within a block. This proves (1) by first crossing. $\square$

For a physical use of the two ends of (2), see [RowMargins](../rivers/RowMargins.md).
