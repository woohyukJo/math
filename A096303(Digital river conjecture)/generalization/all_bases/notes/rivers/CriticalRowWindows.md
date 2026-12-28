# Row windows at the exact finite growth threshold

**Status.** Hand proof candidate with the two comparison certificates in [ThirdPassage](../comparison/ThirdPassage.md) and [UpperDigit](../comparison/UpperDigit.md). We work at any integer $b\ge11$. No exact exit hypothesis at the ordered upper threshold is imposed.

Write $D=b-1=2^\alpha m$, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. At any nonnegative drift a label means the cycle under doubling of $x+d\bmod m$. Fix a nonzero physical label $\mathcal R$. On its negative stable lift take the minimum $c$ of the coefficients $a_{\rm f}$ of [ExactFloor](../comparison/ExactFloor.md) over the minimal rotation orbits. Thus $c$ is the first coefficient at which a linear bound on all exact peaks fails on the full negative lift. Put
$$
 A=\lceil b/3\rceil,\quad B=\lceil3b/8\rceil,\quad
      I=\max(1,\lfloor b/12\rfloor-2),\quad
                \Delta=A-c,\qquad f=b-\Delta .
$$
By the common bounds $1-B\le c\le A$, $3\le f\le b$. The width formula also works at any smaller integer $A\ge c$ for which the same passage from clocks through $I$ holds without phase restrictions, taking the corresponding $f$.

## 1. Statement

Fix $0<\epsilon<1/2$. On a density-one set of heights $h$ take
$$
 \begin{gathered}
 P=b^h,\quad Q=P/b,\quad d=P-Dh-c,\qquad
 W=P b^{-\lceil(\log h)^{1/2+\epsilon}\rceil},\\
 N=b^{h+u},\qquad \sqrt h\ll_b u\ll_b\sqrt{h\log\log(10+h)}
 \end{gathered}
$$
with $u$ from [JumpLifetime, (2)](../comparison/JumpLifetime.md). Consider local inputs $X=iP+y\ge0$ of the label at drift $d$ with
$$
 \begin{gathered}
       0\le i\le N/b^2,\qquad -W\le y\le (f-1-1/b)Q,\\
       \text{also allowing }(f-1-1/b)Q<y<fQ\quad(i\le I).
 \end{gathered}                                                     \tag{1}
$$

**Theorem.** Every input of (1) first crosses $NP$ with offset between zero and $P b^{-h^{1/3}}$, using
$$
                     N-i+\sigma(X)\quad\text{steps},\qquad
                              \sigma(X)\in\{0,1\}.                 \tag{2}
$$
If $y>h^5$ then $\sigma(X)=0$. The bit in (2) records one extra step while below a row center.

At any external drift $e\ge0$, there are a common translation $Y$ with $NP\mid Y$, $Y+e\equiv d\bmod D$, and a common $n\le P$ such that
$$
  T_e^{N-i+\sigma(X)+n}(Y+X)=T_e^{N-i'+\sigma(X')+n}(Y+X')
$$
holds for two inputs of (1) **if and only if**
$$
                2^{\sigma(X)-i}(X+d)
                     \equiv 2^{\sigma(X')-i'}(X'+d)\pmod m .        \tag{3}
$$

This puts the right width on the first row at precisely $(1-\Delta/b)P$. The left width uses a stronger stopping result for starts at early clocks, rather than a boundedness assumption at $c$. It is smaller than the left width of [RowMargins](RowMargins.md), which uses the lower coefficient $-B$. The benefit here is the additional width on the right and the entrance restriction of Section 4.

## 2. Fresh entries on the negative side

Assign row $i$ to $X=iP+y$. Normally advance the row by one for each update. For nonnegative and negative inputs the tentative rules are
$$
 \begin{array}{ll}
 y'=F(y)+s(i)-Dh-c,                         &0\le y<P,\\
 v'=F(v)+c-s(i-1),\qquad v=-1-y,            &-P\le y<0.
 \end{array}                                                       \tag{4}
$$
In the second case a value at least $P$ for $v'$ requires keeping the old row index and subtracting $P$ from $v'$. Call this a hold. The local clock on the negative side is $t=i-1$. The phase $v-t+c-1$ is $-(X+d)$ modulo $D$. Every actual step doubles this phase, including a hold when it is computed in the new coordinates. The height on changing sign or holding is $O_b(h)$ for all the stated clocks.

We use [JumpLifetime](../comparison/JumpLifetime.md) for all minimal orbits simultaneously at $c$, with the smaller exponent $\epsilon/2$ to leave slack in the initial height. On the nonnegative depth side of (4) use only a portion up to its first negative output or hold. A portion at clock $0\le t_0\le N/b$ with height at most $W+O_b(h)$ must take one of these exits by clock $N-1$. The first $\alpha$ updates can be omitted for stabilization, since JumpLifetime allows clocks through $2N/b$. In particular every portion fresh at an early clock and any original negative input in (1) is covered.

There is a stronger bound after a delay. A fresh nonnegative depth of size $O_b(h)$ at a clock at least $h^3$ stays $O_b(h)$ until it turns negative. A hold is impossible on such a portion. For this use (2) of ExactFloor on orbits at their threshold, and the linear bound on the others. The same conclusion after a fixed number of stabilizing steps holds for a fresh entry not yet stable.

Thus a first hold can occur, but it is late. Indeed any initial depth in (1) or any fresh one begins below $W+O_b(h)$, and each gain below $P$ is at most $Dh+|c|$. Reaching $P$ requires more than $h^3$ updates on this portion. The new depth is small and late. The same holds for any subsequent fresh entrance, proving that **at most one** hold is possible.

## 3. The positive side and the last rows

On a fresh positive portion the first line of (4) can be written
$$
                   y'=F(y)+(Du-c)-s(N-1-i).
$$
As in [RowMargins, Section 2](RowMargins.md) we have $Du-c\le a(h)-1$ at the chosen jump. The floor $H^3$ of that note, with $H\le h<2H$, covers all new entries. Thus every such portion stays below $b^\ell$ where $\ell<h-10H^{1/3}$. This proves in particular that no row is skipped after a switch, by first crossing.

On an original positive portion at $i\le I$ take $V=fQ$, allowing $V=P$. For $w=V-1-y$ the update until a switch or exit gives
$$
                           w'=F(w)+A-s(i).
$$
Thus ThirdPassage forces the switch by clock $V$ without an earlier exit upwards. At other starting rows wait until $N/b^2$, as in RowMargins, Section 3, using the pivot $(f-1-1/b)Q$. The first two digits of $N-1-i$ in (4) are maximal before this waiting clock. They pay for the digit sum of the pivot in the upper bound on an excess, which therefore stays below $b^\ell$. This keeps $y<(f-1)Q$. Now complement at $(f-1)Q$ with local time zero. The extra clock digit costs one, and the coefficient is again $A$. Thus the first switch occurs by $N/b^2+P$. If $y>h^5$ initially, a switch to a negative value needs more than $h^3$ steps by the one-step loss bound $Dh+|c|$. There can then be no hold.

During the last $h^3$ inputs in (4) the clock digit sums at both arguments are $D(h+u)-O_b(\log h)$. Thus positive heights keep their sign, and on the negative side every depth strictly decreases by at least one. In particular no hold occurs there. A negative input at row $N$ would correspond to a nonnegative depth at clock $N-1$. The last such portion, measured since its most recent entry or hold, cannot have started by clock $N/b$, by Section 2. If it started later, its depth is $O_b(h)$ by the delayed bound and it cannot survive the last $h^3$ inputs. There is no new entry during these inputs. We conclude that at row $N$ the offset is nonnegative, and it is below $b^\ell$. Every earlier position is strictly below $NP$. This proves (2) and the first offset bound.

For (3) use the physical choice of $d_*,Y,n$ in RowMargins, Section 4, with $d=P-Dh-c$ here. The initial offset bound fits the positive first window there and the number of steps before it is (2). Thus the final residue test is precisely (3).

## 4. The remaining physical interval

For any fixed earlier starts on the label the jump bound before this block gives incoming offsets below
$$
         d-1+D(2h+u)=P+D(h+u)-c-1=P+O_b(h).
$$
The preceding prefix has digit sum one less, and the bound on the length of the entire placement prevents skipping a block of width $NP$. Thus at most $|\mathcal R|$ pairwise disjoint paths can have **any visit** to (1), by (3), also when different visits use different row indices. All other paths in such a family must first enter at an offset $x$ with
$$
                fQ\le x<P-W,\qquad W\le P-1-x<\Delta Q .           \tag{5}
$$
An offset just above $P$ would be in the first window of row one. In particular if $\Delta=0$ the number of permanent meeting classes on the label is at most its period.

Until row $N/b^2-1$ any such avoiding path necessarily has its ordinary depth in the interval
$$
               W\le v(t)<(\Delta+1+1/b)Q .
$$
Indeed the start of row $t$ in the usual unheld coordinate is at $tP+(P-1-v(t))$. Avoiding both windows gives the two bounds. A one-step sign change or a hold gives a point in the windows by the size of the reset, and every step is $P+O_b(h)$ throughout this range. This proves the assertion by induction from (5).

The [integer checks](../comparison/verify_jump_lifetime.py) test the row sign and hold, the one-step omission at the end and the phase correction. The analysis leaves both the interval in (5) and the possible difference in corrected residues between trajectories.
