# One more unit at the first fast coefficient, from base 128

**Status.** Fixed-base version of [FastOneUnit](FastOneUnit.md). The proof uses [MeshPassage](MeshPassage.md), the two integer certificates cited there, and a short one-digit check below. Its application removes a lower passage hypothesis from [DenseEntry](../rivers/DenseEntry.md).

Fix $b\ge128$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable cycle let $\mathcal P$ be a minimal rotation orbit in the sense of MeshPassage, $u=|\mathcal P|$, and let $g$ be the first exact coefficient for the line of speed $b$ as in [FastLines](FastLines.md). Write $\sigma$ for doubling. A comparison at coefficient $a$ has phase
$$
                        x(t)-t+a-1\equiv 2^t p\bmod D,\qquad
                        p\in\mathcal P .                             \tag{1}
$$
A hit on the stabilized list at $g$ is a first attainment by the deadline on arbitrarily high orders from a polynomial entry as in [SupportedRecords](SupportedRecords.md). This includes hits **at** the deadline.

**Theorem.** If there is any hit on that list, then at $a=g+1$ every sufficiently large ordinary launch at clock zero with (1) reaches
$$
                         E=j b^h,\qquad 1\le j\le b
$$
by clock $E/b+1$ without a previous negative output, for all sufficiently large $h$. More precisely either it hits by $E/b$ or the deficit at that clock is bounded in terms of $b$. The height cutoff on the launch is independent of $h$. Starts already at or above the target require no step.

If there is **no** hit, all tags have misses, and every sufficiently large ordinary launch at $g$ at clock zero succeeds at speed $b$ by [FastDelay, Section 5](FastDelay.md) under its assumption $g-c\le0.68b$. The no-hit alternative needs that gap bound here. The theorem in the hit case does not.

## 1. Mesh and short witnesses

We have $g\ge6$ by [PhaseCharge, (3)](PhaseCharge.md) and $g\le\lceil b/2\rceil+8$ by FastLines. For $g\ge\lfloor b/2\rfloor+2$ the lower estimate of [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md) already gives the result. In what follows assume $6\le g\le\lfloor b/2\rfloor+1$. Put
$$
 n=\max(24,1+\lceil\log_2 b\rceil),\quad B=b^n,\quad T=B/b,\quad
                         W=b^2,\qquad a=g+1 .
$$
In particular $n\le3b/16$. By MeshPassage, (4), at **each** prescribed parameter in $\mathcal P$ we may use an exact witness $U$ at $g$, starting at a clock $i_0$ with height at most $Dn+g$ and attaining $lB$ by $lT$ for some $1\le l\le u<b/2$. Take the witness through its first hit. The hit is in its last cell, by the construction there. The lower trajectory will use (1) at $a$. The only allowed changes to an update in this proof are nonnegative multiples of $D$ added to that lower trajectory.

## 2. Waiting at an aligned level

Use positive levels $Y$ divisible by $B$, with clock $C_Y=Y/b$, order $q=\nu_b(Y)$ and $K=Dq$. Here $\nu_b(Y)$ is the largest power **exponent** of $b$ dividing $Y$. Suppose in the last $b^{q-1}$ clocks before $C_Y$ we are below $Y$ with $v=Y-1-x$ and $0\le v<b^q$. On another step there,
$$
                    v'\le F(v)-D-a-s(C_Y-1-t).                     \tag{2}
$$
This follows by complementing both strings of low digits, whose lengths differ by one. From a deficit at most $\max(W,K)$, until return or the deadline we may use
$$
           v\le R_q=\begin{cases}
                    W+b & K\le W,\\
                    2.1K& K>W .
                  \end{cases}                                      \tag{3}
$$
For $K\le W$, a step from below $W$ reaches at most $W-1+2D-D-a<W+b$. From $W$ through $W+b$ the digit sum is at most $1+D$, so there is no increase.

For $K>W$ take $p'=\lceil\log_b K\rceil$. As in [SpeedB, Section 1](SpeedB.md) choose $K\le Z\le2K$ with $s(Z)\le\lceil b/2\rceil$ by rounding up to a multiple of $b^{p'-1}$ if its multiplier is small enough, and to $b^{p'}$ otherwise. On the excess over $Z$ the cost is at least $D+a-\lceil b/2\rceil$, and the crossing size is at most $Dp'$. For $p'\le6$ the ceiling $6b+\lfloor b/2\rfloor$ is invariant. Below $6b$ use $F(v)\le6b-1+D+5$ for the excess variable. On the remaining inputs its digit sum is at most $6+\lfloor b/2\rfloor$. For $p'\ge7$ use the bound $3bDp'$ of SpeedB. Each of these allowances is less than $K/10$. This proves (3) strictly inside the chart.

Here is the waiting convention of [FastTracking, Section 2](FastTracking.md). On attaining or coming within $W$ below a new level in its own clock cell, use (2) if below. Once above, wait to its clock unless the ultimate target has been hit. If the state falls below the watched level earlier, take the highest differing digit $q'$ of $x(t)$ and $bt$ just before the fall, and the **first** multiple $Y'$ of $b^{q'}$ above $bt$. As $bt<Y\le x(t)$ and $Y$ is in its last cell of order $q$, we have $q'\ge q$, $Y\le Y'\le x(t)$, $\nu_b(Y')=q'$ and $0<C_{Y'}-t\le b^{q'-1}$. For example at $q'>q$ the next multiple of $b^{q'}$ cannot be below the next multiple of $b^q$, which is $Y$. The deficit below $Y'$ after this step is at most $D(q'-1)-a-2$. Indeed the two digits first differing have difference at least one, the low clock digits cost at most $D(q'-1)$, and $x(t)\ge Y'$. Apply (2) at $Y'$ and continue there. This gives a matched start at this or a higher level with deficit at most $R_q$ using its own order. The chart bounds ensure positivity. Only levels strictly below the ultimate target can be selected after a fall while the target has not yet been reached.

## 3. Attaching after the wait

At a matched start set $i=t-C_Y$ and $z=x-Y$. Its normalized parameter is $\sigma^{C_Y}p$ at $a$, in the same orbit since $C_Y$ is a multiple of $T$. Select $U$ at $g$ for this parameter. Use at most $l$ cells. During cell $j$, $0\le j<l$, begin another wait if $z\ge(j+1)B$, including at the start of the cell. Thus, up to a stop, when $z\ge0$,
$$
                 z'\ge F(z)+a-s(i).
$$
In fact write $Y=M B$, $z=j'B+w$ with $0\le j'\le j$ and $i=jT+i'$ in that cell. Then $s(M+j')-s(M+j)\ge j'-j$ by subadditivity. On a negative input $z=-1-v$, as long as $v<b^q$ we have
$$
                   v'\le F(v)+1-Dq-a+s(i),                          \tag{4}
$$
by borrowing below $Y$ and using subadditivity at $C_Y+i$.

An initial negative run ends within $m_0=\lceil b/16\rceil+2$ updates. In fact while $v\le R_q$ the cost $s(v)$ is at most $2D$ if $K\le W$, and at most $D(p'+1)\le0.08K$ otherwise. The latter follows from $q>b$ and $K>b^{p'-1}$, separating $p'\le6$ and $p'\ge7$. Through these early clocks $s(i)\le D$. Hence every negative input reduces the deficit by at least $0.85K$, and $0.85K m_0>R_q$ for $K\ge24D$. This proves the recovery while keeping the state above zero in the original coordinates.

Before attachment a **fresh** fall below $Y$ enters with deficit at most $Dn$ by the nonnegative rule above. Since $i<lT$, write
$$
                s(i)=D(n-1)+l-1-s(lT-1-i).
$$
Thus (4) is bounded above by the reverse comparison with cost $D+a-l\ge\lfloor b/2\rfloor+7$. For $128\le b<1024$ we have $n=24$. The [integer check](verify_mesh_passage.py) retains just the units of the reverse clock, starts at $25b$, and iterates the $b$ inputs of costs $\lfloor b/2\rfloor+7+d$ for $d=b-1,\ldots,0$. At each step take the maximum of $25b$ and the output from the whole current floor interval. The second word ends no higher than it starts, and the peak in both words is below $W/4$. This covers every starting clock by restarts. For $b\ge1024$, PhaseCharge gives $g\ge n+3$. Indeed $0.431b/\lceil\log_2 D\rceil-1.14> n+2$ at 1024 and on every later dyadic band by the lower endpoint. Use the ceiling $(n+1)b+\lfloor b/2\rfloor$. Below $(n+1)b$ use digit sum at most $D+n$, and above use digit sum at most $n+1+\lfloor b/2\rfloor$. Subtracting $D+a-l$ preserves this ceiling, which is below $W/4$ in this range.

Begin tracking at the later of $i_0$ and the end of the initial negative run. If $i_0$ is later, the current deficit, if present, is bounded by $W/4$. Otherwise, through clock $m_0$ the witness stays below $W$ since
$$
                     Dn+g+m_0(2D+g)<W .
$$
Use first crossing here. In particular it did not finish during the initial recovery. In either case $U-z\le W$ at attachment, unless a new wait has already begun.

## 4. The gap and termination

The gap $U-z$ is $1\bmod D$ by the two coefficients and the choice of normalized parameter. Use
$$
                 F(d)\le W+1\quad(0\le d\le W,\ d\equiv1\bmod D)
$$
from [ExactLiftMargins, Section 1](ExactLiftMargins.md). For $0\le z\le U$ subadditivity preserves $U-z\le W$. If $z<0$ and $U-z\le W$, use
$$
   1+s(U)=s(B+U)\le s(B+z)+s(U-z)=Dn-s(-1-z)+s(U-z).
$$
This is valid since $U<lB$, $l<b/2$, and $-W\le z<0$. With (4) and $q\ge n$ it gives the same gap bound. For $z>U$ use the digit bound $D(n+1)$ on $U$ to obtain $U'-z'\le D(n+1)-1<W$. Consequently the actual trajectory remains in the chart and reaches or approaches $Y+lB$ within $W$ by its clock, unless stopped earlier for a wait. That approach is in the last cell because $W<B$ and the short witness itself hits in the last cell.

For a launch of height at least $B$ at clock zero, begin by waiting at $B$. Continue the matched starts while the remaining distance exceeds $bB$. Every wait advances the level by at least $B$ and never skips the target without hitting it. If the new watched level is $E$ with only a near attainment, the deficit is at most $W$, so (2) through its clock gives a bounded deficit by the first ceiling in (3), independently of its high order. Otherwise when the remaining distance is at most $bB$ and positive, the current level is of order at most $n+1$ since $b^{n+2}$ divides $E$ for large $h$. The state at its clock is within a fixed distance below $E$ or already above it. Until the first attainment of $E$ use (2) at $E$ from this fixed floor. The bound of SpeedB gives a fixed bound for the deficit through the deadline. All remaining clocks lie inside the last chart at $E$. One further update from bounded deficit reaches $E$ because the digit sum immediately below $E$ tends to infinity and $s(E/b)\le b$. This proves the theorem. $\square$

In the application in DenseEntry the lower input is at least $b^{h-1}/20$, eventually larger than $B$. The corresponding target is $(b-J_i-1)b^{h-1}$ with $J_i\ge1$. Its speed-$b$ deadline plus one is strictly less than $b^{h-1}$. If there is no hit on the preceding orbit, the fast failure itself was already excluded. Thus neither case needs a separate lower hypothesis at $g+1$.
