# Two additional units above an exact unit-speed path

Use a sufficiently large $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix a minimal stable rotation orbit $\mathcal P'$ of a nonzero cycle modulo $D$. Let $c$ be its first exact unit-speed coefficient from [FirstUnitCoefficient](FirstUnitCoefficient.md). Suppose at least one of its terminal records is an early hit. The other tags may have misses.

**Theorem.** Put $a=c+2$, $P=b^h$, $H=Dh$, $Q=P/b$ and $E=dQ$, $1\le d\le b$. Use the signed unit-clock comparison
$$
 x'=\begin{cases}
       F(x)+a-s(i),&0\le x<P,\\
       x+H-1-s(-1-x)+a-s(i),&-P\le x<0 ,
      \end{cases}
       \qquad x-i+a-1\equiv 2^i p\bmod D,\quad p\in\mathcal P' . \tag{1}
$$
Arbitrary nonnegative multiples of $D$ may be added to either update. Start at clock zero, $-2H\le x(0)<P$. For all sufficiently large $h$, the path has attained
$$
                              E-O_b(h)
$$
by clock $E$, or reached $P$ earlier. More precisely the conclusion holds through the given time without leaving through the bottom of the signed chart. In the absence of a hit of $P$ and for $d<b$, the endpoint satisfies
$$
                             x(E)\ge E-o_h(P). \tag{2}
$$
All constants may depend on the fixed base and the comparison data. No claim of a hit of $P$ by clock $P$ is needed.

This will suffice for the reduction of the number of unresolved coefficients to at most two. The proof uses short exact witnesses at $c$. We do not require a bound on the period or the error of any infinite periodic upper witness.

## 1. Mesh and tracking distance

Use
$$
  W=b^2+b^{b+3},\qquad k=\left\lfloor\frac{W}{100D}\right\rfloor,\qquad
  S=b^k,\qquad K=Dk .
$$
Throughout, take $h>k+3$. Thus $K\sim W/100$ as $b\to\infty$ and $k\ge2(\log b)^{35}$. The following two facts are from [ExactLiftMargins](ExactLiftMargins.md).

* If $0\le r\le W$ with $r\equiv2\bmod D$, then $F(r)\le W+2$.
* On the decreasing unit clock, from a floor $M\ge W$ the upper comparison with coefficient $-a$, on the negative of the chosen full stable cycle in doubling order, has peak at most $2bM$. Use (9) there with $H=M$ and $A=c$. This applies because $c$ is in interval (6) there and $-a\le-c$.

The first fact allows tracking an upper witness $U$ by a lower state $z$ with the same normalized phase when $U-z\le W$. For $0\le z\le U$ use subadditivity to get $U'-z'\le F(U-z)-2\le W$. For $U<z<bS$ on the ordinary chart we have $U'-z'\le D(k+1)-2<W$, by the digit bound when $U<bS$. Extra boosts on the lower path are harmless.

We will also use the comparison when $z<0\le U$, with a lower step at least
$$
                      z+K-1-s(-1-z)+a-s(i).
$$
Indeed $U-z\le W<S$ and
$$
         s(U)+1=s(S+U)\le s(S+z)+s(U-z)
                           =K-s(-1-z)+s(U-z).
$$
Thus the first tracking argument still works. This covers a negative input without changing the phase.

## 2. Waiting and the next start

Consider matched positions and times at multiples of $S$. At a positive such level $B$ put $n=\nu_b(B)$ and $K_B=Dn$. For the origin use $n=h$ and $K_0=H$. We allow at a starting clock $B$ the condition
$$
           x(B)\ge B\quad\text{or}\quad
       0\le B-1-x(B)\le R_B,\qquad R_B=2b\max(W,2K_B). \tag{3}
$$
This holds at zero. For $B>0$ one has $R_B<b^n/2$ since $n\ge k$.

**Waiting.** Suppose a level $B$ has been reached at $B-b^{\nu_b(B)}\le i\le B$. Stop if $x$ reaches $E$. Otherwise, by the time of the watched level or of a higher one condition (3) holds there. For a fall from $x\ge B$ to $x'<B$ at $i<B$, take the highest differing digit of $x,i$, of index $n'$. Let $B'$ be the next multiple of $b^{n'}$ after $i$. Then
$$
           n'\ge\nu_b(B),\quad B\le B'\le x,\quad \nu_b(B')=n'.
$$
Indeed $B$ is the first multiple of its own mesh after $i$. The prefix of $x$ down to that mesh $b^{n'}$ has digit sum at least $s(B')$. Adopt $B'$ as the level. The new deficit $r'=B'-1-x'$ is at most $Dn'+|a|+2$. Before the new deadline, while below $B'$, it satisfies
$$
                  r'\le F(r)-a-s(B'-1-i).
$$
Here $r$ denotes the current deficit on a continuing step. This follows by the two complements of equal length. The residue $r-(B'-1-i)-a+1$ is the negative of $x-i+a-1$, so the second fact in Section 1 bounds every deficit by $R_{B'}$. It stays within the required digit range and $x$ stays positive. A return above the watched level before its clock resumes the same wait. This proves the assertion by advancing time. It includes the possibility that $x$ is still at or above the level at the deadline. Watching a higher level is essential when the clock has much more than $k$ trailing zeros.

**Recovery.** From (3) at time $B$ consider the first cell, $0\le i<S$ in local time and $z=x(B+i)-B$. Stop this part whenever the next level $B+S$ has been attained. For $z<0$ the deficit $r=-1-z$ satisfies
$$
                       r'\le F(r)+1-K_B-a+s(i). \tag{4}
$$
For the initial negative run, while $i\le 2000b$, the two digit costs and $|a|+1$ together are $o(K_B)$ uniformly over $n\ge k$, since $R_B\le 205bK_B$ for large $b$. The deficit therefore decreases by at least $K_B/2$ until recovery by clock $500b$.

A fresh negative entry on $0\le i\le V S/b$ has deficit at most $K+O(b)$, where $V=C-c_-+6=o(b)$ is from [FiniteMesh](FiniteMesh.md). We show that all subsequent deficits on this range are below $2K$. Since $s(i)\le D(k-1)+V$, (4) gives $r'\le F(r)-D-a+V+1$. Use the pivot
$$
                      Y=(\lceil K/b^{b+2}\rceil+2)b^{b+2}.
$$
It exceeds every fresh entry and satisfies $Y=(1+o(1))K$ and $s(Y)\le b/50$ for large $b$. By subadditivity the excess over $Y$ has coefficient at most $-D-a+V+1+s(Y)\le-\lceil D/2\rceil-3$, and every fresh crossing has size $O(b^2)$ by the digit length of $Y$. The invariant ceiling of [SpeedB, Section 1](SpeedB.md) bounds the excess by $O(b^3)=o(K)$. This proves the bound by first crossing and validates (4). In particular, at every available clock from $500b$ to $VS/b$, $z\ge-2K$ unless the next level has been attained.

## 3. One group of cells

Suppose (3) at $B$ and $B<E-bS$. Apply [FiniteMesh, Section 3](FiniteMesh.md) to the normalized phase $2^B p\in\mathcal P'$. We obtain a witness at coefficient $c$ with target $tS$, $1\le t\le b-2$, starting at $i_0<VS/b$ and reaching the target by its clock. Write $U(i)$ for this witness. It starts at most at $K+3b$ and at clock
$$
                             i_*=\max(i_0,500b)
$$
is still at most $2K$. Indeed when some of these early steps are needed, the gains on the first $500b$ steps from the stated height are $O(b^2)$ each by the digit bound up to $2K$. These steps cannot reach the target.

At any time in this group when the next matched level is reached by its clock, stop the group and apply the waiting argument of Section 2. This includes a level already attained at the start of its cell. Otherwise, at local clock $i_*$ we have
$$
                         U(i_*)-z(i_*)\le4K<W
$$
by recovery. In particular the two local phases match, so $U(i_*)-z(i_*)\equiv2\bmod D$.

Track $U$ up to its first hit. At local time $i=qS+v$ with $0\le v<S$, as long as the next matched level has not been reached we have $z<(q+1)S$. If $z\ge0$, write $z=rS+y$, $0\le y<S$. Then $r\le q<b$. With $M=B/S$ we have
$$
 s(B+z)-s(B+i)=s(y)-s(v)+s(M+r)-s(M+q)
                      \ge s(z)-s(i) . \tag{5}
$$
The inequality uses subadditivity with $q-r<b$. If $z<0$, the tracked bound gives $z\ge-W>-S$. Complementation below $B$ and subadditivity on $B+i$ give the signed lower rule of Section 1, with $K_B\ge K$. At $B=0$ use (1) directly. Thus the comparison in Section 1 maintains $U-z\le W$. The tracking argument is used only while the actual state does not move ahead of its current cell. It never needs a bound on the amount by which a high carry can reduce the digit sum of such an advanced state.

At the witness hit, the actual position is at least $B+tS-W$. If the current level has been reached use waiting as before. Otherwise we are in the last cell, since $W<S$. Up to clock $B+tS$, any continuing deficit below $B+tS$ now starts at most at $W$, and uses the same decreasing-clock estimate as in Section 2 with this level. It stays at most $R_{B+tS}$, or there is a return to the level and we use waiting. This gives a later start satisfying (3).

Hence each group increases the aligned clock by at least $S$ or attains $E$ earlier. The level watched after an early crossing can be higher than originally planned, but it is below $E$ if $E$ has not been attained. All these arguments were valid through the first possible failure of the charts and exclude that failure.

## 4. Termination and retention

Continue until a hit of $E$ or a start $B\ge E-bS$ satisfying (3). If $B<E$, then $E-B$ is one of $S,\ldots,bS$, so $\nu_b(B)\le k+1$ since $h>k+3$. Consequently $R_B$ is bounded independently of $h$. This proves attainment of $E-O_b(1)$ by its own clock, in fact slightly more than asserted in the theorem.

If $d<b$, after a hit of $E$ use the deficit $E-1-x$ at any fall back below it. The first deficit is at most $H+O_b(1)$. On each continuing part the deficit satisfies the reverse rule with coefficient $-a$, by the common complement below $E=dQ$. The identity $s(E-1-i)+s(i)=s(E-1)$ holds for $0\le i<E$, since the digit of $i$ in units of $Q$ is less than $d$. For the position complement we stay within $Q$ places in value by [AnyStride, (2)](AnyStride.md), giving deficit at most $H+o_h(h)$ uniformly. Alternatively, from the first attainment of $E-O_b(1)$ while below $P$ apply AnyStride directly to $P-1-x$. Its floor is at most $P-E+O_b(1)$, so at the deadline $x(E)\ge E-o_h(P)$. This proves (2). $\square$

The [finite checks](verify_two_unit_transfer.py) verify the signed comparison, changed origins, waiting complements and the transfer of the tracking margin. They do not evaluate powers at the proof's mesh size.
