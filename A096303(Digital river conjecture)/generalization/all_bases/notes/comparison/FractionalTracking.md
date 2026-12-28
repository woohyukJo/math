# A finite witness with a relative error at either of two speeds

**Status.** Hand argument with the upper word of [MeshPassage](MeshPassage.md). We allow a fixed relative error in one finite witness, even at high orders. Its effect disappears in the limit of the target order. The witness order is held fixed in that limit.

Use $b\ge128$, $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$, one minimal rotation orbit $\mathcal P$ on a stable nonzero cycle modulo $D$, and $v\in\{0,1\}$. Use the phase condition
$$
                   x(t)-t+a-1\equiv2^t p_0\bmod D,\quad
                            p_0\in\mathcal P                         \tag{1}
$$
at the **actual** coefficient in each comparison. Put
$$
 \begin{gathered}
   L=b^5,\qquad b^{40}\le h\le b^{b^{b-3}},\qquad
   P=b^h,\qquad T=b^{h-v},\qquad \Gamma=b^{h-L},\\
                   -b\le a\le\lfloor b/2\rfloor+1 .
 \end{gathered}
$$
For every parameter in $\mathcal P$ suppose there is an ordered nonnegative upper witness at $a$,
$$
 U(i+1)\le F(U(i))+a-s(i),\qquad
    0\le i_0\le lT,\quad U(i_0)\le 2b(h+2),\quad 1\le l<b ,
$$
whose first attainment of $lP-\Gamma$ is during the last of the $l$ clock cells, by $lT$. The integer $l$ can depend on the parameter.

**Theorem.** At coefficient $A=a+4$ use the lower comparison $x'\ge F(x)+A-s(t)$ with (1), allowing extra nonnegative multiples of $D$. For a target $E=j b^n$, $1\le j\le b$, at all sufficiently large $n$ the path reaches $E$ by $E/b^v$ or stays within $O_b(1)$ below $E$ at that clock, in either of these cases.

* It starts at clock zero, one or two at height at least $P$.
* It starts at one of these clocks at height at least $-2DN$, using the signed digit $DN-1-s(-1-x)$ at negative inputs of order $N\ge n$, and is followed up to the first hit or the deadline. It does not leave the chart through the lower end.

The first case is ordinary and stays positive. Both statements extend to every fixed larger coefficient, with a sufficiently large constant floor in the first. For the second we take $N\ge n+1$ if $E>b^n$ when a whole signed interval is required. The formula for the digit at a nonnegative input always uses $s(x)$.

## 1. A large coefficient for a short recovery

Put $B=b^5$. From clock zero, one or two and any nonnegative height the lower comparison at coefficient $A'\ge6B$ reaches $Z=b^m$, $m\ge6$, by $Z/B$. No phase condition is needed here.

Consider the barrier $y\ge Bt$, attained after at most one initial step unless already stopped. When the integer quotients by $B$ of $y,Bt$ agree, $s(y)\ge s(t)$, so the barrier persists. Otherwise use the highest differing place $k\ge5$ and let $Y$ be the next multiple of $b^k$ above $Bt$. Then $Y\le y<Z$, $\nu_b(Y)=k$, and $Y/B-t\le b^{k-5}$. A loss of the barrier is a fall below $Y$ with deficit $w=Y-1-y'$ bounded by $D(k-5)-A'-2$. Thus $K=Dk\ge6B$. Up to clock $Y/B$ or a return, the deficit satisfies
$$
                      w'\le F(w)-5D-A'-s(Y/B-1-t).
$$
Its peak is at most $2.1K$ by the rounding proof of [MeshTracking, (3)](MeshTracking.md) for $K>b^2$. This bound is inside the chart and gives $s(w)\le0.08K$. A return by $Y/B$ restores the barrier. At clocks $Y/B+i$ while still negative relative to $Y$ the new deficit is at most $F(w)+1-K-A'+i$ for $0\le i\le3$. Hence the deficit is eliminated within three steps, each decreasing it by at least $0.9K$. On a nonnegative excess less than $3B$ one more step restores the barrier since $s(y)\ge s(Y)$ there. There is room since $Z-Y\ge b^k$. These estimates also give positivity in recovery. Thus the barrier is in force at the last clock if the target has not been attained earlier, proving the assertion.

## 2. The distance used to follow a witness

Put $p=h-\lfloor L/2\rfloor$, $s_1=\lceil\log_b(Dp)\rceil$, $s_2=\max(3,\lceil\log_b(Ds_1)\rceil)$ and
$$
              W=b^p+b^{s_1}+b^{s_2}+b^2,\qquad I=b^{p-2}.
$$
As $s_1\le b^{b-3}+1$, the calculation of [FourUnitSurvival, (7)](FourUnitSurvival.md) gives
$$
       F(u)\le W+4\quad(0\le u\le W,\ u\equiv4\bmod D),
       \qquad \Gamma<W<2b^p .
$$
If the witness has begun by $I$, its peak through $I$ is less than $2b^{p-1}$ by MeshPassage at order $p-2$. For a negative $a$ simply enlarge the upper coefficient to zero in this estimate. The entry allowance fits since $p\ge h/2$. This is the only place the proof needs a separate upper estimate on a very short initial segment.

## 3. Waiting, recovering and following

Use the waits of FourUnitSurvival, Sections 4–5, with $j=-v$ in its notation. The levels are multiples $Y$ of $P$, the clocks $C_Y=Y/b^v$, the orders $q=\nu_b(Y)\ge h$. Put
$$
                     V_q=(b+1)(2W+4bq).
$$
Approach within $W+\Gamma$ of a level in the last $b^{q-v}$ clocks before $C_Y$, or begin a wait above it in that time interval. A remaining deficit $z_-=Y-1-x$ satisfies, until return,
$$
              z_-'\le F(z_-)-Dv-A-s(C_Y-1-t).
$$
Its upper coefficient is at most $b$. In (8)–(9) of FourUnitSurvival we can use the same pivot proof since $\log_b W\ge p\ge b^{40}/2$. Explicitly at $l=\lceil\log_b(2W+4bq+1)\rceil$ take $s_0=\max(b^{10},\lceil\log_b(2bl)\rceil)$ and $10s_0^2<l-1$. Hence the bound $V_q<b^q/2$ applies. A fall when already above the level may change the watched level as in that proof, with new deficit at most $4bq'$ for the new order $q'$.

At a matched start translate by $(C_Y,Y)$, writing the time and position as $i,z$. At the signed origin take $q=N$. Until a new wait, on nonnegative inputs we have $z'\ge F(z)+A-s(i)$ and on a negative input $z=-1-w$,
$$
                  w'\le F(w)+1-Dq-A+s(i).                          \tag{2}
$$
In particular an initial deficit is at most $V_q$. We prove it is eliminated by clock $I$.

If $q\le b^p$, put $Z=b^{p+3}$. We have $V_q+1<Z$, and until reaching $z\ge0$, $y=z+Z$ satisfies
$$
                 y'\ge F(y)+D(q-p-3)+A-1-s(i).
$$
Indeed $s(y)=D(p+3)-s(w)$. The coefficient is at least $6b^5$ since $q-p\ge\lfloor b^5/2\rfloor$. Section 1 gives the required recovery by $Z/b^5=I$, and also keeps $y$ nonnegative. For $q>b^p$, $V_q\le 6b(b+1)q$. On this floor $s(w)\le D(4+\lceil\log_b q\rceil)$, and $s(i)\le Dp$ through $I$. Hence (2) decreases the deficit by at least $Dq/2$ at every step needed for recovery. This allows the initial clocks one and two as well.

Every fresh fall before attachment has deficit at most $D(h+1)+b+4$ using the upper bound for the clock digit sum in (2). As $s(i)=D(h-v)+l-1-s(lT-1-i)$ in the group, the reverse upper coefficient is at most $2b$. Apply FourUnitSurvival, (8), with $s_0=\max(b^{10},\lceil\log_b(3bh)\rceil)$ to bound these deficits by $b^{10s_0^2}<b^{p-1}$. Thus at the later of $i_0$ and the first nonnegative local input, the witness is within the tracking allowance $W$ from above, by Section 2. No completion can precede attachment unless a new wait has already begun.

Now (1) gives the gap residue four. Sections 4–5 of FourUnitSurvival apply without any further change. At a negative input the subtraction uses $1+s(U)=s(P+U)$ for $U<lP$. At an overshoot of the reference from above the new gap is at most $D(h+1)<W$. The last-cell condition in the hypothesis puts the near attainment within the time range for a wait. At a positive initial height at least $P$ begin with the first wait at $P$. At a signed origin use (2) directly. Upon reaching positive levels all waits and recoveries stay in positive original coordinates.

## 4. The last level

Select groups while the distance remaining from the matched level is greater than $bP$. A wait can reach the target early, or begin from below at the target within distance $W+\Gamma$. In the latter case the reverse bound from this **fixed** floor is independent of $n$. Otherwise any earlier positive level in $[E-bP,E)$ has order at most $h+1$ because $b^{h+2}\mid E$. At its matched clock the remaining distance is bounded at this fixed mesh, including the waiting deficit. Use the reverse bound at $E$ from this fixed floor through the deadline. Its finiteness also follows from [AnyStride](AnyStride.md). There are only finitely many matched levels below $E$, and no new level can exceed it before an actual hit in this procedure. This proves both conclusions.

At coefficient $A+d$ with fixed integer $d\ge0$ translate $x$ to $x+d$ at $A$. Subadditivity for the ordinary digit, or after adding $b^N$ if an input is negative and its translate is still negative, gives the lower inequality with the prescribed phase. In the sign-changing case $x<0\le x+d$, use $1+s(x+d)=s(b^N+x+d)\le s(b^N+x)+d$ for large $N$. A shifted hit leaves at worst a deficit below $d$ in the original rule. For $0\le t<E/b^v$ the clock complements within the entire simple target since $s(E/b^v-1-t)=j-1+D(n-v)-s(t)$. The reverse bound at coefficient $-Dv-A-d$ therefore keeps that deficit bounded until the deadline if necessary. In the signed case use $z\ge-b^q/2$ at the origin for the translated trajectory, so the extra $d$ cannot take the actual trajectory out of the lower chart. This completes the proof. $\square$

The [checks](verify_fractional_tracking.py) cover the clock change, the initial recovery, the margins and both values of $v$. For an application with a uniform exclusion above the tested range see [FastTrialGap](FastTrialGap.md).
