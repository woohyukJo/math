# Aligning prescribed arrivals at a physical carry

Write $D=b-1$, $m$ for its odd part, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$, with $b\ge2$ and $e\ge0$ fixed. A phase is $x+e\bmod m$. A label is its doubling cycle. All times used here are ordinary iteration counts, and no external change of $e$ is made.

[CrossingWindows](CrossingWindows.md) permits choosing when to change drift on each trajectory. An actual carry changes the local drift at a **position**. Here we choose two local drifts with that constraint. For any given two entrance offsets of the same phase, they can be made to meet even if they start almost a whole block step apart. Section 4 allows the offsets to vary. The open issue is how the actual entrances depend on the choice of the prefix.

## 1. Parameters and statement

Fix $2/3<\beta<1$. For an integer $h$ tending to infinity put
$$
 \begin{aligned}
 P&=b^h,\quad t=\lfloor h^\beta\rfloor,\quad W=b^{h-2t},\quad J=b^{h-4t},\\
 X&=b^{h-18t},\quad S=b^{22t},\quad Q=PS,\quad R=b^{25t}.
 \end{aligned}
$$
In particular $hS=o(R)$, $R=o(X)$, $X=o(J)$ and $SX/P=b^{4t}$. For any $A_0\in[2P,3P]$ and residue $a\bmod D$, consider
$$
 I=\{A\in[A_0,A_0+W]: A\equiv a\bmod D\}.
$$
Use [SingleDrift](SingleDrift.md) at size $J$ with a fixed allowed $\delta$ and prescribed residue $a+1\bmod D$. It supplies $d=J+o(J)$ and a common clock $n_*$. This choice is independent of $A\in I$ and of the entrance offsets.

For $A\in I$ put
$$
 \tau=(A+1-d)/D,\quad V=(b^{d-e}-1)/D,\quad
 Y_A=(Vb^\tau-1)Q,\quad Z_A=Y_A+Q .
$$
Then $s(Y_A)+e=A$ and $s(Z_A)+e=d$. The two blocks beginning at $Y_A,Z_A$ have widths $Q,b^\tau Q$. The local maps on their offsets are $T_A,T_d$. The step exiting the first block uses $T_A$.

**Theorem.** For any $0\le u\le v\le A_0+W/8$ with $u\equiv v\bmod m$, at least
$$
 \gg_b b^{h-34t} \tag{1}
$$
different $A\in I$ give a common visit at external drift $e$ from $Y_A+u$ and $Y_A+v$. For each such placement, the same point is visited by all starts with nonnegative offsets within $X/1000$ of either specified offset and congruent to that offset modulo $m$.

The same assertion holds for different phases on one label, calculated at drift $a$, if $v-u\ge X/8$. When $4R\le v-u<X/8$ it holds with the weaker conclusion of existence and with neighborhood radius $(v-u)/1000$. The hypotheses and the estimate are uniform over the offsets.

The width $Q$ is the same for every choice in the theorem. We can in addition prescribe the final phase to be any chosen member of the label, because the last $n_*$ doublings permute it.

## 2. Two possible arrivals

At $Z_A$ the following windows are available from [CrossingWindows, Section 1](CrossingWindows.md):
$$
 [0,X],\qquad [kd-X,kd]\quad(1\le k\le 5P/d).
$$
Indeed the exponent used at size $J$ is $h-4t$ and its sublinear correction $t'=\lfloor (h-4t)^\beta\rfloor$ is at most $t$. The available width is at least $X$ and the clock allowance $b^{h-4t-15t'}$ exceeds $5P/d$. Call the first window row zero. From arrival at offset $w$ in row $k$ use exactly $n_*-k$ further steps. All displacements fit within $b^\tau Q$ since the initial offsets are $O(P)$, $d=O(P)$, $n_*\le J$ and $\tau\gg_b P$. Two arrivals agree at the indicated final times precisely when the phases of their offsets plus $d$, each corrected backwards by $k$ doublings, agree.

During the first $O(S)$ steps before and including an exit at $Q$, the actual displacement differs from the number of steps times $A$ by at most $O_b(hS)$. This follows by summing the digit costs below $Q$. Whenever we specify a nominal first exit, we check the preceding nominal position is far enough below $Q$. Since the nominal positions increase, the same bound applied at a first premature exit rules it out.

Fix a phase $\xi$ on the common label and write $l$ for its period. Put $g=v-u$. In the case $g<X/8$ and $u\equiv v\bmod m$ we require simply
$$
 |u+nA-Q-X/4|\le X/100,\qquad 2^n(u+a)\equiv\xi\pmod m .
$$
Both trajectories first exit at step $n$ into row zero, even with the stated perturbations. Their previous positions are below $Q$ by at least $A-X$ up to $O_b(hS)$.

In the other cases let $v+a\equiv 2^\rho(u+a)\bmod m$ and set
$$
 z=\min(X/32,g/4),\qquad k\equiv 1-\rho\pmod l .
$$
We impose
$$
 \begin{aligned}
 |A-g-kd+X/2|&\le X/100, \\
 |v+nA-Q-z|&\le z/10,\qquad 2^n(v+a)\equiv\xi\pmod m . \tag{2}
 \end{aligned}
$$
Here $k>0$. When $g\ge X/8$, the allowed input perturbations are at most $X/1000$, and otherwise at most $g/1000$. The upper start therefore first enters row zero at time $n$, while the lower start at the same time is still below the cut by at least $g/2$. One more step puts the lower start at an offset
$$
 kd-X/2+z+\text{error},\qquad
 |\text{error}|\le X/100+z/10+X/1000+O_b(hS).
$$
This lies strictly between $kd-X$ and $kd$. The corrected phase there is $2^{n+1-k}(u+a)=\xi$ modulo $m$, giving the required meeting. Measured from the two original starts, the time of the lower minus that of the upper is $1-k$. This need not be positive.

## 3. Counting the placements

For the split in (2) choose the integers $k\equiv1-\rho\bmod l$ with
$$
 A_k=g+kd-X/2\in [A_0+W/3,A_0+2W/3].
$$
As $g\le A_0+W/8$, all these integers are positive, less than $5P/d$, and there are $\gg_b W/d$ choices. Use the interval $[A_k-X/100,A_k+X/100]$ for $A$. These intervals are disjoint. For the case without a split we may simply choose $\gg_b W/d$ disjoint intervals of the same length in the middle third, with no condition involving $k$.

For either case write $Z=Q+z-v$ or $Z=Q+X/4-u$ as appropriate. For $n$ in the prescribed class modulo $l$ require $Z/n$ to lie in the middle half of the chosen interval. The allowed range has length $\gg_b QX/P^2\asymp SX/P$, with $n\asymp S$. Thus $\gg_b SX/P$ such integers exist. If the tolerance is of order $X$, every $A\in I$ within $X/(1000n)$ of $Z/n$ works, giving $\gg_b X/S$ choices. These sets of choices are disjoint for different $n$ because $A\ge2P$ and $X=o(P)$. Multiplication gives
$$
 (W/d)(SX/P)(X/S)\asymp WX/(dP/X)\asymp b^{h-34t}.
$$
In the small split case simply round $Z/n$ to the nearest point of the progression. The error in $nA$ is $O_b(S)=o(z)$, proving existence. $\square$

## 4. Allowing genuine variation of the entrances

Keep the same $Q,d$ for all $A\in I$. Suppose that for each such $A$ we are given two entrance offsets
$$
 0\le u(A)\le v(A)\le A+C h
$$
with $C$ fixed, in the same label for $T_A$. Put $g=v-u$ and $f=A-g$. Let $\rho$ modulo $l$ be defined by $v+a\equiv2^\rho(u+a)\bmod m$. We need only the relative phase and the period to be fixed, not the individual phases.

**Proposition.** Take a consecutive subprogression of $I$ of span at least $40(l+1)d$ on which $l,\rho$ are constant. Suppose
$$
 |u(A+D)-u(A)|,\ |v(A+D)-v(A)|\le b^t \tag{3}
$$
for every adjacent pair there. Impose the two endpoint conditions
$$
 g\ge 4R\quad\text{unless }\rho=0,\qquad
 f\ge 4R\quad\text{unless }\rho=1\bmod l . \tag{4}
$$
Then at some $A$ of this subprogression the two physical points $Y_A+u(A)$ and $Y_A+v(A)$ meet.

**Proof.** We use a short tuning interval contained in the subprogression. Its span can be taken between $100P/S$ and $101P/S$, with rounding to the progression understood. For $w=u$ or $v$ and $z=R$ or $X/4$, choose $n$ by rounding $(Q+z-w(A))/A$ down at the left end of that interval. Then $S/5\le n\le S$ for large $h$. The values $w(A)+nA-Q$ start at most $z$ and within $4P$ of it. They increase by between $nD-b^t$ and $nD+b^t$ per step, pass $z$ by the right end, and thus come within $O_b(S)=o(R)$ of it. Throughout this tuning interval the oscillations of both $g$ and $f$ are
$$
 O_b((1+b^t)P/S)=o(X).
$$

If $g<4R$ anywhere, take a tuning interval containing that point. Here $\rho=0$ and $g<X/8$ throughout. Tune $u+nA-Q$ to $X/4$ and use row zero for both. If $f<4R$ anywhere, take a tuning interval containing such a point. Now $-Ch\le f$ and $|f|=o(X)$ throughout, with $\rho=1\bmod l$. One initial step from $u$ gives $T_A(u)=v+f+s(u)$, within $o(X)$ of $v$ and in its phase. Tune $v+nA-Q$ to $X/4$. Both trajectories enter row zero after $n$ steps from $v$ and $n+1$ steps from $u$. This covers the two exceptional allowances in (4).

We can therefore assume $g,f\ge4R$. Take points at the two ends of the middle half of the subprogression, rounding inwards. The sum of the changes of $g$ and $f$ between these points equals the length between them. At least one function has a positive net increase of at least $8(l+1)d$. Neither function is assumed monotone.

* If it is $f$, choose $k\equiv1-\rho\bmod l$ so that $kd-X/2$ lies strictly between the two endpoint values. At some intermediate point $f$ comes within $D+2b^t$ of that level by (3). A tuning interval beginning there has $|f-kd+X/2|=o(X)$. Tune $v+nA-Q$ to $R$. The calculation of (2), with $R$ in place of $z$, applies because $g\ge4R$. The corrected phases agree.
* If it is $g$, choose $k\equiv\rho\bmod l$ and approximate $g$ by $kd-X/2$ in the same manner. Tune $u+nA-Q$ to $R$. Both inputs cross on step $n$. Indeed the upper one's preceding nominal position relative to $Q$ is $R-f+o(R)$, which is negative with room for the digit costs. The entry of the upper input has offset $kd-X/2+o(X)$ and the lower one enters row zero. The phase of the upper input is multiplied by $2^{-k}$ modulo $m$, giving agreement.

In both cases $0<k<5P/d$. All the positions used before crossing are in the first block. This proves the proposition. $\square$

## 5. A condition on the original orbits

For a hypothetical nonmeeting pair at drift $e$ on one label take the **actual first entrances** at $Y_A$ and order their offsets. Uniformly for $A\in I$ these are at most $A+O_b(h)$, since each earlier step is $O_b(P)<Q$ and the preceding block has drift $A-1$. The shifted label at entry is the original label. Divide $I$ into disjoint consecutive pieces of span between $40(l+1)d$ and $41(l+1)d$, discarding a possible remainder. There are $\gg_b W/d\gg_b b^{2t}$ such pieces. In every piece at least one of the following must occur:

1. The relative phase changes.
2. An adjacent parameter step moves at least one ordered offset by more than $b^t$.
3. The offsets approach each other to within $4R$ with unequal phases, or approach opposite ends ($A-g<4R$) with phases that fail to agree after one step of the lower start.

All three conditions concern a fixed pair of actual orbits at $e$. The first two describe irregularity under **changing the location of a carry**, not a change of the external drift. The third records the precision lost in tuning an integer number of steps. This is a necessary condition, not a proof that any of the three events can be ruled out. In particular (1) for fixed offsets cannot simply be applied to the actual entrance functions.

## 6. An unaligned placement for arbitrary prescribed gaps

The precision restriction on different phases in Section 1 is not needed if we give up the requirement that the common translation be divisible by the full width $Q$. In this variant we can still make its digit sum plus $e$ lie in $I$. The local rule at a prescribed input now uses a borrow, so one cannot use the entrance calculation of Section 5 for this placement.

Fix $0\le u<v\le A_0+W/8$ on the same label at drift $a$, with $v+a\equiv2^\rho(u+a)\bmod m$. Put $g=v-u$. This time choose $d$ by SingleDrift at the same size $J$ with
$$
 d\equiv 2(a+v)\pmod D.
$$
Choose $k\equiv1-\rho\bmod l$ with $g+kd-X/2$ in the middle third of $[A_0,A_0+W]$. As in Section 3 there are $\gg_b W/d$ such positive $k$. Choose
$$
 |w-(g+kd-X/2)|<X/16,\qquad w\equiv a+v-1\pmod D .
$$
If $g<4R$ also require $w$ divisible by the least power of $b$ strictly above $g$. This is possible since $D$ is prime to that power and the spacing is $O_b(R)=o(X)$.

With $V$ as in Section 1 put
$$
 \lambda=(F(w)+2-d)/D,\qquad Z=V b^\lambda,\qquad Y=Z-1-w-v .
$$
The exponent is integral and $\gg_b P$. Also
$$
 s(Y)+e=F(w)+1-s(w+v)\in I,
$$
since the right side is $w+O_b(h)$ and congruent to $a\bmod D$. For $0\le z<b^\lambda$ we have the exact identity
$$
 T_e(Z-1-z)=Z+d+D\lambda-2-F(z).
$$
The upper start $Y+v$ goes to $Z$ in one step. The lower one $Y+u$ goes to $Z-j$ with $j=F(w+g)-F(w)$. We have $j=g+O_b(h)>0$ for $g\ge4R$, and $j=F(g)>0$ in the small case by digit separation. Its next step lands at
$$
 Z+d+D\lambda-1-j-s(j-1)=Z+w-g+O_b(h)\in Z+[kd-X,kd].
$$
These visits give exactly the same correction of the phases as in the split case of Section 2, now with one step from the upper start and two from the lower. Thus $Y+u,Y+v$ meet at drift $e$ with lag $1-k$.

This gives prescribed translated pairs with a gap as large as the order of the digit length of the translation. By contrast [PrescribedLag](PrescribedLag.md) fixes the number of steps of lag and increases the scale to fit a given gap. Here we choose a large lag in the required residue class. Both constructions choose the placement. Neither allows us to assume that both points already lie on any two given earlier orbits.

## 6. Prescribing a translated pair when the cut need not be aligned

If we give up divisibility of the common translation by $Q$, we can cover **any** positive gap in the range of Section 1, including tiny gaps between different phases. We retain the prescribed class of the translation plus $e$, and even an interval for its digit sum plus $e$. This variant does not identify a long first block acting by one fixed local drift.

Take $0\le u<v\le A_0+W/8$, $g=v-u$ and $v+a\equiv2^\rho(u+a)\pmod m$. This time choose $d$ by SingleDrift at the same size $J$ with
$$
 d\equiv 2(a+v)\pmod D.
$$
Choose any $k\equiv1-\rho\bmod l$ with $g+kd-X/2$ in the middle third of $[A_0,A_0+W]$. As in Section 3 there are $\gg_b W/d$ such positive $k$. Take
$$
 |w-(g+kd-X/2)|<X/16,\qquad w\equiv a+v-1\pmod D .
$$
If $g<4R$, also require $w$ divisible by the least power of $b$ strictly above $g$. This is possible since $D$ is prime to that power and the resulting spacing is $O_b(R)=o(X)$.

With $V$ the repunit of length $d-e$ set
$$
 \lambda=(F(w)+2-d)/D,\qquad Z=V b^\lambda,\qquad Y=Z-1-w-v .
$$
The exponent is integral and $\gg_b P$. We have
$$
 s(Y)+e=F(w)+1-s(w+v)\in I
$$
since the right side is $w+O_b(h)$ and congruent to $a\bmod D$. For $0\le z<b^\lambda$ the exact identity is
$$
 T_e(Z-1-z)=Z+d+D\lambda-2-F(z).
$$
The upper start $Y+v$ goes to $Z$ in one step. The lower one $Y+u$ goes to $Z-j$ with $j=F(w+g)-F(w)$. We have $j=g+O_b(h)>0$ for $g\ge4R$, and $j=F(g)>0$ in the small case by digit separation. Its next step lands at
$$
 Z+d+D\lambda-1-j-s(j-1)=Z+w-g+O_b(h)\in Z+[kd-X,kd].
$$
Thus we get exactly the same correction of the phases as in the split case of Section 2, with one step from the upper start and two from the lower. The two translates meet at drift $e$ with lag $1-k$.

This permits a gap comparable to the digit length of the translation. [PrescribedLag](PrescribedLag.md) instead fixes the lag and increases the scale to fit a given gap. Here we choose a large lag in the required residue class. Both arguments choose the placement. Neither allows us to assume the two translated points already lie on any given earlier orbits.

The [integer examples](verify_physical_switch.py) distinguish two checks. At small parameters they follow both physical trajectories with external drift zero through the change and to a common value. At larger parameters they check the rounding, the prescribed lag classes and the slack at the first crossing with a surrogate second drift, without assuming that this surrogate synchronizes a whole window.
