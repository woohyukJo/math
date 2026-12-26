# Moving the boundary between two meeting times within a row

Use $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, and $T_e(x)=x+s(x)+e$ on the nonnegative integers with $x+e>0$. A label is a doubling cycle of $x+e\bmod m$. Fix $0<\epsilon<1/50$ and take a sufficiently large base depending on it. Choose any nonzero label and the value $\Xi$ on its negative stable lift from [SpeedFront](../comparison/SpeedFront.md). Put
$$
   P=b^h,\qquad Q=P/b,\qquad H=Dh,\qquad
   c=A/b-\Xi,\qquad 4\epsilon\le c\le1-4\epsilon
$$
for any allowed integer $A$. Set $l_b=\lceil b^{19/20}\rceil$, $N=l_b(Q+1)$.

**Theorem.** For each fixed $e\ge0$ and all sufficiently large $h$, take a positive integer $U$ with
$$
            b\nmid U,\qquad s(U)+e=P-H-A .
$$
For example one may use a repunit. Put $Y=UP^2$ and $Z=Y-PQ$. Consider all physical starts on the chosen label of the form
$$
         X=Z+jP+x,\quad 0\le j\le\gamma_b P,\quad 0\le x<P ,
$$
where $\gamma_b>0$ depends on the fixed parameters. Assign
$$
 \sigma(x)=\begin{cases}
          0,&x/P\le c-\epsilon,\\
          1,&x/P\ge c+\epsilon .
        \end{cases}
$$
Exclude only the open interval in between. Then, simultaneously for all remaining starts, with $J(X)=j+\sigma(x)$,
$$
 \boxed{
  T_e^{\,Q+N-J(X)}(X)=T_e^{\,Q+N-J(X')}(X')
 \quad\Longleftrightarrow\quad
     2^{-J(X)}(X+e)\equiv2^{-J(X')}(X'+e)\pmod m .}                 \tag{1}
$$
In particular the right-hand part of one row and the left-hand part of the next have the **same** assigned correction. They fit together into a single interval of length at least $(1-2\epsilon)P-2$ across each internal row boundary. The split point can be chosen to within $1/b$ of any prescribed fraction in $[5\epsilon,1-5\epsilon]$. A different choice of $A$ changes the placement.

The construction holds at one external drift. The digit sum of the prefix changes at a **position** and forces the correction in (1). This assigns different numbers of steps to the two sides of almost an entire row. The unrestricted conjecture still requires control of actual entrances and alignment of phases.

## 1. Two consecutive blocks

The second block beginning at $Y$ has width $P^2$ and local drift $d=P-H-A$. The block of width $PQ$ beginning at $Z$ has prefix $Ub-1$ in units $PQ$ and effective drift
$$
                 d_-=P-H-a,\qquad a=A+1-D ,
$$
because $s(Ub-1)=s(U)-1+D$. The first block thus has $a/b=\Xi+c-1+2/b<\Xi-3\epsilon$ for sufficiently large $b$.

In the first block use $X_{\rm current}=Z+(i+1)P-1-v$, beginning with $i=j$ and $v=P-1-x$. Until a repetition, $v$ has the positive update $F(v)+a-s(i)$ with $F(v)=v+s(v)$, and on the negative side
$$
                        v'=v+H+a-s(i+1)-s(-1-v) .
$$
A tentative output at least $P$ holds the clock and subtracts $P$ from the tentative depth. These rules use the block of the **input**, so the negative formula is needed only for $i+1<Q$. The phase of $v-i+a-1$ is the negative of the shifted physical phase. After $\alpha$ ordinary steps this phase is stable. We detail the two cases below, also when the initial phase was not stable.

## 2. The left-hand part reaches a small neighborhood

Assume $x/P\le c-\epsilon$. We claim there is an early repetition. Set
$$
                     p=\lceil b(\Xi+\epsilon/3)\rceil-a .
$$
Then $1\le p<b$ and $p/b=1-c+\epsilon/3+O(1/b)$. The excess over $pQ$ begins at least at $\epsilon P/2$. If a repetition occurs during the first $\alpha$ steps it is already early. Otherwise this excess is still at least $\epsilon P/3$ at the stable entry. Until the repetition its nonnegative rule has coefficient $a+p$ and target $(b-p)Q$ since the digits add exactly.

It cannot leave through zero before that target. Indeed for the excess $u$ use the upper comparison for $P-1-u$ on the decreasing clock $P-1-i$ with coefficient $-a-p$. By [AnyStride, (2)](../comparison/AnyStride.md) the gain in this complement is $o_h(P)$ at fixed base from the floor $(1-\epsilon/3)P$, allowing rounding. Now [SignedFront, (3)](../comparison/SignedFront.md) at margin $\epsilon/5$ forces passage through the target. Choose $\gamma_b$ small enough for the allowed initial clock there and below $1/(4b)$. The proposition for target $P$ in that note suffices: without a crossing of $(b-p)Q$ by $Q-2$, at most two further steps of size $O_b(h)$ could not give a hit or a bounded deficit at $P$. We may use the untruncated comparison for those steps. This proves the claim.

After the reset all nonnegative portions have initial height $O_b(h)$ and coefficient $a$ on the original clock, with $a/b<\Xi-3\epsilon$. By SpeedFront the peak of each is below $\epsilon P/4$ for large bases and then large $h$. Negative deficits from a fresh entry have size $O_b(h)$ throughout, by the reverse estimate of [WideLinearRows](WideLinearRows.md). In particular there is no second repetition or skipped row.

At clock $Q-1$ the number of steps is $Q-j$, because of the one repetition. The position relative to $Y$ is $-1-v$. If $v<0$, this is the first arrival in the second block, at offset $O_b(h)$. Otherwise take one further step. It gives an offset between $(1-\epsilon/3)P$ and $P+O_b(h)$. In the first case assign row zero in the second block, and in the second case assign row one.

## 3. The right-hand part retains its position within the row

Suppose $x/P\ge c+\epsilon$. Here $v\le(1-c-\epsilon)P$ initially. This bound has slack against the pivot
$$
                     pQ,\qquad p=\lceil b(1-c-\epsilon/2)\rceil .
$$
Before any departure from the chart the first $\alpha$ steps change $v$ by at most $O_b(h)$; in particular there is no early repetition. Each nonnegative excess over the pivot has coefficient $a+p$, satisfying
$$
                         (a+p)/b\le\Xi-\epsilon/3
$$
for large $b$, and enters at most at $O_b(h)$. Apply SpeedFront from the crossing clock to bound the excess by $\epsilon P/8$. The same reverse estimate as above applies to every negative excursion. These estimates verify the chart through the exit, with no repetition and $v\le(1-c-\epsilon/4)P$ throughout.

At clock $Q-1$ only $Q-1-j$ steps have been used. If $v<0$ the first arrival above $Y$ is already present at offset $O_b(h)$ in row zero. Otherwise one more step lands at an offset in $[(c+\epsilon/5)P,P+O_b(h)]$ in row one. No earlier input has crossed $Y$ in either section since negative depths are $O_b(h)$ and the clock was then at most $Q-2$.

## 4. Returning to the same time

In both sections the second-block coordinates meet (2) of [FrontRows](FrontRows.md) at margin $\epsilon/10$. In particular the row-one window begins at $(c+\epsilon/10)P$, and the bounds $c\le1-4\epsilon$ and $h=o(P)$ give the required slack. The bound in row zero is a fixed positive fraction of $P$ at the chosen base. The incoming label is correct at drift $d$, since $Y\equiv s(U)\bmod D$. The second-block trajectories used there stay inside: their length is $O(b^{19/20}Q)$ and each step is $P+O_b(h)$ while inside, with $b^{19/20}/b\to0$.

Write $i'=0$ or $1$ for the assigned second row. The steps used on entry are exactly
$$
                         Q-j-\sigma(x)+i' .
$$
The further $N-i'$ steps cancel this last correction. The phase at entry is the original one doubled for each actual step. Hence the corrected phase in the second block is $2^{Q-J(X)}(X+e)\bmod m$, proving (1) in both directions. $\square$

## 5. Scope of the split

For two starts within one row on opposite sides of the excluded band, the lower start takes exactly one more step in (1). The required relation is therefore that the phase of the upper start be twice the phase of the lower. This is a spatial choice of lag, unlike prescribing the lag separately on each trajectory. The theorem only counts the phases of the starts already in the stated region. There is no assertion that one can move the band while holding the first entrance offsets of earlier trajectories fixed.

The [integer checks](verify_split_rows.py) use both signs at the carry and verify the correction, the two translated coefficients and the first arrival bounds in local coordinates. They also follow short paths to their first crossings. They do not estimate $\Xi$ or a cutoff on $b$.
