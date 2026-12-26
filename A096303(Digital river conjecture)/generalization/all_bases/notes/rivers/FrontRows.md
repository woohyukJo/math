# Single-drift intervals for every nonzero cycle

Put $D=b-1=2^\alpha m$ with $m$ odd and $T_d(x)=x+s_b(x)+d$. Fix $0<\epsilon<1/20$. Use a sufficiently large base in terms of $\epsilon$ and **any** nonzero physical label $\mathcal R$ modulo $m$. Let $\Xi$ be the endpoint of [SpeedFront](../comparison/SpeedFront.md) on its negative stable lift modulo $D$. Put
$$
             P=b^h,\qquad Q=P/b,\qquad R=Q/b,\qquad
                      d=P-Dh-A .
$$
Consider all integers $A$ with
$$
                      \Xi+2\epsilon\le A/b\le1+\Xi-2\epsilon .       \tag{1}
$$

**Theorem (hand argument).** There are constants $\epsilon_b>0$ and a cutoff on $h$ such that for every $A$ in (1), all sufficiently large $h$ and all pairs $(j,x)$ on this label at drift $d$ satisfying
$$
          0\le j\le\epsilon_b P,\quad x\ge0,\qquad
           -(1+\Xi-A/b-\epsilon)P\le x-jP\le\epsilon_b P ,           \tag{2}
$$
the meetings at the following common clock with row correction are given by
$$
 \begin{gathered}
                    l_b=\lceil b^{19/20}\rceil,\qquad N=l_b(Q+1),\\
 \boxed{\quad T_d^{N-j}(x)=T_d^{N-j'}(x')
       \quad\Longleftrightarrow\quad
              2^{-j}(x+d)\equiv2^{-j'}(x'+d)\pmod m .\quad}           \tag{3}
 \end{gathered}
$$
All steps are ordinary steps at this one drift. The constants $\epsilon_b$ and the height cutoff can depend on $\epsilon$ and need not be effective. They may be chosen simultaneously over the finitely many labels and coefficients at this base.

In particular the following conclusions hold uniformly over nonzero labels.

* With $A=\lceil(\Xi+2\epsilon)b\rceil$ the left width is at least $(1-3\epsilon-1/b)P$.
* At least $(1-4\epsilon)b-1$ distinct drift residues modulo $D$ are available, each with a left width of at least $\epsilon P$. Thus an arbitrarily large fraction of the residues has a positive linear width as $b$ increases.

Earlier [SuccessiveRows](SuccessiveRows.md) gave this asymptotic coverage for long cycles. Here there is no hypothesis on the cycle length or its distribution. The theorem does not include every offset at one drift and does not identify all phases within a label.

## 1. From a large entry to a small fraction

Use the physical coordinates and sign rules of [GapRows, (4)](GapRows.md) on each cell of $Q$ clocks. A cell beginning at $pQ$ has coefficient $a=A-p$. Up to $l_b$ cells we have
$$
                   \Xi+\epsilon\le a/b\le1+\Xi-2\epsilon
$$
for all large $b$. The ordered phase is always in the same stable cycle after at most $\alpha$ actual steps, which are harmless with (2). Use clock $i=j-1$ at the first input if $j\ge1$, and at $j=0$ take the first step separately as in [LinearRows](LinearRows.md). The resulting initial depth, allowing the stabilization steps, is no greater than $(1+\Xi-A/b-\epsilon)P+O_b(h)$ and at least $-\epsilon_b P-O_b(h)$. We can make the initial clock and the negative allowance small enough for [SignedFront, (3)](../comparison/SignedFront.md) by taking $\epsilon_b$ sufficiently small. There is no chart exit or repetition on those preliminary steps since both margins from a chart edge are a fixed positive fraction of $P$ at this base.

If there is a hit of $P$ on the first cell, its clock is at least
$$
                            (A/b-\Xi+\epsilon/2)Q .                  \tag{4}
$$
To see this apply the no-phase increase bound (7) of [SpeedBCeiling](../comparison/SpeedBCeiling.md) on the last nonnegative portion. For an initial allowance above $1/4$ the same argument applies up to the first hit: subtract the next spatial pivot in the proof of that estimate. Until this height the pivot is at most $P$, so every changed coefficient remains within $4b$ in absolute value. The error is still $O(b^{-1/12})+o_h(1)$. A fresh nonnegative portion enters at height $O_b(h)$.

On a repetition the physical clock is held, and the reset has height $O_b(h)$. For all remaining inputs in this cell subtract the multiple of $R$ at or immediately before the reset clock from time. Its weight is at least $A-\Xi b+\epsilon b/2-2$. Every nonnegative portion after the reset thus has effective coefficient at most $b(\Xi-\epsilon/3)$ and at least $-2b$, with exact time-prefix addition. The upper part of SpeedFront over a single period $Q$ excludes every fixed positive fraction of $P$ from these polynomial entries for large bases. On a negative portion the magnitude is $O_b(h)$ by the reverse estimate in [WideLinearRows](WideLinearRows.md). Thus there is no second repetition and the terminal depth is at most $\theta P/4$ for $\theta=\epsilon/100$ after increasing the base and height cutoffs. If there is no hit by the deadline, SignedFront gives a bounded deficit. Count the repetition on the next input at the boundary as belonging to this cell, just as in GapRows, Section 2. The reset then also meets the stated allowance.

## 2. Reducing the number of smaller cells

For the remaining steps keep $\theta=\epsilon/100$. We detail a version of the reduction of SuccessiveRows which needs only fixed margins. Suppose the current initial depth is at most $j'Q+O_b(h)$ with $1\le j'\le\theta b$ and negative part $O_b(h)$. Before the first hit subtract $j'Q$ in space on any nonnegative portion over that pivot. The new coefficient $a+j'$ is at most $b(1+\Xi-\epsilon)$. The upper timing estimate of SignedFront, Section 1, applies with a slightly smaller margin. Its proof at $Y_v=vQ$ gives a first hit no earlier than $vR-O_b(1)$ from polynomial height at any clock. Indeed project from the cut at $(v-1)R$ using the small positive excess or a fresh crossing. The bounded lead on the smaller power is sufficient.

It follows with $v=b-j'$ that the repetition in this cell cannot precede $(b-j')R-O_b(1)$ in local time. At the reset or at $(b-j')R$, whichever is later, the post-reset height is $O_b(h)$. There is no further hit in the bounded number of steps before that time. Split the last $j'R$ clocks into groups of four $R$-intervals, allowing a shorter last group. Consider group $r+1$, counting from zero with $0\le r<\lceil j'/4\rceil$, and the excess over $rQ$. The time prefix at the group start has weight at least $b-j'$. Thus the coefficient on this excess until a first hit of $Q$ is at most
$$
                    a+r-b+j'\le b(\Xi-\epsilon)
$$
for all large $b$. The first group may begin with the small reset or receive it later. At each following group the pivot has not yet been reached, by induction. Each fresh crossing has height $O_b(h)$ and on four $R$-intervals SpeedFront bounds the excess by $\theta Q/4$. This applies to all positive portions. Negative inputs are dealt with as in Section 1. The proof works up to any proposed second hit and excludes it.

The new allowance is therefore $\lceil j'/4\rceil Q$ if $j'>1$. For $j'=1$ it is $\theta Q/4$. Again a first miss at the deadline requires only the boundary repetition and has the same bounds. Starting with $j'=\lceil\theta b/4\rceil$, at most $2+\lceil\log_4 b\rceil$ cells give the small fraction $\theta Q/4$.

One more cell brings the entry to $O_b(h)$ in magnitude. Apply the cap of SignedFront on its successive intervals of time $R$ and space $Q$. The bound $\theta Q/4$ fits also after any fresh start. The first hit is in the last such interval and no earlier than $2\theta R$ clocks before its end, by SpeedBCeiling as in SuccessiveRows, Section 3. After the reset remove the first two digits of the local time prefix in units of $R/b$. Its weight is at least $2D-2b\theta-2$. Hence every nonnegative portion has coefficient at most $-\lceil D/2\rceil-3$ since $a/b\le1+\Xi-2\epsilon\le3/2-2\epsilon$. The invariant ceiling gives height $O_b(h)$ by induction over these finitely many subintervals at fixed $b$. The same is true on the negative side and after the repetition for a missed deadline. Each later cell preserves this small allowance. All completed cells have used one extra step for a repetition, with the boundary convention of Section 1.

## 3. Two consecutive classified cells

There are only $O(b^{9/10})$ integer coefficients within $\lceil b^{9/10}\rceil$ of either endpoint $l,r$ of TwoStates. The consecutive coefficients $A-p$ of the remaining cells therefore contain two consecutive classified ones in the same case of SignedFront, since $l_b=b^{19/20}+O(1)$ and only $O(\log b)$ cells have been used. In the upper or lower case a common deadline tag already gives a common hit pair or a common missed value in the first of these cells. In the middle case the next cell resolves any ambiguity by [GapRows, Section 2](GapRows.md). This step uses the rotation by $Q+1$ at one repetition.

For two starts with equal corrected phase in (3), the deadline tags agree in each of these comparisons by counting the preceding repetitions. In detail, in the cell numbered $p$ from zero, reaching the tentative deadline uses $(p+1)Q+p+1-j$ steps, with a first hit read earlier by its lead. A common recorded position gives equality at that tentative time after advancing by the lead if necessary. Continue at the same drift to the requested time. The converse follows from the physical phase doubling at every step. Finally $d\equiv1-A\bmod D$ and the interval of integers in (1) has length below $D$ for sufficiently large $b$. This gives the residue count. $\square$

The [integer checks](../comparison/verify_signed_front.py) include the prefix changes, the number of reductions and the charged time at a missed cut. The proof fixes the width loss before increasing the base.
