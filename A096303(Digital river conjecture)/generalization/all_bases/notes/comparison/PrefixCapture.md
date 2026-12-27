# Merging nearby positions by their leading digits

Fix a sufficiently large $b$, put $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On a nonzero stable doubling cycle modulo $D$, use the full upper coefficient $a_0$ and the raised coefficient $C$ of [RaisedCoefficient](../rivers/RaisedCoefficient.md). Let $a_0\le a\le C$. Consider ordinary nonnegative positions with the same normalized phase in
$$
                 x'=F(x)+a-s(t),\qquad x-t+a-1\equiv2^t p\bmod D.
$$
Here $p$ is on this cycle. We work at fixed $b$ and then large $N=b^k$. Give $(0,1)$ the probability laws
$$
                   d\mu(x)=dx,\qquad d\nu(x)=-\log(x)\,dx .
$$
The second law is the distribution of the product of two independent uniform variables.

**Theorem.** There is a finite union $W\subset(0,1)$ of closed intervals, depending on the base, cycle and coefficient, and a fixed $\epsilon_b>0$ such that the following holds. For $v\in W$ take **any** two starts at the same nonnegative integer clock $t_0\le\epsilon_b N$ within $\epsilon_b N$ of $vN$, with the required phase. They meet at equal clocks by clock $N$ and remain nonnegative up to that meeting. The positions until the meeting are $O_b(N)$. One can require
$$
 \begin{array}{ll}
     \min(\mu(W),\nu(W))>0.515 &\text{if }\ell\ge b^{3/4},\\
     \min(\mu(W),\nu(W))>\rho &\text{on all cycles},
 \end{array}                                                       \tag{1}
$$
where $\ell$ is the period and $\rho>0$ is absolute. The constants and the threshold in $N$ can be chosen simultaneously over the finitely many data at a given base.

The argument uses no change of clock speed in the definition of the recurrence. A spatial prefix raises the effective coefficient into the range where the comparison advances $b$ position units per clock. A carry across that prefix is excluded until the two paths have met.

## 1. The window inside a prefix

Use $\Xi$ from [SpeedFront](SpeedFront.md) and let $r$ be the first high phase of [TwoStates](TwoStates.md), the least cycle representative above $D/2$. Fix a small absolute $0<\epsilon<1/100$. Choose a prefix of length $1\le l\le6$, allowing leading zeros:
$$
        z=\lfloor b^l v\rfloor,\qquad \lambda=b^l v-z,\qquad
        E=N/b^l,\quad Q=E/b,\quad R=Q/b,\quad A=a+s(z).
$$
The following conditions suffice, with $J=\lceil\sqrt b\rceil$:
$$
 \begin{gathered}
     1\le z,\quad z\bmod b\le D-J,\qquad A\ge r+\lceil b^{9/10}\rceil,\\
     \Xi+3\epsilon\le A/b\le1+\Xi-3\epsilon,\qquad
           2\epsilon\le\lambda\le1+\Xi-A/b-2\epsilon .              \tag{2}
 \end{gathered}
$$
Take $\epsilon_b$ sufficiently small after fixing the base, so the actual starting fraction within this prefix lies in $[\epsilon,1+\Xi-A/b-\epsilon]$, and the initial clock fits (3) of [SignedFront](SignedFront.md) at length $Q$. All these choices can use a minimum over $l,A$.

In the cell beginning at clock $jQ$ use the position pivot $(z+j)E$. Before its next target, in local clock and position, the rule is that of SignedFront at the **same** $A$. Indeed $s(z+j)=s(z)+j$ and $s(j)=j$ for $0\le j<J$, and the negative part at an interior pivot uses signed order $\log_b E$ since $b\nmid z+j$ there. The first cell starts above its pivot and a drop below it by a fixed fraction of $E$ is impossible by complementation and [AnyStride](AnyStride.md). The translated phase agrees with the original one up to the clock rotation. After a first attainment of the next pivot the excess on a nonnegative portion has upper coefficient $A+1$ by subadditivity. In this application there is **no held clock**.

We detail the reduction to the small input window of SignedFront. Its lower bound gives attainment by the end of a cell or a bounded deficit. A fall below the new pivot after attainment leaves deficit at most $O_b(k)$ at the end of the cell. In fact on the deficit $u$ the two complements give the reverse rule with coefficient $-A-D$ and decreasing local clock, exactly as in [SpeedBRecords, (4)](SpeedBRecords.md). Apply AnyStride to the $O_b(k)$ entrance at a fall. These estimates also validate the chart by first crossing.

In the first cell the upper estimate [SpeedBCeiling, (7)](SpeedBCeiling.md), as used in [FrontRows, Section 1](../rivers/FrontRows.md), excludes a hit before local clock $(A/b-\Xi+\epsilon/2)Q$. On nonnegative excesses after that hit remove the multiple of $R$ at or before the hit from time. Its digit weight is at least $A-\Xi b+\epsilon b/2-1$. Thus the upper coefficient is below $b(\Xi-\epsilon/3)$ for large bases, even with the extra unit above. By SpeedFront the new excess at the deadline is at most $\theta E/4$, where $\theta=\epsilon/100$. A fresh crossing has size $O_b(k)$. All upper estimates stop at a proposed first violation, so no other prefix needs to be used.

Here are the details for subsequent cells, following the reduction in FrontRows, Section 2. Suppose the positive part at the beginning of a cell is at most $j'Q+O_b(k)$, $1\le j'\le\theta b$. Remove $j'Q$ from position on the final nonnegative portion reaching the next target. Its coefficient is $A+j'$ with fixed upper slack in SignedFront. The first attainment is therefore no earlier than $(b-j')R-O_b(1)$ by the bounded-lead projection at the interior cut in that note, from polynomial entry. At that clock or the later attainment, the new excess is $O_b(k)$.

Divide the last $j'$ periods of length $R$ into groups of at most four. In group $i+1$ from zero use the excess above $iQ$ measured from the new pivot. On nonnegative portions the adjusted coefficient after subtracting the group clock prefix is at most
$$
                     A+1+i-b+j'\le b(\Xi-\epsilon) .
$$
The initial entry or each crossing is $O_b(k)$, since by induction the previous group has not reached this pivot. SpeedFront at this smaller scale bounds the extra gain in the group by $\theta Q/4$. Thus $j'$ can be replaced by $\lceil j'/4\rceil$ if $j'>1$, and by a positive allowance $\theta Q/4$ if $j'=1$. A missed target only gives the bounded deficit above. Starting at $\lceil\theta b/4\rceil$, after $O(\log b)$ cells the positive part is below $\theta Q$.

One more cell gives absolute size $O_b(k)$. Apply the cap in SignedFront, Section 1, successively at mesh $R$ in time and $Q$ in space. The hit can occur only in the last $2\theta R$ clocks by the cap and SpeedBCeiling, so the sum of the first two clock digits after it is at least $2D-2b\theta-2$. The upper coefficient on positive excesses is at most $A+1-2D+2b\theta+2\le-\lceil b/2\rceil-3$, using $\Xi\le1/2$. The invariant ceiling in [SpeedB, Section 1](SpeedB.md) on the remaining subintervals gives the bound. The negative part was already controlled.

The next cell supplies a common hit for the two paths by case 3 of SignedFront, since the normalized phases coincide and the local clocks agree. The signed convention below an interior pivot is the one with zero extra boost. There are fewer than $J$ cells, all completed by $JQ<N$. This proves the window assertion.

## 2. Total mass of usable prefixes

First consider $\ell\ge b^{3/4}$. By [GroupSpeed](GroupSpeed.md) the cycle measures approach length measure, $r/b=1/2+o(1)$ and $1-U=1/2+o(1)$. Since $1-U\le\Xi\le1/2$, we also have $\Xi=1/2+o(1)$. On any subsequence we can pass to a further subsequence with
$$
                \Xi-a/b\longrightarrow\beta\in[1/2,2/3]
$$
by [HalfCell, Section 1](../rivers/HalfCell.md), [FasterMargin](FasterMargin.md) and the bounds on $\Lambda$ there.

Under $\mu$ the first seven digits divided by $b$ tend jointly to independent uniforms on $[0,1]$. Under $\nu$ the limiting first coordinate has density $-\log x$ and the other six are still independent uniforms, also independent of the first coordinate. For example approximate the integrable density in $L^1$ by continuous functions and use uniform continuity on each first-digit interval. The remainder after digit $l$ differs from the next normalized digit by at most $1/b$.

Write $X_1,\ldots,X_7$ for the limiting coordinates. Choose the first $l\le6$ for which $\sum_{i=1}^l X_i\ge\beta$. At zero margin accept if
$$
                  X_{l+1}\le 1-\left(\sum_{i=1}^l X_i-\beta\right).
$$
These are the limiting inequalities in (2) using this choice of prefix, apart from null boundaries and a last-digit exclusion of probability tending to zero. Conditional on $X_1=x\ge\beta$, acceptance has probability $1-x+\beta\ge1/2$. For $x<\beta$ set $v_0=\beta-x$. On crossing with the next digit, the overshoot is uniform on $[0,1-v_0]$, giving conditional probability $(1+v_0)/2$. At any later first crossing the conditional probability is at least $1/2$ by the same reasoning. The probability of no crossing in the five remaining attempts is $v_0^5/5!$ by simplex volume. Thus the acceptance probability at this $x$ is at least
$$
               \tfrac12+\tfrac12 v_0(1-v_0)-\tfrac12(2/3)^5/5! .
$$
For $x\le1/4$ the product $v_0(1-v_0)$ is at least $3/16$. This event has probability at least $1/4$ under both laws. The overall probability is therefore at least
$$
               \tfrac12+\frac{3}{128}-\frac{(2/3)^5}{240}>0.522 .
$$
Choose a fixed $\epsilon>0$ small enough. The lower bound with the margins in (2) exceeds $0.515$ eventually, uniformly in the cycles. Otherwise take a subsequence with margins tending to zero and the displayed limit $\beta$, and use the strict limiting inequalities off the null boundaries. The condition on $A-r$ follows from the positive margin by $r/b-\Xi=o(1)$.

For an arbitrary cycle use $-1/5\le a/b\le1/5$, $0\le\Xi\le1/2$ and $r/b<3/4$. With $l=2$ take the first two normalized digits each within $0.005$ of $(0.84-a/b)/2$ and the remainder between $0.04$ and $0.08$. Both digit centers are in $[0.32,0.52]$. This gives (2) for sufficiently small fixed $\epsilon$ and has probability bounded below under both laws by an absolute constant. One may take the union of all prefixes satisfying (2), which is a finite union of closed intervals away from their endpoints. This proves (1). $\square$

The [finite checks](verify_prefix_capture.py) include both digit translations, the cap margins and the probability bound. The result uses the asymptotic comparison estimates above and gives no numerical base cutoff.
