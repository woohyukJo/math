# At most one intermediate exit one unit above the ordered threshold

Keep [CriticalExits](CriticalExits.md), including $b$ sufficiently large, $D=b-1$, the nonzero physical label of period $\ell$ and the **full** negative stable lift. Use its ordered upper threshold $a_0$, $C$, $\Delta=C-a_0$, $\rho=\omega/2$, $m_*=\lfloor\rho b/3\rfloor$. Change the physical drift by one. Put
$$
 \begin{gathered}
       P=b^h,\qquad Q=P/b,\qquad d=P-Dh-(a_0+1),\\
       T_i=b^{h+i},\qquad B_i=PT_i,\qquad
       i_0=\lceil10\log_b(h+2)\rceil,\quad J=\lfloor\lambda\sqrt h\rfloor ,
                      \quad 0<\lambda<\sqrt{2/D}.
 \end{gathered}
$$
Write $x_i$ for the first offset at $B_i$ from any start on this label below $2P$, at this one drift $d$.

**Theorem.** Fix $0<\delta<1/2$ and take
$$
                    L=b^{h-\lceil h^{1/2+\delta}\rceil}.
$$
There is a constant $\epsilon_b>0$ such that, on a set of heights $h$ of natural density one, the following statements hold simultaneously.

1. Each start has
$$
                         \epsilon_b P<x_i<(1-\rho)P                \tag{1}
$$
   at most once for $i_0\le i\le J$.
2. If (1) holds at $i>i_0$, the depths at all earlier tested powers satisfy
$$
                    L<v(T_l)<\Delta Q+2b \qquad(i_0\le l<i).         \tag{2}
$$
   On the last interval, with $T=T_{i-1}$, one has
$$
       L<v(kT)-(k-1)Q<\Delta Q+2b \qquad(1\le k\le m_*).             \tag{3}
$$
3. Except for $o_b(\sqrt h)$ indices $i>i_0$, every witness of (1) must satisfy the stronger bound
$$
             v(kT)-(k-1)Q>Q-Q b^{-\sqrt h/\log\log h}
                                 \qquad(1\le k\le m_*).             \tag{4}
$$

The density exception in 1–2 has count $O_b(H^{1-\delta+o(1)})$ through height $H$. To obtain 1 alone one may discard just $H^{1/2+o(1)}$ heights. This uses [LifetimeWindows](../comparison/LifetimeWindows.md). The ordered critical estimate does not in general apply at $a_0+1$ on the original clock.

## 1. Returning to a small depth

Use the global clock coordinate $X=(t+1)P-1-v$ of CriticalExits. On a nonnegative input the tentative update is
$$
                 v'=v+s_b(v)+a_0+1-s_b(t).
$$
A tentative value at least $P$ means a hold. The clock stays fixed and $P$ is subtracted. All other steps advance the clock. For a negative input $y=-1-v$ has $y'=y+s_b(y)+s_b(t+1)-Dh-a_0-1$. The bound for negative excursions in CriticalExits, Section 1, applies unchanged since the reverse coefficient has decreased by one. In particular every such magnitude stays below $P^\theta$ with some fixed $\theta<1$ up to $T_J$. Every fresh nonnegative entry, including that on a hold, starts at $O_b(h)$. At $T_i$ use the input on arrival before any hold at that clock. An offset in (1) requires this arrival to have depth between $\rho P-1$ and $(1-\epsilon_b)P$, since an earlier exit on the negative side at $T_i-1$ has offset at most $P^\theta$.

Write $S=T_l$ with $i_0\le l<J$. For $S\le t<bS$, putting $w=t-S$ gives
$$
                s_b(t)=1+s_b(w).
$$
Thus each nonnegative portion follows the exact comparison at $a_0$ on this local clock, until the first negative output or hold. The shift preserves the full stable cycle, which the earlier physical steps have already reached.

Off the exceptional heights of LifetimeWindows, if $v(S)\le L$ **or** there is any hold or sign change from $S$ through arrival at $bS$, then
$$
                               v(bS)\le O_b(h).                     \tag{5}
$$
To prove this take the last nonnegative portion ending on arrival at $bS$, if present. An entry at local clock zero with height at most $L$, or a fresh entry with clock at most $L$, must reach $P$ or turn negative by $S_h$ of LifetimeWindows. Since $S_h<(b-1)S$, neither fits the chosen last portion. If the last entry is itself at the terminal clock its height is small. A later fresh entry at local clock above $L$ starts at $O_b(h)$ and stays at $O_b(h)$ by the late estimate at $a_0$ of [GrowthEquivalence, (3)](../comparison/GrowthEquivalence.md). This proves (5), including a negative arrival. For the first assertion of the theorem it suffices throughout to use $h^4$ in place of $L$. That choice gives the smaller set of discarded heights.

If $v(S)\ge\Delta Q+2b$, remove $\Delta Q$ from the position and $S$ from the clock. The coefficient becomes $C$ with the correct phase. The target $(b-\Delta)Q$ is attained by its own local clock without an earlier negative output by [RaisedCoefficient, Section 2](RaisedCoefficient.md). Thus a hold occurs before the next tested power, giving (5). This includes $\Delta=0$. Since $\rho b>10(\Delta+3)$, an intermediate exit at $l$ forces this case. Applying (5) repeatedly excludes every later intermediate exit. Also any witness at $i>i_0$ has (2) and no intervening hold or sign change.

## 2. The last interval

For $1\le k\le m_*$ consider the position $z=v-(k-1)Q$ on the clock from $kT$. The two prefix changes give coefficient
$$
                           a_0+1+(k-1)-k=a_0
$$
on its nonnegative side. The identities are exact through the input before $bT$, since $v<P$ and the position prefix is a single digit. At the terminal time $z\ge\rho P-1-(k-1)Q>3Q/2$. If $z(kT)\le L$, apply the last-portion argument of Section 1. An earlier attainment of $P$ in the $z$ coordinate is impossible since there is no physical hold and $v<P$. A late entry would have peak $O_b(h)$. This excludes the assumed bound on $z(kT)$. For the upper bound in (3) use instead the spatial prefix $(k-1+\Delta)Q$ to force a hold at coefficient $C$ within $P$ clocks. This proves (3).

The proof of [DeepBands](DeepBands.md) now gives (4). In detail, the last portion for $z$ must have begun before local clock $h^3$ or its peak would be $O_b(h)$. For starting value at most $Q-Q b^{-d_h}$, $d_h=\sqrt h/\log\log h$, the common records at pivot $Q$ number at most
$$
             O_b\big((1+d_h+L_{h-1})(\log\log h)^{1/2+o(1)}\big)
                    =o_b(\sqrt h),
$$
where $L_{h-1}$ here denotes the logarithmic factor in LifetimeWindows. A fresh crossing has height $O_b(h)$ and also fits this test. A repeated record across $T<T'$ would have identical continuation through $(b-k)T$ on the two local clocks. On the longer interval the loss by local clock $bT$ is $o_h(P)$ by the same reverse bound as in CriticalExits, Section 3. Removing $bT$ in time and $(\Delta+1)Q$ in position on that local trajectory forces a physical hold by $bT+P<(b-k)T'$, impossible. Sum over the fixed $m_*$ values of $k$.

## 3. A consequence for permanent classes

Use the post-cut drift $d'=d+1-D=P-Dh-(a_0+D)$. The two windows of [SuccessiveRows](SuccessiveRows.md) cover all offsets outside (1). Indeed $2-U-(a_0+D)/b=\omega+1/b$, and the lower and frequency conditions hold as in CriticalExits, Section 4. Choose $\epsilon_b<1/4$ sufficiently small for the right allowance there. The possible positive excess above $P$ is $O(P^\theta)$.

For every $i$ one may realize drift $d$ on the block with prefix $D$ of width $B_i$ and drift $d'$ on the next block, using outer drift $d-D$ through $b^2 B_i$. As in CriticalExits, at most $\ell$ common visits suffice outside (1), and every natural input reaches the first block below offset $2P$. Hence if there are more than $\ell$ classes at some fixed drift, an intermediate exit is needed at every $i$. By Section 1 different $i>i_0$ require distinct first offsets at $B_{i_0}$, all in
$$
                   P-1-\Delta Q-2b<x_{i_0}<P-1-L .
$$
Here a negative arrival at $T_{i_0}-1$ would have depth at most $O_b(h)$ on advancing to $T_{i_0}$, contradicting (2). Thus these offsets are read on arrival at $T_{i_0}$. In particular $\Delta=0$ excludes such an excess, and for $\Delta=1$ the last interval requires the much narrower band of (4) at almost all tested indices. The general excess question remains open.

The [checks](../comparison/verify_lifetime_windows.py) include the shifted ordinary update, the reset convention and the two choices of spatial pivot.
