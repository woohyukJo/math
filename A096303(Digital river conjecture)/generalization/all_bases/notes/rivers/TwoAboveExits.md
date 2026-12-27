# Consecutive intermediate exits two units above the threshold

Use [OneAboveExits](OneAboveExits.md) at a sufficiently large base. Keep $P=b^h$, $Q=P/b$, $D=b-1$, $T_i=b^{h+i}$, $B_i=PT_i$, $\rho=\omega/2$, $\Delta=C-a_0$, $i_0=\lceil10\log_b(h+2)\rceil$ and $J=\lfloor\lambda\sqrt h\rfloor$ for $0<\lambda<\sqrt{2/D}$. Now take
$$
                  A=a_0+2,\qquad d=P-Dh-A.
$$
For all starts below $2P$ at this drift on the nonzero label, write $x_i$ for the first offset at $B_i$. In the global coordinates $X=(t+1)P-1-v$ the nonnegative tentative step is $v'=v+s_b(v)+A-s_b(t)$. Use $v(T_i)$ on arrival before any hold at the cut. Fix a sufficiently small $\epsilon_b>0$ and call the exit intermediate if
$$
                        \epsilon_b P<x_i<(1-\rho)P .               \tag{1}
$$
The same two row windows as before cover the complement after a carry at this cut. In fact the post-cut coefficient is $a_0+D+1$ and [SuccessiveRows](SuccessiveRows.md) applies as in Section 3 of OneAboveExits.

**Theorem.** Except for at most $H^{1/2+o(1)}$ heights through $H$, the number of indices $i_0\le i<J$ for which **any** single path has (1) at both $i$ and $i+1$ is
$$
                           O_b((\log h)(\log\log h)^{1/2+o(1)}).
                                                                    \tag{2}
$$
One can replace the factor $\log h$ by $L_h=\sqrt{\log(h+1)\log\log(10+\log(h+1))}$. In particular the number of intermediate exits on any one path in this range is at most $(J-i_0+1)/2+o_b(\sqrt h)$. This leaves open the possibility of many nonconsecutive intermediate exits.

Here is a further restriction on a single intermediate exit at $i+1$. On the same set of heights, outside $o_b(\sqrt h)$ indices accounting simultaneously for **all** starts, put
$$
      T=T_i,\quad r=\sqrt h/\log\log h,\qquad R=b^{h-r},\qquad
                          q_*=\max(0,\Delta-1).
$$
We must have
$$
                    v(T)<q_*Q+2b\quad\text{or}\quad
                         v(T)\ge P-O_b(hR).                         \tag{3}
$$
For the last uninterrupted nonnegative portion after arrival at $T$, ending at $bT$ without a hold on that portion, write $t_0$ for its initial clock **relative to $T$**. The initial depth on a held clock means its reset value if this starts the portion. Then either
$$
 \begin{array}{ll}
       t_0=0,\quad b^{h^{1/10}}<v(T)<q_*Q+2b,
             &\text{with no reset on that cut},\\[2mm]
       b^r<t_0<R, &\text{with a fresh entry of size }O_b(h).
 \end{array}                                                       \tag{4}
$$
For $\Delta\le1$ the first alternative disappears. In the second, if this portion first reaches $h^6$ at $t_*$ and $S=b^l<t_*\le bS$ on the relative clock, then $l\le h+O_b(L_h)$, and either it is present before or at $S$ or $t_0-S<h^5$.

## 1. One fewer unit in the last interval

The sign and size bounds of CriticalExits apply, since increasing $A$ by two decreases the coefficient for negative excursions in the reverse estimate. The terminal depth for (1) at $i+1$ is at least $\rho P-1$, as an exit one clock earlier has offset $o_h(P)$. On the interval from $T$ to $bT$ remove $T$ in time. Every nonnegative portion up to a hold now obeys (1) of [StartingClocks](../comparison/StartingClocks.md), at coefficient $a_0+1$. A hold keeps the clock fixed, so for the **last** portion there is no correction to the local deadline $(b-1)T$. Its phase at this coefficient is on the full negative stable cycle. The physical phase is already stable and rotates once more on a hold.

The last portion begins at clock zero with the inherited height, or is fresh at a clock $t_0\ge0$. Fresh entries are at most $O_b(h)$ from the single-step bound, including an entry from below zero. All its states are in $[0,P)$, and its endpoint is at least $\rho P/2$. For fresh entries the early and late bounds (4) of StartingClocks, with $d=b-1$ there, exclude $t_0\le b^r$ or $t_0\ge R$ outside $o_b(\sqrt h)$ indices. For the inherited height at clock zero, use (5) there at $p=1$, $s=h^{1/10}$. This costs $O_b(h^{2/5})$ indices. The extra assertion about $S$ in the second alternative follows from the proof of StartingClocks, Section 3.

Whenever $v(T)\ge q_*Q+2b$, removing $q_*Q$ in space at the initial cut gives coefficient $a_0+1+q_*\ge C$. The remaining target $(b-q_*)Q$ is reached by its deadline without a negative output, by [RaisedCoefficient, Section 2](RaisedCoefficient.md). Thus at least one hold is necessary, leaving only the second alternative of (4). This hold precedes or begins the last portion and cannot require more than $R+1$ steps before its first reset. Each gain of the depth up to the first hold is $O_b(h)$. This gives (3).

## 2. Counting consecutive occurrences

If (1) also holds at $i$, then
$$
                     \rho P-1\le v(T)\le (1-\epsilon_b)P .
$$
The preceding argument forces a hold, and the last nonnegative portion is fresh. Its relative starting time is at least $c_b P/h$ by the bound on the gain up to the first hold. For the bound in (2) it suffices to use the late-clock proof of StartingClocks with $r=\lceil100\log_b(h+2)\rceil$; the early part and the small-order alternative of that proof are never needed. Thus the first rise to $h^6$ can use $O_b(\log h)$ leading clock powers, each costing $(\log\log h)^{1/2+o(1)}$ records. A record determines its index by Section 1 of StartingClocks. This argument also bounds the number of distinct pairs of the later index and the later exit offset, across all witnessing starts.

In fact the first hold requires $\gg_b P$ steps. Apply the increment bound of [LinearComparison, (3)](../comparison/LinearComparison.md) at scale $P$ to the translated nonnegative portion from $T$ up to the first tentative hit. An increase of $\epsilon_bP$ is impossible in $o_h(P)$ clocks at fixed $b$. Thus $t_0\gg_b P$ and the number of powers is just $O_b(1+L_h)$. This proves the refinement. In any binary word of length $n$ with $j$ adjacent pairs of ones, the number of ones is at most $(n+1+j)/2$, by separating its runs of ones by zeros. Applying this to the indicators of (1) proves the path count. $\square$

The [finite checks](../comparison/verify_starting_clocks.py) include the phase at the reset and the run count. The distinction between (2) and the at-most-once theorem at the preceding coefficient is essential.
