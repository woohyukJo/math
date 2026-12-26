# A class bound from the exit condition alone at the upper threshold

Let $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, and fix a nonzero physical doubling cycle $\mathcal R$ modulo $m$. Write $l=|\mathcal R|$ and $T_e(X)=X+s_b(X)+e$. Meeting permits different step counts.

Use the computable threshold $a$ from [GrowthEquivalence](../comparison/GrowthEquivalence.md) for unit stride, modulus $m$ and phases $-\mathcal R$. Assume that the exact **exit conclusion** of [FiniteExit](FiniteExit.md) holds there, including its checkpoint conclusion. This is the only additional comparison hypothesis. We do not assume the lag test of [FiniteBounds](FiniteBounds.md). The bounded test below $a$ follows from GrowthEquivalence.

**Theorem.** With $r_0$ as in [SignedChoice](SignedChoice.md), choose a sufficiently large fixed $k_0$ and put $R_*=r_0(Dk_0-1)$. For every fixed $e\ge0$ there are at most
$$
 R_*+l \tag{1}
$$
meeting classes of permitted starts on $\mathcal R$.

The bound is uniform in $e$. In comparison with [FiniteReduction](FiniteReduction.md) we allow an extra $l$ classes and remove a separate lag hypothesis. The proof uses a series of choices of height before constructing a single placement at drift $e$. The choices need not be calculated from the actual entrances of any older orbits.

## 1. Many heights with the same output bound

By [SignedChoice, Section 5](SignedChoice.md) there are arbitrarily large integers $H=b^k$ such that
$$
 h=H-z,\qquad H^{1/4}/2\le Dz\le H^{1/4} \tag{2}
$$
satisfies $r_1(Dh)\le R_*$ except for polynomially many exceptions in $k$. Use such an $H$. Put
$$
 H_0=\lceil6H/5\rceil,\qquad P_0=b^{H_0},\qquad
 L_*=b^{\lfloor H/65536\rfloor}.
$$
A good height will mean one satisfying (2) and the output bound. There are $\gg_b H^{1/4}$ good heights. For a good height put $P=b^h$, $d=P-Dh-a$. Then $2P_0/P\le P^{1/4}$ for sufficiently large $H$.

## 2. A fixed entrance misses only a short list of heights

Use drift $d$ on a block containing at least $3P^2$ positions. We show that each integer
$$
 L_*<X\le 2P_0,\qquad X+d\bmod m\in\mathcal R \tag{3}
$$
belongs, for all but $O_b(\log H)$ choices of good $h$, to a family of inputs reaching at most $R_*$ positions at assigned row $2P$. The label hypothesis is independent of $h$ since $d\equiv1-a\bmod D$.

Write
$$
 i=\lfloor X/P\rfloor,\quad w=(i+1)P-1-X .
$$
Omit the $O(\log H)$ heights with $H^{-10}\le X/P\le H^{10}$. For the larger ratios omit also the heights with
$$
 i/H^4<w<i+C_1 h \tag{4}
$$
where $C_1$ will be fixed below. This discards only $O_b(\log H)$ further heights per fixed $X$. Indeed $i\le 2P_0/P$ and hence even the largest $i+C_1 h$ over (2) is less than the smallest $P$ over (2). Every $w$ in (4) is the remainder of $-1-X$ modulo $P$, so all these small remainders are **equal**, by divisibility of the powers. With that one $w$ fixed, (4) and $i>H^{10}-1$ restrict $i$ to $[w/2,H^4 w]$. As $h$ varies, $X/P$ changes by factors of $b$.

While $w$ stays in $[0,P)$, advance the row index $i$ with the actual steps. The rule is
$$
 w'=F(w)+a-s(i),\qquad w-i+a-1\equiv-(X+d)\pmod m, \tag{5}
$$
where $X$ denotes the current position. We distinguish three cases.

* If $X/P<H^{-10}$, then $i=0$ and $w\ge P/2$. The exit conclusion forces a first hit of $P$ by clock $P$. Since the original gap to $P$ exceeds $L_*$ and every gain until then is $O(h)$, it takes more than $H^5$ updates.
* If $X/P>H^{10}$ and $w\ge i+C_1h$, the path either hits $P$ before the next aligned clock or has a checkpoint there. The alignment length $S$ in FiniteExit is fixed. Every step in this chart and clock range changes the height by $O(h)$, so $C_1$ large guarantees the checkpoint without an intervening negative output. The next aligned clock is below $P$. The checkpoint forces a hit by $P$.
* Otherwise $i>H^{10}-1$ and $w\le i/H^4$. The late bound (3) of GrowthEquivalence applies since $\log(2+i)=O(H)$ and
$$
 \exp\big(C E(\log\log(3+i))\big)=H^{o(1)}
$$
in the notation of that note. Thus the depth remains $O(1+i_{\rm start}/H^4)=O(P^{1/4})$ until a negative output. There must be one by clock $P$. In the last $\lfloor P^{1/3}\rfloor$ inputs before $P$, the costs are at least $(2/3)Dh-O_b(1)$ and the state digit sums are at most $Dh/4+O_b(1)$. This interval is longer than the height bound and occurs after the initial clock.

Thus every retained input leaves (5) at a clock between $H^5$ and $P$.

## 3. Bringing the retained inputs to one signed word

At the departure output use assigned rows $X=jP+y$. A hit of $P$ at clock $t$ in (5) gives row $j=t$ with $y=-1-(w_t-P)$, and a negative output gives row $j=t+1$ with $y=-1-w_t$. Both have magnitude $O(h)$. Thereafter advance $j$ by one per step. The exact updates are
$$
 \begin{aligned}
 y'&=F(y)+s(j)-Dh-a &&(y\ge0),\\
 y'&=y+s(j-1)-s(-1-y)-a &&(y<0).
 \end{aligned} \tag{6}
$$
The depth $-1-y$ on negative portions uses (5) with clock $j-1$. All entries are late for the $O(h)$ floors supplied by the sign changes, hence peaks there are $O(h)$. On positive portions complement $j$ in $bP$ and use [AnyStride](../comparison/AnyStride.md) at coefficient $D-a$ to get the same order of bound. The bounds hold up to any first violation of the charts and exclude such a violation. In particular no further reset in the row index is necessary through row $2P$.

In the final interval put $t=2P-j$. At $1\le t\le b^{\lfloor h/2\rfloor}$ we have $s(j)=1+Dh-s(t-1)$ and $s(j-1)=1+Dh-s(t)$. Hence (6) is exactly (1) of SignedChoice with $K=Dh$, $\epsilon=1$, $C=1-a$. Its phase is $2^t(X+d)\bmod m\in\mathcal R$ and its input satisfies the floor bound there. At row $2P$ the number of positions is at most $r_1(Dh)\le R_*$. They are below $3P^2$. This completes the assertion in Section 2. The actual arrivals may have used different numbers of steps.

## 4. Reducing a list with two choices

We now describe a finite sequence of local blocks. The list entering each block is an upper bound on the possible offsets of the original orbits. Applying a first-exit map to a list cannot increase its size. The construction of one actual interval implementing all blocks is given in Section 5.

For the initial block take
$$
 d_0=P_0-DH_0-30D,\qquad n_0=2H_0+2,\qquad J_0=d_0+Dn_0 .
$$
Use all offsets below $J_0$ on the prescribed label at drift $d_0$. By [SparseClocks, Section 2](../rivers/SparseClocks.md) the number of distinct first exits at $b^{n_0}$ is at most $H^{p_0}$ for some fixed $p_0$ and large $H$. The common steps used for that estimate fit before the exit by its Section 3.

For subsequent blocks we may choose a positive new drift $d'$ of the form
$$
 d'=d+1-D\tau,\qquad n'=n+\tau,\qquad \tau\ge1 \tag{7}
$$
from a preceding pair $d,n$. Thus the new ceiling $d'+Dn'$ is the old ceiling plus one. Before a choice, insert up to $D-1$ ordinary blocks with $\tau=1$ to arrange $d+1\equiv1-a\bmod D$. Their exit maps are applied to the current list before we consider either option below. This guarantees that a new $d'\equiv1-a\bmod D$ receives the desired label, since the exit offsets of a block at drift $d$ have label $\mathcal R$ at $d+1$.

Take $M_0=\lceil C_2\log H\rceil$ rounds with $C_2$ sufficiently large. Split the good heights into $M_0$ consecutive groups in decreasing order, leaving at least four unused integer heights between groups. Each group can have at least $c_2 H^{1/4}/\log H$ good heights for some $c_2>0$. Indeed first use equal length subintervals of (2), then remove the polynomially many exceptions in $k$ and the boundary margins. All drift choices in a group are smaller than those in earlier groups by an unbounded amount, even with the inserted ordinary blocks. The number of all blocks is $O_b(\log H)$, so all offsets under consideration are below $J_0+O_b(\log H)<2P_0$.

For a current list of size $r$ with $s_*$ members at most $L_*$ use either of the following choices in its group.

* For the small members choose any height $h$ of the group and a [PowerDrift](../rivers/PowerDrift.md) drift $d'\in[b^h,2b^h)$ in the required residue. It merges the small members of each phase since $L_*<(b^h)^{1/16384}$. There are at most $l$ phases. The new list size is at most $r-s_*+l$.
* For the larger members average the exceptions of Section 2 over the group. Some good $h$ has at most $\delta_H r$ exceptions with $\delta_H=O_b((\log H)^2/H^{1/4})$. Use $d'=b^h-Dh-a$. The new list size is at most $s_*+R_*+\delta_H r$ by Section 3.

In both options (7) has a positive integral solution $\tau$. All the mergers fit before the end of the new block. For the first group the initial drop has order $P_0$, hence $n'\gg_b P_0$ from that point onwards, whereas the lengths needed by either option are at most $3b^{2h}$ for large $h$. Intermediate offsets below $2P_0$ are also smaller than every block width.

Choose the smaller of the two bounds. The list after a round starting with at most $r$ members, even allowing for the preceding ordinary blocks, has size at most
$$
 \frac{1+\delta_H}{2}\,r+\frac{R_*+l}{2}.
$$
As $H\to\infty$ the multiplier is at most $2/3$ eventually. Choose $C_2$ so that $(2/3)^{M_0}H^{p_0}=o(1)$. Iterating gives at most $(R_*+l)/(1-\delta_H)+o(1)$, which is at most $R_*+l$ by integrality for sufficiently large $H$.

## 5. Realizing every choice on an ordinary river

The construction just made depends on the finite lists of all possible offsets. It can be completed before placing any block. Label the resulting pairs $d_i,n_i$ for $0\le i\le m_0$. Take a repunit $V_{m_0}$ of digit sum $d_{m_0}-e$, positive for sufficiently large $H$. Work backwards by
$$
 V_{i-1}=V_i b^{n_i-n_{i-1}}-1 .
$$
Every prefix has nonzero last digit. Its digit sum is $d_i-e$ at index $i$ by (7), using $s(V_i-1)=s(V_i)-1$. Thus the intervals beginning at $Y_i=V_i b^{n_i}$ with widths $b^{n_i}$ are consecutive, and on each the drift of the ordinary river in local coordinates is $d_i$.

The total digit length is $O_b(P_0)$ since $d_{m_0}+Dn_{m_0}=J_0+m_0$. All earlier starts in any prescribed finite set enter the preceding block of width $b^{n_0}$ for sufficiently large $H$, by the digit length bound. That preceding block has effective drift $d_0-1$, hence its first offsets at $Y_0$ are below $J_0$ and are among the initial list on the selected label. No intervening block is skipped. The final list therefore represents all meeting classes of this finite set. A choice of $R_*+l+1$ disjoint starts would give a contradiction, proving (1). $\square$
