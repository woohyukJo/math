# A common fast passage one unit above the first line

**Status.** Hand argument using [MeshTracking](MeshTracking.md). This gives a single table on a rotation orbit under a phase condition. It will be used on an inner clock in [WrapWindows](../rivers/WrapWindows.md).

Use $D=b-1$, $b\ge128$, $F(x)=x+s_b(x)$ and one minimal rotation orbit $\mathcal P$ of size $u$ on a nonzero stable cycle with doubling $\sigma$. Write $s=s_b$. Use the exact finite-peak threshold $c$ and first coefficient $g$ for speed $b$ as in [FastDelay](FastDelay.md). Assume
$$
                g-c\le0.60b,\qquad
       \exists f\in\sigma^{-1}\mathcal P:\quad
                      g+1\le f<(D+g-1)/2.                           \tag{1}
$$
Here $f$ is the integer representative in $[0,D)$. Suppose some tag has a hit on the stabilized list at $g$. We allow that hit to have lead zero.

**Theorem.** At coefficient $a=g+1$ take $M=b^h$, $Q=M/b$, and use
$$
               w'=F(w)+a-s(i),\qquad w-i+a-1\equiv2^i p\bmod D,
                  \qquad p\in\mathcal P.
$$
At clock zero let $\delta M\le w\le0.30M$, with fixed $\delta>0$. At all sufficiently large heights all these trajectories at the **same parameter** meet by clock $2Q+1$, before any of them reaches $3M$.

In addition the stabilized list at $g$ has exactly $u$ records. Some tag has a miss or a hit of positive lead. If the hit assumption fails, the latter two assertions still hold and every sufficiently large clock-zero launch at $g$ succeeds by FastDelay.

## 1. Lower tests

From initial heights at least a sufficiently large constant and clocks zero through two, the conclusion of MeshTracking is valid at $g+1$. For $g\le\lfloor b/2\rfloor+1$ begin its first wait at the fixed mesh pivot, whose clock exceeds two. The same proof allows the boosted lower inequality with nonnegative extra multiples of $D$ and the indicated phase. For larger $g$ use [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md), since $g+1\le\lceil b/2\rceil+9$.

We also use this lower test on ordinary nonnegative portions at $a=g+d$, $1\le d\le b$, from clocks zero through two with initial height at least the same constant. We will always have positivity up to the first hit or the deadline separately in these applications. Replace the state by $w+d-1$ to compare at $g+1$. Subadditivity gives the required boosted lower inequality, and the corrected coefficient preserves the phase. If the shifted state misses at the deadline then the original deficit is bounded as well. From a shifted hit the original state is already at or above the target or is below it by at most $b$. For $E=j b^k$, $1\le j\le b$, put $v=E-1-w$. Whenever $0\le v\le b$ and $i<E/b$, use $s(i)\le j-1+D(k-1)$ and $s(w)=j-1+Dk-s(v)$. Hence
$$
                         v'\le F(v)-D-a\le v-a.
$$
This retains the bound through the deadline without any restriction on how early the shifted hit occurred. One extra step at the deadline suffices by the digit sum below $E$.

We will also need **strictly early** passage from arbitrary nonnegative heights, starting at clock zero and at a high coefficient $3D/4+4\le a\le1.6b$. The proof in [FastBand, Section 4](FastBand.md) works here with five occurrences of $D/2\le d_t<3D/4$ instead of four. There is room since $5(2\lceil\log_2 b\rceil+2)\le b-5$. The count initially satisfies $m_t\ge-3$, the floor $k_t$ in that proof can only decrease when raising $a$, and the bounds during a wait improve. At $x(t)\ge bt$ with quotient $t$ the output at least $bt+a$ still restores the lower bound. In the last digit a putative absence of a hit gives $m_{T-1}\ge2$ and therefore $x(T-1)\ge bT-a+2D>bT$. These steps are ordinary and remain nonnegative by the count and recovery bounds of that proof.

## 2. Signed starts for the table

At $a=g+1$ we also have the lower result from clock zero at a signed origin of order $h$, with initial value between $-1.5Dh$ and $h^{12}$. For $-M\le z<0$ use the digit $Dh-1-s(-1-z)$. If $g\le\lfloor b/2\rfloor+1$, apply MeshTracking, Sections 3 and 4, at the origin with $q=h$. Inequality (4) there holds on all initial negative inputs and the initial recovery has at most $1.5Dh\le 2.1Dh$ deficit. A fresh negative entry is treated with the same reverse-word bound. The gap inequality involves only the signed chart. Once a wait occurs at a positive pivot all the subsequent levels are positive. This gives a hit by $Q$ or a bounded miss, also for a start below the first mesh pivot. If $g$ is larger, an initial negative entry is repaired within two steps by the signed digit formula, and ZeroLeadRows applies.

Use the list of first hits of $M$ by $Q$ and all misses at $Q$ from these signed clock-zero starts. [FastBand, Section 3](FastBand.md) bounds all leads and overshoots, since every nonnegative portion starts at polynomial height. To check the projection and permutations in [ZeroLeadRows, Section 3](../rivers/ZeroLeadRows.md), here are the changes for signed starts. In each child of time $Q/b$ and position size $Q$ the translated signed order is $h-1$ at every internal pivot. All inherited positive excesses are $O_b(h)$ by the upper estimate there. Indeed on a fresh positive portion until the next hit the two prefixes add exactly. After a bounded early hit one needs only a bounded number of further steps. At a matched clock a miss has bounded deficit, and an attained level has deficit at most $D(h-1)+o_b(h)$ by the reverse bound used in FastBand, Section 5. Thus the next signed clock-zero entry lies in its own allowance. The first smaller target from the original signed start uses signed order $h$ instead of $h-1$, which the same lower proof allows. This verifies induction through all the children. If the state is negative before a crossing of the first positive pivot, the recovery and fresh bounds above keep it in the original signed chart.

The last and penultimate records project, so the finite lists stabilize by inclusion, and signed transfer from a record to the next one permutes them. Every tag occurs. The collision proof of [SupportedRecords, Section 5](SupportedRecords.md) requires only these permutations and the signed formulas. It bounds the number of misses and positive leads together by one at every tag. The phase $f$ in (1) excludes lead zero at the following tag for both coefficients $g,g+1$ by the last-input inequality in ZeroLeadRows. Thus the common multiplicity on the orbit is one for each list. The argument for the list at $g$ itself uses SupportedRecords directly.

## 3. A larger positive entry

For a launch as in the theorem a first hit of $M$ is by $Q$ or its miss is bounded, by Section 1. The upper cap for $g+1$ works from $0.30 M$ on this orbit at the gap in (1). In [FastDelay, Section 2](FastDelay.md) take $d_0=g+1-c+2$ and use
$$
                       1.042(0.30+0.60+5/128)<1 .
$$
Thus any such hit occurs after $d_0Q/b$, and its positive excess through $Q$ is at most $O_b(h)$ by the coefficient below $c$ after removing the prefix. A deficit after a hit is bounded by $Dh+o_b(h)$ by the reverse estimate. This gives precisely a signed start in Section 2 for the next cell. The actual trajectory is positive through the first two cells, also by the reverse estimate on the complement below $bM$ from the original positive allowance. Therefore the projected second records agree by tag. Hits already give a common position and time, and misses give agreement at $2Q$. Neither the caps nor the bounded overshoots allow an earlier attainment of $3M$. This proves the theorem. $\square$
