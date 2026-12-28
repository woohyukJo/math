# Selecting a power cut and then changing the physical drift

**Status.** Hand proof candidate with the uniform local comparisons of [ThirdPassage](../comparison/ThirdPassage.md) and [ShortBand](../comparison/ShortBand.md). Fix $b\ge11$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and a nonzero doubling label $\mathcal R$ of period $\ell$. At drift $e$ the map is $T_e=F+e$ and the label is computed on $x+e\bmod m$.

Two facts make it possible to use a second chosen drift. At a coefficient with a delayed linear bound, each trajectory has only a bounded number of holds. One can therefore sample at **powers themselves**, using a separate exceptional set for each path. An observation at $q$ times a power, $1\le q\le D$, also lets the second drift have any desired residue. The argument proves a reduction in the number of paths, not that all paths meet.

## 1. The count

Use the minimum $c$ of the exact finite growth thresholds on the negative stable lift as in [CriticalRowWindows](CriticalRowWindows.md). One may use any smaller fixed integer in its place, including $1-\lceil3b/8\rceil$. Set
$$
 A_0=\lceil b/3\rceil,\qquad p=A_0-c+1,\qquad
 P=b^h,\qquad d=P-Dh-c,\qquad
 I=\left\lfloor\sqrt{h/D}/20\right\rfloor,\quad T_i=P b^i .
$$
Here $p\ge1$. Use $R_h$ for the number of distinct first offsets at $P T_1$ under $T_d$, from all starts on the label below $2P$. This is a finite quantity with a short **exponent** $2h+1$. It is at most polynomial in $h$ by [SparseRows, Section 2](SparseRows.md) and continuation from row $P$, since that row precedes the cut.

Let $N_e(\mathcal R;B)$ be the number of permanent meeting classes with a representative below $B$ on this label. We have, for all large $h$, with $1\le l\le I$,
$$
 \boxed{\quad
    \sup_{0\le e\le b^{h-l}/3} N_e(\mathcal R;P^2)
       \le\ell+C_b R_h
               \left(\frac{(1+l)^p}{\sqrt h}+\frac1l\right).
       \quad}                                                       \tag{1}
$$
For the unrestricted count one can take the lower limit of the right side as $h\to\infty$ for any fixed $e$. The constants may depend on the fixed comparison data. In particular **more than $\ell$ permanent classes** at even one drift implies
$$
                         R_h\gg_b h^{1/(2p+2)}                      \tag{2}
$$
at every sufficiently large height. This is a necessary condition on the short first-exit computation at the one chosen coefficient $c$.

Another estimate, at drift range $0\le e\le P/10$ on the same bounded input domain, is
$$
       N_e(\mathcal R;P^2)
         \ll_b (1+\log h)^{5500p}\big(1+R_h/\sqrt h\big).           \tag{3}
$$
Thus an upper bound $R_h\ll_b h^a$ with $a>1/2$ at these short exponents would give an exponent smaller by almost one half in (3). Neither hypothesis on $R_h$ is assumed. Section 5 gives a different, bounded change of drift, at which a specified group of centers can be processed.

## 2. Sampling up to the next power

Use the physical chart of SparseRows at the single drift $d$. A position at clock $t$ is $(t+1)P-1-v$. The clock increases by one except on a hold. For nonnegative depth $v<P$ take the tentative value $F(v)+c-s(t)$, holding the clock and subtracting $P$ if this reaches $P$. On negative depth $y=-1-v$ use $y'=F(y)+s(t+1)-Dh-c$. These are ordinary steps of $T_d$.

For $1\le l\le I$ set $M=P/b^l$. There is a constant $C_b$ such that for each trajectory through one of the $R_h$ offsets, at all but at most $C_b(1+l)^p$ indices $2\le i\le I$, its first offsets $x_q$ at $qP T_i$ satisfy, for **every** $1\le q\le D$, one of the following proximity bounds:
$$
          |x_q-(P-Y)|\le 8M,\qquad
          Y=jM,\quad 0\le j\le b^l,\quad s(j)\le p .               \tag{4}
$$
The main center $Y$ can be chosen the same for all $q$, identifying $0$ and $P$ as one center for this purpose. Hence each trajectory is tested on one common prefix of its future regardless of the eventual multiplier.

To see this, each fresh entrance or hold has size $O_b(h)$ through row $bT_I$. On negative runs we have $y<P^{0.8}$, and if $v\ge Y$ at any positive grid point $Y\le P$, then
$$
                       v\ge Y-P^{0.8}
$$
until the next hold. These are [SparseRows, (3)–(4)](SparseRows.md), valid for our shorter ranges of clocks and mesh orders. There is at most one hold after clock $h^3$ since the new depth and all later fresh nonnegative portions stay $O_b(h)$ by [ExactFloor, (2)](../comparison/ExactFloor.md), also using the linear bound on the other orbits. The full negative lift suffices since the actual residue doubles on every update. For a precise restart from a first offset at $PT_1$, use its row $T_1$ if the offset is at most $P-1$, allowing the row just before it for a small offset obtained on negative depth. More directly, choose any one original trajectory through each offset and keep its chart. Only the physical positions at later cuts will matter, and those are independent of this choice by determinism. All phases have stabilized by the observations.

Discard intervals $[T_i,bT_i]$ meeting a hold. Work on one hold-free portion at a time. Call a sample close when its depth on arrival at $T_i$ is within $2M$ of the grid in (4). A sample that is not close has $0<v<P$ and $s(\lfloor v/M\rfloor)>p$. Read the high digits of $v$ until their sum first reaches or exceeds $p$, and **decrease the last read digit** until the sum is exactly $p$. This digit remains positive. Let that truncated prefix be $j'$, its final digit $d'$, and $B$ the remaining place value. We have
$$
    v=j'B+x,\quad 0\le x<(b-d')B,\qquad
                 Z=(j'+b-d')B\le P,\qquad s(Z)\le p .
$$
Indeed the carry to the preceding prefix gives sum at most $p-d'+1$. Until hitting $Z$ the local rule on the excess over $j'B$ is exact at $c+p-1=A_0$, since $s(T_i+u)=1+s(u)$ on the required clocks. The position identity uses exact addition up to the **whole remaining part** $(b-d')B$ of the parent. ThirdPassage gives this hit within $(b-d')B\le P$ clocks. This includes a possible hit of $P$, which would be a hold and has already been discarded. At the sample the depth lay below $Z-2M$, and after the hit it stays above $Z-M$. Thus each non-close sample charges a different grid member.

As in SparseRows, Section 4, the running maximum of $\lfloor v/M\rfloor$ on a hold-free portion is nondecreasing and differs from the current value by at most one. On close samples it has at most $7$ possible values per grid member. Hence at most that many such samples per member can see a strict increase of this maximum by the end of their interval. At all other close samples the same depth center works to within $6M$ on the whole interval. The number of grid members is at most $1+\binom{l+p}{p}$, proving the claimed count.

To read actual first offsets, a crossing at $qPT_i$ on the preceding row already has offset below $P^{0.8}$. In this case the following depth at row $qT_i$ is negative of magnitude below $P^{0.8}$ or newly $O_b(h)$, so the chosen center is near zero in the depth chart. Otherwise the offset is $P-1-v(qT_i)$. This proves (4), including the endpoint convention. The first sample may use the input just before $T_i$ in this argument. These formulas concern the unmodified initial trajectory up to the corresponding first crossing.

## 3. Realizing the choice after using the sample

Put $B=PT_i$. Given the chosen $q$ we may use any positive integer $d'>e$ with
$$
                       d'=d+q-Dt,\qquad t\ge1.                     \tag{5}
$$
Indeed with $V$ the repunit of length $d'-e$ take $Y_0=(V b^t-q)B$. The prefix has effective drift $d$, since $s(V b^t-q)=s(V)+Dt-q$. The next $q-1$ prefixes increase by one at each step, as $1\le q<b$. Thus on $Y_0+[0,qB)$ the physical update is exactly the translation of $T_d$, including the step crossing the final boundary. Immediately afterwards use $T_{d'}$ on offsets for width $b^t B$.

Any original start below $P^2$ lies before the preceding width-$B$ block. Its drift is $d-1$ since the first prefix ends in a nonzero digit. The digit length of the entire placement is $O_b(P)$ for the choices below, so the preceding block is not skipped. At $Y_0$ the first offset is below $d+D(2h+i)<2P$ for large $h$. Hence the original paths reach a subset of the very list used in Section 2 before the choice of $q,i,d'$. They need not individually keep the same entry when the placement changes.

## 4. Aligning many centers at the smaller drift

For (1) take $l$ large enough for the following constants and choose $i$ with
$$
                  O_b\big(R_h(1+l)^p/\sqrt h\big)
$$
failures, by averaging the individual counts. For an integer $s_0$ in $[l/3,2l/3]$ put $P'=P/b^{s_0}$ and use $d'=P'-D(h-s_0)-A$ from ShortBand. Its residue modulo $D$ is independent of $s_0$, so the multiplier $1\le q\le D$ in (5) is fixed. In particular (4) can be used at that multiplier. For each successful member and its $x_q$, all but $O_b(1)$ choices of $s_0$ give
$$
                        |x_q-j'P'|\le\epsilon_b P'
$$
for some integer $0\le j'\le b^{s_0}$, with $\epsilon_b$ in ShortBand. To check this, write $Y$ in $h$ places except for the exact endpoint $P$. Require a run of a fixed number $k_0$ of zero digits immediately after the first $s_0$ places, with $b^{-k_0}<\epsilon_b/2$. Each of the at most $p$ nonzero digits excludes at most $k_0$ choices. Truncate $Y$ after the first $s_0$ digits and use (4), since $8M<\epsilon_b P'/2$ eventually. Both endpoints are covered directly. This also explains why the sign of the error causes no loss.

One choice of $s_0$ leaves at most $O_b(R_h/l)$ additional failures. We have $b^{s_0}\le\epsilon_b P'$ uniformly since $l\le I=O_b(\sqrt h)$. Also $d'>e$ and $d'+O_b(1)<d$ on the indicated drift range for large $h$. All steps through the identification in ShortBand fit in the block of Section 3, since the input bound is $2P$, the time is at most $P'+1$ and the steps are $O_b(P)$ up to the proposed boundary. The matching points number at most $\ell$ on the label by (1) there. This proves (1) here. Bounded $l$ are covered by increasing the implied constant, since every path already has to pass through one of the $R_h$ offsets at the first cut. Take $l$ of order $h^{1/(2p+2)}$ to obtain (2).

For (3) take $d'$ from [TwoSidedRows, Section 1](TwoSidedRows.md) near $P/3$ in the required residue for $q=1$. Its row length $P'$ divides $P$, and both widths are at least $P b^{-O_b((1+\log h)^{5500})}$. Use $l$ a sufficiently large fixed multiple of $(1+\log h)^{5500}$, so the row length divides $M$ and $8M$ fits these widths. At the chosen $i$ every good member arrives in one of the intervals centered at the points $P-Y$ of (4). Each center belongs to one track and its row index is at most $P/P'$, within the allowed range. At a fixed center at most $\ell$ points are needed by the common-time test on that track. The required time $P^{1+o(1)}$ fits since $t\gg_b P$ in (5). This gives (3) from the count of centers and the number of failed members.

## 5. A bounded change for a specified weight

There is also a use of (4) with **fixed** $l$ and $d-d'$ bounded. Fix $0\le w\le p$. For a center strictly inside $(0,P)$ with $s(Y)=w$ choose
$$
                         d'=P-Dh-(A-w),
$$
with $A$ as in ShortBand. This is smaller than $d$ since $A-w-c\ge A-A_0-1>0$. Choose $q$ by (5). For that $q$ all arrivals near the specified center with the same phase merge in the new block provided
$$
                        |x_q-(P-Y)|\le\epsilon'_b b^{\nu_b(Y)}
                                                                    \tag{7}
$$
for a sufficiently small fixed $\epsilon'_b>0$. To see this write the new depth as $Y+z$ in the first row. In $-b^{\nu_b(Y)}\le z<b^{\nu_b(Y)}$ its rule up to the top hit is
$$
         z'=z+\sigma_{\nu_b(Y)}(z)+A-s(t'),
$$
where $\sigma_k$ is the signed digit sum of [SupportedRecords, (8)](../comparison/SupportedRecords.md), and $t'$ starts at zero. This follows since a borrow below $Y$ adds $D\nu_b(Y)-1-s(-1-z)$ to its digit sum. The two adjacent strips fit between zero and $P$. At a hit of the local top, any simultaneous hold at $P$ is irrelevant because the physical position is already fixed by the hit. The signed entry proof of ShortBand, Section 5, applies to this rule as well. The extra nonnegative multiple of $D$ on negative inputs in the physical chart is unnecessary, by [BoostedShift, (3)](../comparison/BoostedShift.md). The upper and final ordinary comparisons are identical. This gives one hit pair per tag and proves the merger in (7). For the endpoints $0,P$ in the position chart take $w=0$ and apply ShortBand directly on rows zero and one separately.

For example, take $l$ fixed but large. On a good trajectory in Section 2 the same depth center works throughout $[T_i,bT_i]$ up to $6M$. A common truncation per trajectory after $s_0\in[l/3,2l/3]$ digits as in Section 4 gives (7) for the resulting center or the endpoint alternative, simultaneously for the finite choices of $q$. The new weight is the digit sum of this **truncation**. Thus for a given list with $R_h$ large, one bounded change of drift can merge all members within each center for at least $(R_h-O_b(R_h/\sqrt h))/(p+1)$ list members by choosing the most frequent weight. Only a constant number of centers is used. This conclusion concerns one change. Repetition with a new arbitrary choice of incoming offsets has not been justified.

The [checks](verify_power_activation.py) test the carry for each multiplier, the sparse parent, the local signed chart and the missing digit count.
