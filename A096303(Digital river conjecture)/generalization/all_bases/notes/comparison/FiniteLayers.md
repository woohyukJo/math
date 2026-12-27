# Counting losses at finite orders without knowing the first exact coefficient

Let $b$ be sufficiently large, $D=b-1$, $F(x)=x+s_b(x)$, and $s=s_b$. Work on one minimal rotation orbit $\mathcal P_r$ of size $u$ in the stable negative cycle of [FiniteUnitBracket](FiniteUnitBracket.md). Use its **finite** lower endpoint $d=d_r$ and its mesh exponent $k=\lfloor b/\lceil\log_2 b\rceil^8\rfloor$. We do not assume $d=c_r$, or that the record list at $d$ has stabilized. Put
$$
     G=C-c_-,\qquad \beta=\Xi+\Lambda,\qquad K=\beta b/\log b,\quad
     J=\lfloor b\beta/200\rfloor,\quad W=\lfloor J/20\rfloor .
$$
Here $c_-<d\le C$, $G=o(k)$, $k=o(K)$ and $K=o(W)$. Use the fixed tower height convention of [FiniteFastAgreement](FiniteFastAgreement.md).

We prove a finite-sum form of the two loss estimates of [LinearClasses, Section 2](../rivers/LinearClasses.md), with $d$ as origin. When a low record at this origin disappears, a factor of $b$ extra in its charge is harmless because there are only $u$ possible deletions after the initial cutoff. This avoids an unknown stabilization order in summing the two losses.

## 1. Cell and delayed estimates

Write $B=b^n$, $V=B/b$. Use nonnegative exact portions with normalized phase on $\mathcal P_r$,
$$
          x'=F(x)+a-s(t),\qquad
                      x-t+a-1\equiv2^t p\pmod D,\quad p\in\mathcal P_r.
$$
A negative output ends the portion. Use $a=d+i$ with $0\le i\le2$ and $a\le C$. All statements in this section hold for every $n$ above a bound of fixed tower height.

From a polynomial entry at most $(n+1)^{12}$ on the clock interval $[0,bB]$, the peak on each cell $[jB,(j+1)B]$ is at most $(j+1)B+B^{1/4}$ and the endpoint is at most $(j+1)B+2b$. Indeed apply (5) of FiniteUnitBracket to the excess after subtracting $jB$ in both coordinates. An original late entry below the pivot or a fresh crossing is allowed. A crossing into the excess has height at most $D(n+1)+2b$. Subadditivity suffices for the upper estimates until the endpoint. Thus in cells from index one the entry above the pivot is at most $n^{12}$. Every first hit by its deadline at an interior simple multiple has lead and overshoot bounded by a number of fixed tower height, by projecting a final cell with the same hit data down through arbitrary lower orders to $2k$. Indeed the peak bound excludes earlier cells and the clock and position digits add exactly on that last portion up to the hitting input. The case of a single cell uses the same subdivision at mesh $V$, with the given entry covered by (5). A hit precisely at the deadline from below is excluded by [PhaseBridgeEntry, Section 2](../rivers/PhaseBridgeEntry.md), since $|a|\le b/5$ and the last $O(\log b)$ inputs must be present.

For entry up to $JB/b$ at any clock the first cell has the weaker bound
$$
                     B+(2G+2)V .                                   \tag{1}
$$
Indeed the four-period exclusion of [FiniteHarmonic, Section 1](FiniteHarmonic.md) forbids an attainment of $B$ by $(i+2)V$. After that time, for excesses over $B$ remove $B$ in space and $(i+2)V$ in time. The coefficient is at most $d-1$. Until the first hit of the next spatial pivot the exact coefficient after these removals is $d-1$ and the rotation orbit is preserved. When $d-1>c_-$ use the peak through $bV$ at that coefficient of FiniteUnitBracket, Section 3, from its much larger allowed entry $kV/b$. This proves (1) and excludes the proposed next hit. If $d-1=c_-$ use [FasterMargin](FasterMargin.md) from the crossing floor, with peak polynomial in $b,n$. The next cell now has the original bound since $2G+2<k$. In each cell from index two onwards a record at its right endpoint can be projected with the $n^{12}$ floor. Use also the following decrease bound. Until reaching $bB$, a path from positive height $H$ cannot lose more than $o(B)$ on the scale of a fixed base as $n$ grows. For the effective uses below we need only a bound $<J B/(10b)$ or $<B/10$. Complement below $bB$ and apply the decreasing bound to a positive floor at most $bB$. To avoid a loss of order $B$ from that large floor, round the floor to the next multiple of $B/b^2$. Its weight is at most $3D+1$. The excess enters with size $O(b^2(n+1))$ and has reverse coefficient at most $5b$. The coarse bound in the proof of FiniteHarmonic, (6), gives
$$
                      B/b^2+b^{O(b)}(n+1)
$$
as an upper bound on the loss. For a smaller terminal multiple the argument can still complement below $bB$.

We need a delay bound at $a=d$. Starting at a clock $t_0\ge n^7$ with height at most $10b^2 n$, the peak on the remaining inputs through $bB$ is at most $(2G+2)B$. For $T=b^j\le t_0<bT$, we have $j\ge2k$, $10b^2 n\le kT/b$. Remove $T$ in time on $[T,bT)$ and apply the bound at $d-1$ through $bT$ as above. The bound $(2G+2)T$ fits the next entry at $bT$. If $d-1=c_-$, take $r'=\max(h_0,\lceil\log_b(10b^2 n)\rceil)$ with $h_0$ the starting exponent in FasterMargin. Apply its bound on each block of length $T$ from a positive multiple of $T$ by removing that clock prefix, using $j\ge6r'+4$. The peak is below $b^{3r'}<T$ and the endpoint of each complete or initially partial block returns to at most $b^{r'}$. All translations on the clock preserve the orbit as $j\ge2k$. A possible initial clock $bB$ needs no calculation.

## 2. A list at the finite endpoint

Define $\mathcal D_n$ at $d$ on $[0,B]$, with arbitrary nonnegative entry at most $n^{12}$. Include first hits by the deadline with lead and overshoot, and misses $[e]$ with $e=B-1-x(B)\le n^{10}$. Use the deadline tag obtained by doubling to $B$.

The lists are nested at all orders above a bound of fixed tower height and every member of $\mathcal D_{n+1}$ has a predecessor in $\mathcal D_n$ by the order-$n$ signed rule. Indeed at the penultimate cut $Y=(b-1)B$, if there is no hit by the cut and the gap is at least $n^9$, every crossing above $Y$ in the last cell would be delayed by at least $n^7$ on that cell, with entry at most $D(n+1)+2b$. This includes an original start after $Y$. The preceding delay bound with order $n-1$ gives a peak of at most $(2G+2)V$ in the excess. This contradicts even the allowed missed target at order $n+1$. Thus both the preceding record and the terminal record project to the smaller list using Section 1. The signed formula between them is (5) of [StableRecords](StableRecords.md), with $v=0$. Its negative depth chart is valid by the decrease bound from a preceding hit or the small deficit and the bound on lead. In particular a gap of a full $B$ would contradict the same estimate.

The list at the first available order has size and coordinates bounded by fixed-height towers. The collision observation of FiniteFastAgreement, Section 1, therefore gives, beyond a further such bound, at most one record per tag. Call $n$ a deletion order if $\mathcal D_{n+1}\ne\mathcal D_n$. At most $u$ such orders remain and no cutoff for the last of them is required. At any other order the regular signed rule acts as a permutation of the list since it supplies every member as an image. In particular when a record occurs at a cut $jB$ it continues with a determined record through all the remaining matched cells up to $bB$, by the signed formula. The full spatial path on this continuation is positive by the negative depth bound. For a hit, take the bounded further steps to the actual deadline when a deadline position is needed.

Here is the resulting alternative, with the initial allowance $JB/b$ of (1). At any deadline $lB$, $3\le l\le b$, the endpoint is at most $(3G+6)B$, or is determined by a record at the third cut $3B$. The assertion concerns a path stopped at the first hit of $lB$ or its clock. Indeed the record at $3B$ projects by (1) and the next cell bound. If absent, a gap above $n^{10}$ delays each crossing of $3B$ as in the preceding paragraph. On the remainder remove $3B$ in both coordinates up to a first hit of $lB$ and use the delay bound. At $l=3$ the small alternative needs no argument. At a nondeletion order the record case gives the unique terminal record for its tag, hence actual position $lB+O_b(n)$ at the deadline. Here all constants in $O_b(n)$ have fixed tower bounds. At a deletion order there are at most $u$ possible initial records for the continuation, and a choice of at most $b$ remaining lengths. The same count applies to **relative** deficits for translated inputs after a low cut because the equal prefix difference makes the computation depend only on the remaining length. Put
$$
               U_n=u(1+b\,\mathbf1_{\{n\text{ a deletion order}\}}).
                                                                    \tag{2}
$$
The sum of $U_n$ over any interval of length $H$ is at most $Hu+bu^2$.

## 3. Two losses

Use the high lists $\mathcal H_{i,n}$, for $i=1,2$ with $d+i\le C$, from entries at most $n^{12}$ through clock $B$ at $d+i$. Keep hits or misses whose position at the deadline is at least $JV$. In a larger test the cut at $jB$ is high at a first hit by its clock, or at height at least $(j-1)B+JV$ by that clock without a hit. A start after that clock gives a low cut. Use the partial function $G_{i,n}$ sending each record to the next by the regular signed rule whenever defined with a high record in the list. A high record followed by a low cut has no successor. This follows from the chart argument of [IntermediateCounts, Section 2](IntermediateCounts.md) and the effective decrease bound in Section 1. Define
$$
 \begin{array}{ll}
     N_n=|\mathcal H_{1,n}|, & Z_{1,n}=N_n-|\operatorname{im}G_{1,n}^W|,\\
     \rho_n=|\operatorname{im}G_{2,n}|, &
                      Z_{2,n}=\rho_n-|\operatorname{im}G_{2,n}^{W+1}|.
 \end{array}
$$
Unavailable layers have zero counts. A terminating component with $l$ consecutive high vertices before a missing successor contributes at least $\min(l,W)$ to the first loss, or $\min(l-1,W)$ to the second. This follows by taking a longest predecessor chain from the endpoint and reading its first $W$ vertices, omitting the first vertex for the second count.

The following finite recursions hold:
$$
 \begin{split}
       N_{n+1}+Z_{1,n}&\le N_n+U_n,\\
       \rho_{n+1}+Z_{2,n}&\le \rho_n+u+E_n+A_n(\epsilon),\\
       E_n&=U_n+(b/W)Z_{1,n},\qquad \epsilon=b^{-22b}/2,\\
       A_{n+1}(x)&\le E_n+A_n(bx)\qquad(x>0),                       \tag{3}
 \end{split}
$$
where $A_n(x)$ counts the first-layer misses with deficit $\ge xB$. We give the counts including the dependence on the height cutoff.

* In the first list at order $n+1$, a low cut at some $j=2,\ldots,W+2$ uses origins $jB$ in time and $(j-1)B$ in space. The last portion above this spatial origin is at $d$, with allowed entry $JB/b$ or a fresh crossing. Its terminal requirement in these coordinates exceeds $(3G+6)B$. The record case of Section 2 gives at most $U_n$ possibilities, over all choices of $j$. At a nondeletion order the final pivot after restoring the prefix is $(b-1)B$, so each relative deficit depends only on the tag and order. At a deletion order the third record and remaining length suffice. A hit of $bB$ cannot occur after a low cut since the reduced cell estimates leave the original target at least $B/2$ away. If all these cuts are high, the record at $W+2$ is in the $W$th image and determines all remaining data.
* At $d+1$ with the larger entry allowance, take all terminal clocks $lB$ with $b-3J\le l\le b$, requiring height $\ge JB/2$ or a hit. Count relative deficits for misses and the usual pairs for hits. Test from cut three onwards. All high gives projection to $\mathcal H_{1,n}$. A low cut by $W+3$ gives at most $U_n$ relative deficits by the same argument since $W+3+3G+6<J/2$. For a later first low cut the last high record belongs to a terminating component charged at least $W$ times in $Z_{1,n}$. There are at most $b$ possible remaining lengths from that last high record over **all** the horizons. Equal lengths give identical relative data: shifting both prefixes equally preserves every update up to that deadline. The last high input before the low cut stays within the signed chart, and after that the lower spatial pivot is still protected by the decrease bound. Thus there are at most $E_n$ nonprojected data. Taking $l=b$ gives the last line of (3) since every projected miss keeps its deficit exactly.
* At $d+2$ take a record at order $n+1$. If cuts two through $W+3$ are high, its computation is fixed by an element of $\operatorname{im}G_{2,n}^{W+1}$. At a low cut in that range use the preceding item after subtracting the two unequal prefixes. The translated terminal requirement is at least $JB/2$. Except for $E_n+A_n(\epsilon)$ possible relative deficits, each terminal position in the original coordinates is within $b^{-22b}B$ of $(b-1)B$. In fact the restored deficit is $B$ plus the translated deficit. A projected hit has only a bounded lead and overshoot, with fixed tower bounds, and each further step changes the position by at most $D(n+1)+2b$. The translated pivot $(b-1)B$ is not the full target, so these further steps are included. Increase the starting order by a fixed tower bound to put that error inside the specified width. From these close positions the next regular signed comparison at order $n+1$ starts at $-B+y$ with $|y|\le b^{-22b}B$. Until it hits zero the translated variable $y$ has signed order $n$ and coefficient $b+d$. FiniteFastAgreement gives a common first hit per deadline tag, hence at most $u$ images in total on this orbit. The tag uses $2^{B/b}$, which permutes the orbit. Counting **images** gives the second line of (3).

These arguments use the ordinary and signed rules only for the indicated finite portions. In particular the third record at $d$ can determine an endpoint far from its continuing position at a deletion order. It is counted in (2) even in that case.

## 4. Summing before taking a limit

**Theorem.** There is a common lower bound $n_0$ of fixed tower height and a further quantity $C_*$ of fixed tower height such that for every $H\ge n_0$,
$$
        \sum_{n=n_0}^H Z_{1,n}\le Hu+C_* ,\qquad
        \sum_{n=n_0}^H Z_{2,n}\ll H\,b(b/J)u+C_* .                  \tag{4}
$$
The implied constant is absolute. The estimates can be summed over the rotation orbits, replacing $u$ by $\ell$ and increasing $C_*$ by a factor at most $b$.

Indeed choose $n_0$ for the preceding recursions. The initial counts are bounded by $b^{O(n_0+1)}$ from the chart sizes and bounded records. The first inequality follows by telescoping and (2). Thus $\sum E_n\ll (b/J)Hu+C_*$. Iterating the last line of (3) at most $22b+1$ times suffices since $A_n(x)=0$ for $x\ge1$. The initial $22b+1$ terms can be bounded by their full chart sizes. Hence $\sum A_n(\epsilon)\ll b(b/J)Hu+C_*$ with possibly a larger fixed tower bound. Telescoping in the second line gives (4). All quantities absorbed into $C_*$ come from fixed-height towers by a fixed finite number of operations, including the initial sizes, the finitely many deletions and the initial $22b+1$ orders. $\square$

The [finite checks](verify_finite_layers.py) include varying deletion times in nested lists and the finite-sum charges for both layers. For the original mean estimates at the first exact coefficient see [QuantitativeImages](QuantitativeImages.md).
