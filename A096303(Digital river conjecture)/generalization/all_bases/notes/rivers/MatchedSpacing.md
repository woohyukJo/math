# Simultaneous upper and lower bounds at the power-saving visits

Fix $b\ge2$, $D=b-1$, $m$ its odd part and $e\ge0$. Write $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$ and $L(z)=s(z)+e$. For two permitted starts on the same label write $D_y(z)$ for the distance from a point $z$ of the first orbit to the nearest visit of the second orbit in that phase modulo $m$.

[RelativeSpacing, Theorem 3](RelativeSpacing.md) gives polynomial relative proximity after allowing a partition into at most the period many parts. We insert the small rank reductions of [CommonSpacing](CommonSpacing.md) and choose a **nonzero** rounding target in the large-gap case. This retains the power saving while making the absolute lower bound hold on the very same visits. The scale for the lower bound is the logarithm of the **local step**.

## 1. Statement

Put
$$
 h=\lfloor\log_b M\rfloor,\qquad P=b^a\le Dh/8<bP,\qquad
 p=57D,\quad B=(1+a)^{2(p+1)},\quad t=\lfloor a/(\log a)^2\rfloor .
$$
Here $\log$ without a base denotes the natural logarithm. One may take $p=4D$ for $b\ge11$. Fix $0<\gamma\le1/3$. In the following statement all starts are at most $M$ and $M$ is sufficiently large.

For each label of period $\ell$ there is a partition of its starts into at most $\ell$ parts. For each pair $x,y$ in the same part which never meet, there are $t$ consecutive visits of each orbit, paired in their natural order, in
$$
 \left(M,\ M+2M b^{-\lfloor P^{1-\gamma}/(8D)\rfloor}\right). \tag{1}
$$
Each pair of visits $z,w$ has the same phase and satisfies
$$
 \begin{aligned}
 &D_y(z)=|z-w|=D_x(w),\\
 &D\log_b L(z)-O_b(a/\log a)\ \le\ |z-w|\
    \ll_b B P^{-\gamma} L(z),\\
 &L(z)\asymp_b L(w),\qquad P^{1-\gamma}\le (1+o(1))L(z),\qquad
 L(z)\le(1+o(1))P .
 \end{aligned} \tag{2}
$$
The second line also holds with $L(w)$ in place of $L(z)$. The relative upper bound extends to at least $\lfloor P^\gamma\rfloor$ consecutive paired visits, including the $t$ in (2). The partition may vary with $M$, and different pairs may use different blocks from a common placement.

## 2. Building the list of trials

Use the first image of [CommonSpacing, Section 1](CommonSpacing.md) with $R=\lceil(1+a)^{p+1}\rceil$. Label its elements even if they later become identified. There are at most $R$ and we keep the whole list of distinct current values $S$. A trial changes the drift and exponent by
$$
 d=A+1-D\tau,\qquad k'=k+\tau\qquad(\tau\ge1).
$$
As in [RelativeSpacing, Section 8](RelativeSpacing.md), put $H=P^{1-\gamma}$, $B_1=R^2+1$, and first use an untested block of drift $A_0\in[2H,2H+D]$ in the required class. Every subsequent test has a preceding block of width $b^{\Omega_b(P)}$.

Use at most $B_1$ principal trials. Immediately before each, repeat any reduction of the full list with $1\le\tau\le L_0$, where
$$
 L_0=\lfloor H/(1+a)^{p+5}\rfloor.
$$
A reduction means that two distinct current offsets have equal first exit from the chosen block. Stop the reductions when every one of these options acts injectively on $S$. There are at most $R-1$ reductions in the **whole** procedure. The loss in drift they cost is at most $DRL_0=o(H)$. The local step before exit is at most $d+Dk'$, so every new offset stays below $2P$. As in CommonSpacing, every distinct equal-phase pair of offsets remaining just before a principal trial satisfies
$$
 |F(v)-F(w)|\ge D\log_b H-O_b(\log a). \tag{3}
$$

To see (3), a meeting in bounded time for any one of the $L_0$ possible drifts would reduce the list. The powers delimiting the blocks exceed the range of those iterates. Apply [DigitSteering, (8)](DigitSteering.md) using $\log_b L_0=\log_b H-O_b(\log a)$.

At each principal trial with preceding drift $A$, use
$$
 \frac A{1+1/(4B_1)}\le d\le \frac A{1+1/(8B_1)},\qquad
 d\equiv A+1\pmod D . \tag{4}
$$
The drift stays between $H$ and $3H$, since the total principal loss is at most $(2H+D)/4$. The total number of blocks is $O_b(B)=o(P)$, and the sum of the drift and $D$ times the exponent at any stage is $P+O_b(a+B)$. All entries are below $2P$. To place the string as in [CommonSpacing, Section 3](CommonSpacing.md), take the first multiple of $b^{K}$ above $M$, with $K=h-\lfloor H/(8D)\rfloor$. Its enclosing prefix has effective drift below $H/4$. At the last block of exponent $k_f$ the required extra prefix weight is positive and at most $d_f$, so a prefix ending in a nonzero digit fits since
$$
 k_f+d_f/D+2\le P/D+o(P)<h/2.
$$
Reverse the successive carries by the rule $V_{\mathrm{prev}}=V b^\tau-1$ on prefixes. The first block has a preceding prefix of weight one less, so all starts enter the domain defining the first image. The entire placement fits (1).

For each initial pair on a common label retain an obligation until treated. At each trial choose an untreated pair with matching entrance phases or gap at least $200bB_1H$, if one exists. Equal offsets already give a meeting and can be marked treated without a trial. The phase of an entrance uses the new drift, fixed modulo $D$ before the choice. The label propagates since $b^k+A\equiv d\bmod m$. When no eligible pair is left, take one final principal trial, with any allowed drift, and partition each label by phase at that final entrance. Within a part, nonmeeting pairs must already have been treated, since none with equal entrance phases was left. It suffices to prove the required estimates when treating an eligible pair. Always propagate all offsets through the selected block by ordinary iteration, regardless of which obligations have been marked.

## 3. Large differences and a controlled residual

Write $v<w$ for the offsets of the selected pair and $g=w-v$. Suppose $g\ge200bB_1H$. Set $U=\lfloor P^\gamma\rfloor$, and fix
$$
 E=1000D(U+1)(a+1).
$$
For $d$ in (4), $g/d$ sweeps an interval of length $g/(8B_1 A)\ge8b$. Choose an integer $k$ in its middle half with $2^k(v+d)\equiv w+d\bmod m$. This is just one class modulo $\ell\le b$. We have $1\le k\le 3P^\gamma$. The value $g/k$ is at distance $\gg_b H/B_1$ from both ends of (4). Since $E=o(H/B_1)$, we can round $(g-E)/k$ to an allowed drift with
$$
 |g-kd-E|\le Dk .
$$

Advance the lower entrance by $k$ steps. Compare the two orbits for steps $1,\ldots,U$ after that alignment. Every position through these times and one further step stays below $P^2$ in the local coordinates, by the step bound $d+2Da$ up to first crossing and $(k+U+2)d=O_b(P)$. Thus the difference between aligned positions differs from $E$ by at most $Dk+(k+2U)2Da<E/2$. The phases agree and the distances are $\asymp_b P^\gamma a$. In particular the lower bound in (2) holds and $P^\gamma a/H\ll_b BP^{-\gamma}$ because $3\gamma\le1$. Both step lengths are $d+O_b(a)$. At a distance $o(H)$, the previous and next visits of either orbit are farther from the other point than the paired visit. This proves the nearest-visit assertion without assuming any ordering before the block.

## 4. Small differences, on two sides of the same boundary

Now $g<200bB_1H$ and the entrance phases agree. Write $Y$ for the trial boundary.

**First suppose $g>10E$.** Use the last $U$ visits before the boundary on each orbit, paired backwards from the respective last visits. At $Y-r$ for $1\le r\le P^2$, the step is
$$
 A+Dk_{\rm prev}-s(r-1)=P+O_b(a+B).
$$
All these visits, and the visits just before them, lie in this range by the preceding block length and step bound. In the difference the common term cancels, so the distance changes by at most $2Da$ per step back from the entrances. Consequently it is at least $g/2$ and at most $O_b(BH)=o(P)$ throughout. The preceding and following steps of each point, including the last step across the cut, have length asymptotic to $P$. This yields (2) and the longer relative estimate. Any option in (4) works.

**Finally let $g\le10E$.** Use the first $U$ steps after the cut, starting with step one. The relative estimate holds for any choice by the trivial accumulated digit bound, since $g+2UDa=O_b(P^\gamma a)$. To secure the absolute bound for steps $1,\ldots,t$ we need a little more care.

When $g>a^3$ the short-time error $2tDa$ is already small enough. Otherwise put $C=b^{\lceil10\log_b a\rceil}$ and exclude those options for which $v+jd$ is within $2a^4$ of a multiple of $C$ for some $1\le j\le t$. The progression in (4) has length $L'\gg_b H/B_1$. Counting by the periods $C/\gcd(C,jD)$ excludes a fraction
$$
 O_b\left(t\big((a^4+t)/C+C/L'\big)\right)=o(1).
$$
At a surviving drift both local positions at every one of these times are in a common $C$-block, by the size of $g$ and the accumulated digit error. The first-step distance is (3), and every further loss up to step $t$ is at most $D\log_b C=O_b(\log a)$. This proves (2), since $\log_b L(z)=\log_b H+O_b(1)$ here. The distance remains $o(H)$ for all $U$ steps, and each has a previous and following step of size at least $H$ in the block. This completes the proof. $\square$

## 5. A condition for bounding the number of classes

If there are more than $\ell$ permanent classes on this label, choose $\ell+1$ fixed representatives. One pair $x,y$ occurs in one part at arbitrarily large $M$. For every phase on this label, along a subsequence of positions of the first trajectory in that phase we then have simultaneously
$$
 \begin{split}
 D_y(z)/L(z)&\le(\log_b z)^{-\gamma+o(1)},\\
 D_y(z)&\ge (D-o(1))\log_b L(z).
 \end{split}
$$
Indeed every segment in (2) contains every phase for sufficiently large $M$. Thus to bound the number of classes by $\ell$ it suffices to exclude this range of distances for every nonmeeting pair in one phase per pair, even for a single fixed $\gamma$ in the specified range. This would still leave the problem of identifying potentially different classes corresponding to distinct parts.


The [integer tests](verify_matched_spacing.py) check a full segment after rounding to a nonzero residual, the pre-carry comparison by complementation and the small-gap exclusions. Their finite trial budgets illustrate the individual estimates only.
