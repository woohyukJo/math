# An exact path cannot keep missing checkpoints at consecutive powers

Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $F(x)=x+s(x)$. Use the ordered upper threshold $A$ at stride one, modulus $m$ or $D$ with stable residues, and a phase set invariant under every sufficiently high power-of-$b$ clock shift as in [GrowthEquivalence](../comparison/GrowthEquivalence.md). Assume the exact exit hypothesis of [RepeatedPassages](../common/RepeatedPassages.md) at $A$ on this set.

**Theorem.** Put $P=b^h$, $Q=P/b$, $E=dQ$ with $2\le d\le D$. Consider an exact path
$$
 x(t+1)=F(x(t))+A-s(t)
 \tag{1}
$$
of the required phase, nonnegative through clock $E$, starting at a nonnegative clock and height bounded by any fixed polynomial in $h$. For all sufficiently large $h$ either it hits $E$ by clock $E$, or
$$
                         x(E)\le Q+O_b(h). \tag{2}
$$
The constants may also depend on the fixed comparison data. For a hit, the first alternative requires only a visit at or above $E$, with no requirement that the path remain there. We use **equality** in (1). No upper lag test or estimate of the fastest critical speed is used.

The argument compares the same trajectory at all intermediate powers $B=b^r$ with $\sqrt h\le r\le h-2$. A path contradicting the theorem must approach the line at every such power without activating the exit condition. Removing identical terminal prefixes produces one short list of possible deficits for the **entire** range of exponents. Most dyadic intervals of exponents then have only small deficits, for which the required first return is too restrictive.

## 1. Checkpoints and large gaps

The hypothesis for all sufficiently large powers supplies a successful finite test at a sufficiently large fixed power $S$ in [FiniteExit, Section 2](../common/FiniteExit.md). We use its propagation to multiples of $S$. Call an input at clock $C$ or $C+1$ with height at least $C$ a checkpoint when $C>0$ is a multiple of $S$. Also allow clock $C+2$ with height at least $C+R_*$, for the fixed large-entry threshold $R_*$ there. If $C<E$ any such checkpoint gives a hit of $E$ by its clock, or a hit has already occurred. Assume from now on there is no hit.

We record a consequence of the linear late bound in [FiniteBounds, Section 1](../common/FiniteBounds.md). There are uniform constants such that for sufficiently large $r$, $B=b^r$,
$$
 x(B)\le B-r^4\quad\Longrightarrow\quad
 x(t)\le B+O_b(r)\qquad (B\le t\le bB). \tag{3}
$$
Use only the part of the interval present on the path. This also holds for the ordered upper inequality. Before crossing $B$ the gains are bounded by $I_r=Dr+|A|+2$. On the excess above $B$ subtract $B$ from clock and state. The coefficient is at most $A$ by subadditivity and $s(B+u)=1+s(u)$ for $0\le u<DB$. The residue condition is preserved and the translated phase is allowed. Each crossing from below has excess at most $I_r$, and the initial gap delays every crossing past the quadratic late threshold for this floor. Thus the peak on each such portion is $O_b(r)$. This proves (3).

If (3) applies at any one exponent $r\le h-1$ in the range under consideration, it applies successively at all larger powers up to $Q$, giving (2). Therefore assume
$$
 x(b^r)>b^r-r^4\qquad
       (\lceil\sqrt h\rceil\le r\le h-1). \tag{4}
$$
All these clocks and the earlier clocks used below are present since the initial clock is polynomial.

For $B=b^r$ in this range put $Y_r=B-1-x(B)$. Then
$$
                         3Dr/2<Y_r<r^4 . \tag{5}
$$
Indeed $Y_r$ is nonnegative by absence of a checkpoint. When at clock $B+t$ with $x<B$ and $z=B-1-x$, the next deficit is
$$
 z'=F(z)-Dr+1-A+s(t). \tag{6}
$$
From $z\le3Dr/2$ at $t=0$, the first output is negative or at most $Dr/2+O_b(\log r)$. In the latter case if still nonnegative, the second output is at most $-Dr/2+O_b(\log r)$. Either case gives a checkpoint.

In fact $x(t)<B$ at **every** input before $B$ on the path. Otherwise take the last fall below it before its clock. The deficit on that fall is at most $Dr+|A|+2$ and the subsequent deficits obey $z'=F(z)-A-s(B-1-t)$ by complementation. The reverse bound [AnyStride, (2)](../comparison/AnyStride.md) gives $Y_r\le Dr+o(r)$, contradicting (5).

## 2. One list shared by all intermediate exponents

Set
$$
 k=\lceil6\log_b h\rceil,\qquad U=b^k,\qquad C=B-U .
$$
Here $C$ is a positive multiple of $S$. By absence of a checkpoint $x(C)<C$, whereas $x(B)>C$ by (4). Take the last nonnegative portion of $x-C$ on $[C,B]$ ending at $B$. Its first input has height at most $Dk+|A|+2$ above $C$. In fact $s(x)\le Dr$ below $B$ and $s(C+t)=D(r-k)+s(t)$ for $0\le t<U$. Every input and output on this portion is below $B$. Thus after subtracting $C$ from both coordinates we have exactly (1) on the remaining part of $[0,U]$, with an allowed translated phase.

The entry must be at local time $O_b(k^2)$, since any later entry from this floor has peak $O_b(k)$ by the late bound, and the required endpoint is at least $U-r^4$. Hence the clock and height at entry are both at most $k^3$ for large $h$.

Use [ExactLiftSurvival, Section 1](../comparison/ExactLiftSurvival.md) with floor $k^3$ and common clock $b^{5\lceil\log_b(k^3)\rceil}<U$. All our translated paths survive to $U$. At the common clock there are at most $(\log k)^{2+o(1)}$ possible states. A state determines its continuation to $U$ by equality in (1). The endpoint is $U-1-Y_r$. Thus **one list** $\mathcal Y$, independent of $r$, contains every $Y_r$ in (5), and
$$
 |\mathcal Y|\le (\log\log h)^{2+o(1)} . \tag{7}
$$
No comparison between the physical entries at different heights $h$ is needed.

## 3. The last return at each power

Fix $\lceil\sqrt h\rceil\le r\le h-2$ and on the next clock interval use
$$
 v(t)=x(B+t)-B,\qquad 0\le t\le DB .
$$
This coordinate starts negative, and (4) at $r+1$ gives $v(DB)>DB-(r+1)^4$. On every nonnegative portion it obeys the upper comparison at $A$, with equality when $v<B$. Let $j$ be the beginning of its **last** nonnegative portion, and put $w=v(j)$. The one-step bound from below gives $0\le w\le I_r$. By the quadratic late bound $j=O_b(r^2)$, since a later start would preclude the required endpoint.

We claim
$$
                       |w-j|\le(\log r)^5 \tag{8}
$$
for all sufficiently large $r$. For the upper side, if $w>j+(\log r)^5$, advance to the next local multiple of $S$, including the present index when aligned. These at most $S$ steps cost $O_b(\log r)$ each at most, and the state stays below $B$ in the translated coordinates. This gives a checkpoint at the corresponding absolute clock, a contradiction.

For the lower side take
$$
 l=\lceil5\log_b r\rceil,\qquad
 L=b^l,\qquad M=b^{\lceil (9/2)\log_b l\rceil}.
$$
Thus $l^4=o(M)$ and $M=o((\log r)^5)$. We have $j<L$ and $L<B$. If $w<j-(\log r)^5$, in the interval $[aM,(a+1)M)$ containing $j$ the initial state is below $aM-M/2$. Until reaching $aM$ all gains are at most $I_l$. Above this pivot subtract $aM$ from both clock and state. Each crossing has excess at most $I_l$ and is delayed beyond the local quadratic threshold, as $M/(2I_l)\gg l^2$. Subadditivity and the matching clock prefix give the upper rule at $A$ on the excess. Thus its peak is $O_b(l)$. At the next boundary the gap to the new pivot is at least $M/2$. Repeating this argument up to $L$ gives
$$
 v(L)\le L-M/2\le L-l^4 .
$$
Applying (3) to $v$ from $L$ successively through $B$ now gives $v(DB)\le B+O_b(r)$, impossible. This proves (8).

In particular $j\le Dr+O_b((\log r)^5)$. Let $\tau\le j$ be the **first** local clock with $v(\tau)\ge0$. Until this first return, (6) holds with initial value $Y_r$. Each step decreases the deficit by at most $Dr+|A|+1$, so
$$
 Y_r\le C_b r^2 \tag{9}
$$
for a fixed constant $C_b$. We do not infer (8) for the first return when there are several.

## 4. Choosing an interval with early first returns

There are $\gg\log h$ pairwise disjoint dyadic intervals $[L,2L)$ of integer exponents in $[\lceil\sqrt h\rceil,h-2]$ with $L$ a power of two. Write $l=\log L$ on each. Discard an interval if some $Y\in\mathcal Y$ satisfies
$$
                  L^2/l^{16}\le Y\le4 C_b L^2 . \tag{10}
$$
For each positive $Y$ the permitted $L$ range here has ratio at most $2\sqrt{C_b}(\log h)^8$, hence contains $O_b(1+\log\log h)$ powers of two. By (7) this discards $o(\log h)$ intervals.

Fix a remaining interval. For every $r$ in it (9) forces $Y_r<L^2/l^{16}$. While (6) has nonnegative inputs up to the first return, the deficit decreases by at least $Dr/2$ for sufficiently large $L$. Indeed its starting size is polynomial in $L$ and all clocks in use through $j$ are $O_b(L)$ by Section 3, so both digit costs are $O_b(l)$ as long as the starting bound is respected. Induction proves that bound. Consequently
$$
 \tau\le T=\lceil L/l^{15}\rceil. \tag{11}
$$

## 5. Counting the exponents

First suppose $\tau=j$. Iterating (6) over the $\tau$ steps with nonnegative inputs and using $z_\tau=-1-w$ gives
$$
 |Y_r-\tau(Dr-1)|\le C'_b\big(\tau l+l^5\big) . \tag{12}
$$
Indeed all digit costs here are $O_b(l)$ and $w=\tau+O_b(l^5)$ by (8). For a fixed list value $Y_r$ and $\tau$, at most $O_b(l+l^5/\tau)$ integers $r$ satisfy (12). Using (7) and (11), all such exponents number at most
$$
 O_b\big(|\mathcal Y|(Tl+l^5(1+\log T))\big)=o(L).
$$

It remains possible that $\tau<j$. After the first return every new loss of the nonnegative coordinate $v$ through clock $j$ produces a deficit $O_b(l)$ by the digit cost on that clock, since $j=O_b(L)$. Formula (6) gives immediate re-entry with height $Dr+O_b(l)$. The upper argument for (8) applies to **each** such re-entry. In fact from height $Dr+O_b(l)$ the next fixed number of updates stay nonnegative and less than $B$, and a lead exceeding $(\log r)^5$ forces a checkpoint. Thus every additional re-entry is at time at least $Dr-O_b(l^5)$. The last one is at time at most $Dr+O_b(l^5)$ by (8). In particular the **first loss after $\tau$** is at a clock
$$
                         t_-=Dr+O_b(l^5). \tag{13}
$$

The first return itself has height at most $\tau+(\log r)^5$ by the same checkpoint argument for a putative larger height. Hence its height and clock are at most $2T$ for large $L$. From that return up to the loss (13), the rule on $v$ is the **same exact equation** (1) for every $r$. Indeed the inputs stay below $B$: they start at $O(T)$ and in $O_b(L)$ steps gain at most $O_b(L\log L)$, by a first crossing of $L^3$. The first loss in (13) is later than $2T$. At the common clock $2T$ the height is $O_b(T\log T)$ by the same digit bound, this time with a provisional ceiling $T^3$.

There are only $O_b(T\log T)$ possible states at this common clock, each determining a unique first negative time if any. For each such time (13) permits $O_b(l^5)$ integers $r$. Thus $\tau<j$ accounts for $O_b(T\log T\,l^5)=o(L)$ exponents too. The two counts cannot cover the $L$ integers in the chosen interval, contradicting (4). This proves (2). $\square$

## 6. Application to the remaining block

Use [PhaseBridgeBlocks](PhaseBridgeBlocks.md) for sufficiently large bases, with the exit hypothesis on the whole negative cycle at its unit-stride upper threshold $A$. The only remaining case there is a first repetition in block $3$ at index $3Q+t_0$, $0<t_0<h^3$. The reset is $O_b(h)$, and by [PhaseBridgeGrid](PhaseBridgeGrid.md) there is no further repetition before $4Q$. Any repetition at or after $4Q$ gives an admissible arrival by the late bound in Section 1 of PhaseBridgeBlocks. We may therefore suppose there is none.

On the remaining interval write $x(t)=w(3Q+t)$, $t_0\le t\le E=P-3Q$. The nonnegative portions follow (1), since $s(3Q+t)=3+s(t)$ for $0\le t<E$. A small arrival on the negative side at the penultimate clock already suffices. If the last output is negative, its magnitude is at most $H+O_b(1)$ from the preceding nonnegative input, also sufficient. Assume $x(E)\ge0$. The final nonnegative portion starts either at the reset or at an entry of size $O_b(h)$ from below. If its starting time exceeds $h^3$ it has peak $O_b(h)$ by the late bound. Otherwise the theorem above applies.

If $x$ hits $E$ by the deadline, the reverse estimate of Section 4 of PhaseBridgeBlocks gives $x(E)\ge E-H-o(h)$. Thus the offset in block $2$ is at most $3Q+H+o(h)$. In the other case $x(E)\le Q+O_b(h)$ and the offset is at least $P-Q-O_b(h)$. Both lie in (1) of PhaseBridgeBlocks. The same placement therefore merges every earlier arrival on the label. As the placements cover arbitrarily large initial segments, **the exit hypothesis on the full negative cycle implies a single meeting class on the physical label in every sufficiently large radix**.

This is a conditional statement. It does not establish the required exact exits at the upper threshold or identify the critical coefficients on different rotation sets.

The [integer examples](verify_phase_bridge_powers.py) check the physical and translated updates in this argument and [PhaseBridgeDelay](PhaseBridgeDelay.md), including returns after a loss. They also check the integer grid recursion of [PhaseBridgeGrid](PhaseBridgeGrid.md) and the dyadic counting step on finite examples. They do not test an asymptotic cutoff or the exit hypothesis.
