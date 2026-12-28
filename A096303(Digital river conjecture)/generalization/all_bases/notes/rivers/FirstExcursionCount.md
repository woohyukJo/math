# Counting the first large excursion at a fixed clock prefix

**Status.** Hand proof candidate. The counting argument uses exact updates and works in every base with a nonzero label. The explicit bounds starting at base eleven use the two uniform comparison certificates in [ThirdPassage](../comparison/ThirdPassage.md) and [UpperDigit](../comparison/UpperDigit.md). This note estimates a number of classes. It gives no uniform finiteness assertion when the bound grows with the size of the input.

Let $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Fix a nonzero doubling label $\mathcal R$ of $x+e\bmod m$ and use the full stable lift of its negative for the depth comparison. Denote by $c$ the minimum of the **exact** thresholds $a_{\rm f}$ of [ExactFloor](../comparison/ExactFloor.md) over its minimal rotation orbits. Thus there is a common linear peak bound through $c-1$. At $c$ the bound on the number of records in [JumpLifetime, Section 2](../comparison/JumpLifetime.md) applies on each minimizing orbit. On all other orbits one still has a linear peak bound.

Take an integer $a$ with the checkpoint property of [EarlyFilter, Section 1](EarlyFilter.md). Namely, from any bounded nonnegative clock and any height in $[h^2,P)$, $P=b^h$, the exact ordinary comparison
$$
    v'=F(v)+a-s(t),\qquad v-t+a-1\bmod D\text{ on the chosen lift}
$$
reaches $P$ by $bP$ without a prior negative output for all sufficiently large $h$. Write
$$
 r=a-c,\quad H_X=1+\log(2+e+\log_b^*X),\qquad
 L(z)=1+\log(2+z),\quad E(z)=1+\log(2+\log(2+z)).
$$
The checkpoint test at clock zero from the first compatible value at or above $h^2$ implies $r\ge0$ by the linear estimate below $c$.

## 1. Results

Use the count $R_{\mathcal R}(e;X)$ of meeting classes represented by permitted starts up to $X$ on the chosen label, allowing unequal iteration counts. For a fixed $p$ we have
$$
 R_{\mathcal R}(e;X)\ll_{b,a}
      H_X^{\max(0,r-1)}L(H_X)^p .
                                                                    \tag{1}
$$
If $r\ge2$ one may replace the factor $L(H_X)^p$ by
$$
                     L(H_X)^{5500}\,E(H_X)^{1/2+o(1)}.             \tag{2}
$$
The exponent $5500$ comes entirely from the width used to remove early entries. The exponent $1/2$ comes from counting exact trajectories at the critical coefficient.

In particular for **every** $b\ge11$, putting $A=\lceil b/3\rceil$, $B=\lceil3b/8\rceil$, the total number of classes up to $X$ at $e$ satisfies
$$
 \boxed{\quad
   R_b(e;X)\ll_b H_X^{A+B-2} L(H_X)^{5500} E(H_X)^{1/2+o(1)} .
       \quad}                                                       \tag{3}
$$
The expression $o(1)$ is for $H_X\to\infty$ at fixed base. The exponent of $H_X$ in [EarlyFilter, (2)](EarlyFilter.md) was $4D-2$ in this range.

There is also a bound without the preliminary removal, useful for the natural ranks of [NaturalRanks](NaturalRanks.md). Take $d=P-Dh-a$ and $k=2h+6$. Suppose also that the passage from clock zero holds for every nonnegative depth below the target on the prescribed negative label modulo $m$, allowing a bounded number of exceptions. The number of distinct first offsets from starts on the physical label in $[0,d+Dk)$ is
$$
           O_{b,a}\big(h^r E(h)^{1/2+o(1)}+L(h)^p\big)              \tag{4}
$$
including inputs with unstable residue modulo $D$. In particular at $a=A$, $b\ge11$, this gives
$$
                   R(d,k)\ll_b h^{A+B-1}E(h)^{1/2+o(1)}            \tag{5}
$$
on every nonzero label.

## 2. First excursion in one clock interval

Use $N=bP$. From a local input $X=iP+y$, $0\le y<P$, the initial depth is $P-1-y$ at clock $i$. A tentative depth $\ge P$ gives an actual hold, with the output depth reduced by $P$ and the old clock kept. In the following coordinate the position at clock $t$ is
$$
                            (t+1)P-1-v .
$$
As long as $0\le v<P$ we compute $v'=F(v)+a-s(t)$ and otherwise, with $y=-1-v$, we compute $y'=F(y)+s(t+1)-Dh-a$. The clock advances by one except for a hold. A change of sign or hold has new magnitude $O_b(h)$, allowing constants to depend on $a$. The residue in the depth comparison is the negative of the physical phase modulo $D$, and doubles on each step including a hold. These identities are as in [CriticalRowWindows, (4)](CriticalRowWindows.md).

Start counting just after a first hold by clock $N$, so the new time $t_0$ is one less than the tentative hitting clock. We also allow any small signed entry $|v|\le C h$ by $N$. Assume the phase is stable. Through $2N$ each negative portion has $|v|=O_b(h)$ by complementing the clock below $b^2P$ and using [AnyStride, (2)](../comparison/AnyStride.md) at fixed decreasing coefficient $2D-a$. This validates the negative chart by first crossing.

Set
$$
 R=h^8,\qquad M=b^{\lceil 32\log_b(h+2)\rceil} .
$$
Watch for the first time with $v\ge R$, up to and including clock $N$. There is no further hold before this event since a gain is at most $Dh+|a|$ below $P$. Divide the clock inputs in $[0,N)$ into intervals $[jM,(j+1)M)$ and assign the event to the interval containing the **input** that produces it.

Before the event, at every new interval boundary the depth is at most $C_1h$ or negative. Indeed, on the last $2R$ inputs of the preceding interval the digit cost is at least
$$
               D\log_b M-D\lceil\log_b(2R)\rceil .
$$
While $0\le v<R$ this exceeds $s(v)+a$ for large $h$. A continuing depth decreases by at least one per step, and every fresh nonnegative depth is $O_b(h)$. If the first interval is partial its initial height is already $O_b(h)$. The same proof applies at $N$ when the event is absent.

On the last nonnegative portion in the event interval ending with the event, subtract $jM$ from the clock. The resulting coefficient is exactly $a-s(j)$ since all inputs fit in the interval. The entry has height $O_b(h)$ by the preceding paragraph. The new normalized phase is allowed, since $jM\equiv s(j)\bmod D$, and the cycle allows every rotation.

* For $s(j)>r$ this is impossible by the uniform linear bound below $c$ in ExactFloor. Uniformity over all smaller coefficients follows by embedding any finite exact portion into coefficient $c-1$ using a sufficiently high clock prefix.
* For $s(j)=r$ the number of distinct continuations through the event, from a point at or before the event, is at most $E(h)^{1/2+o(1)}$ at this $j$. Indeed on any orbit with higher threshold the event is again impossible. On the other orbits the delayed estimate of ExactFloor bounds the local entry time by $h^2$ for large $h$. Put $q=\lceil4\log_b(h+2)\rceil$, $Q=b^q$. The height at entry is below $Q/b$, the entry time below $Q$, and $3Q/2<R$. Thus [JumpLifetime, (5)](../comparison/JumpLifetime.md) supplies $(\log q)^{1/2+o(1)}$ records. Restoring $jM$ gives a physical clock and position at each record. Determinism suffices from then on.
* For $s(j)<r$ only $O_{b,a}(L(h)^p)$ records per $j$ are needed, for some fixed $p$. Continue the signed path to $(j+1)M$. The nonnegative portions have peak $O_{b,a}(M+h)$ by [LinearComparison](../comparison/LinearComparison.md), precluding a hold through this boundary. The negative side is $O_b(h)$. In the next interval the clock prefix has sum at most $s(j)+1$. Thus in a bounded number of steps an initially negative depth becomes nonnegative, since its magnitude loses at least $Dh/2$ per step at these bounded local clocks. Apply [SpatialCompression](../comparison/SpatialCompression.md) with scale $M$, entry clock bounded, entry size $O_{b,a}(M)$ and local coefficient $a-s(j+1)$ in a fixed finite set. Its records have size $O_{b,a}(M)$ and suffice even if the deterministic continuation changes signs. All steps fit before $2N$.

When no event occurs the same last argument applies at $N$ itself with prefix digit sum one. The input size there is only $O_b(h)$. In particular this case needs just one additional $O_{b,a}(L(h)^p)$ term in the count.

The use of the **first** excursion is important. Merely marking intervals with $s(j)=r$ would allow very large inherited heights and would not justify applying the critical estimate at a polynomial floor.

## 3. Counting prefixes after the early entries have been removed

Take $L_0=(1+\lceil4\log_b h\rceil)^{110}$, $t_*=L_0^{50}$, and $W=b^{h-14t_*}$. As in [EarlyFilter, Sections 2–4](EarlyFilter.md), use the local domain $[0,2bP]$ and exclude for now all inputs in
$$
               [iP-2h^2,iP+W],\qquad 0\le i\le2b+1 .
$$
For the others the checkpoint property forces the first hold, and
$$
                         t_0\ge W/(Dh+|a|+1)-1 .
$$
Indeed the initial depth is at least $h^2$ and less than $P-W$. Every gain before the hold is at most $Dh+|a|$. As the physical residue is already stable in this application we may use Section 2 directly.

Among $j$ with $s(j)=v$ that can produce the event, at least one unit of digit sum lies in the leading $O_b(L(h)^{5500})$ places of the $h+1-\log_b M$ digits. This follows from $(j+1)M>t_0$ and the lower bound just proved. Hence $v=0$ is impossible, and for each $v\ge1$ there are at most
$$
                     O_{b,v}\big(L(h)^{5500}h^{v-1}\big)
$$
choices by distributing the other $v-1$ units arbitrarily. Using Section 2 gives
$$
  O_{b,a}\left(
       L(h)^p+
       L(h)^{5500}h^{r-1}E(h)^{1/2+o(1)}
       +L(h)^{5500+p}h^{r-2}\right)                               \tag{6}
$$
records, omitting the second term if $r=0$ and the last if $r<2$. The smaller powers of $h$ absorb the extra logarithms when $r\ge2$. All records are visits in a block of width $b^{2h+6}$, since the row indices are at most $2N$ and $M=o(P)$.

The selection and placement of EarlyFilter apply unchanged. At most $m(2b+2)$ excluded inputs remain on the selected list, because a larger number allows a strict reduction using the drift in [DelayedRemainder](DelayedRemainder.md). Every original start is first advanced $\alpha$ times for stabilization. The choice of $h=O_b(H_X)$ there and the bound (6) for all other inputs give (1) and (2). This use of the selection does not assume that a chosen start retains its position when a different test is used.

## 4. The local rank and the universal numerical exponent

Without the initial removal and on $[0,d+Dk)$ the inputs below $P$ start at clock zero. Use the stronger checkpoint property for them. If a phase was unstable and the hold occurred in the first $\alpha$ steps, advance through those steps before applying Section 2. Immediately after the hold the depth is $O_b(h)$, and it remains of that size for a bounded number of further steps, with no further hold. A later first hold already has stable phase. For an input at least $P$, use a small signed entry at clock zero directly, and again advance a bounded number of steps if needed. Here $d+Dk=P+Dh+6D-a$. It suffices also to allow a bounded number of exceptions to passage by including their exits separately.

The number of prefixes of weight $v\le r$ is now $O_{b,v}(h^v)$. The count from Section 2 becomes
$$
          O_{b,a}\big(h^r E(h)^{1/2+o(1)}+(1+h^{r-1})L(h)^p\big),
$$
which gives (4) since $L(h)^p=o(h)$.

For $a=A$ in the indicated bases ThirdPassage proves the stronger passage from clock zero with arbitrary phase. It also supplies the checkpoint property from every fixed bounded clock and heights at least $h^2$. Indeed for sufficiently large $h$ the starting height is already in a strictly higher block of width $b^2$ than the clock. Start directly with the matched pivot in [TwoDigitPassage, Section 4](../comparison/TwoDigitPassage.md) and the recovery bounds of ThirdPassage. Before the power target every next such pivot and its next mesh point fit. In particular a nonzero starting clock larger than the initial allowance $I$ of ThirdPassage needs no extension of the short digit certificate.

By UpperDigit, $c\ge1-B$, so $r\le A+B-1$. This gives (5) even for smaller $r$, and gives (3) from (1)–(2) since $A+B-2>0$ here. Sum over the finitely many labels and use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for the zero label. $\square$

The [integer checks](verify_first_excursion_count.py) test the signed clock convention, the digit estimate at the end of each interval, and the prefix counts. They check finite instances of the counting steps. The threshold estimate is the hand argument above.
