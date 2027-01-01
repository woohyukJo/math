# From fast hits to a fixed mesh using the ordered potential

This is the argument used in the [Lean projection](../../lean/Classification/General/PreMesh.lean)
for $128\le b\le256$. It reuses the certificates for the height and
speed bounds. In particular the descent to order 24 does not require
a separate comparison of the length-$b^3$ envelopes of
[CellCeiling](../comparison/CellCeiling.md) or a lower cutoff on the
order for a compactness argument.

## 1. A prefix estimate

Fix a nonzero row. Let $d$ be its common certified floor,
$D=b-1$, and $L$ its largest phase below $D/2$. Write $p,j$ for
the price and loss exponent in the [ordered certificate](../comparison/OrderedCharge.md).
Put
$$
 z=D/b,\qquad V(k)=\frac{1-z^k}{1-z^b},\qquad
 q=\max(0,L+4-d),\qquad u=\max(0,L+2+j-p).
$$
Here $V(k)$ is the normalized mass of the first $k$ leading-digit
cells. The [row tests](../../lean/Classification/General/PreMeshNumeric.lean)
verify $q<b$ and
$$
                    V(1)+z^{j-u}V(q)<z^j.                         \tag{1}
$$
This uses exact integer powers. The same test works for all prices
$a\le L+2$. In fact $a+j\le p+u$. Applying the
[two-exponent inequality](../../lean/Classification/General/PreMeshCharge.lean)
to the ordered potential gives a cost of at most $z^{j-u}$ times
the actual clock mass, even when $a>p$.

Let $h\ge1$ and start at a nonnegative clock with height $x_0$
satisfying $x_0+9b\le b^h$. The initial potential uses at most the
first leading-digit cell of the row coordinate, since the certificate
shift is at most nine. A hit of $b^{h+1}$ costs at least $z^j$ of the
total row mass after the allowance for carries. Thus (1) precludes
a hit by $qb^{h-1}$. The [formal inequality](../../lean/Classification/General/PreMeshBudget.lean)
uses the first hit, so an overshoot needs no separate bound.

## 2. Descending to a short witness

After that cut remove $qb^{h-1}$ in time and $b^{h+1}$ in space.
The remaining price on the excess is at most $a+1-q\le d-1$.
The [floor estimate](../../lean/Classification/General/PreFloorBound.lean)
uses the small-entry and linear bounds of the same peak certificate.
For $h\ge16$ it bounds the excess by $b^{\lfloor(h-2)/2\rfloor}$.
On the last that many steps the complementary clock sum forces
a strict decrease above the crossing allowance. At the deadline
the excess is at most $D(h+1)+a$ for the nonnegative prices used here.

For $h\ge17$, partition the parent into $b$ clocks of length $b^{h-1}$
and corresponding spatial cells of length $b^h$. The
[cell induction](../../lean/Classification/General/PreFloorGrid.lean)
places the first hit strictly inside the last clock cell or at its
right endpoint. Projecting the last positive excess lowers the order
by one and preserves the lead and overshoot. The
[iteration](../../lean/Classification/General/PreFloorDescend.lean)
applies down to a parent with time $b^{24}$ and target $b^{25}$.
The entry allowance needed for the first projection is met at
arbitrarily high orders by a hit on the fixed record list.

Write $\ell$ for the period and $G$ for the group count. The shift
by $b^{23}$ generates the entire group of phases since
$\gcd(\ell,b^{23})=G$. The [suffix choice](../../lean/Classification/General/PreMeshRotation.lean)
therefore allows every prescribed parameter by retaining $s$ terminal
children with $1\le s\le\ell/G$. The same finite check verifies
$2\ell/G+2\le b$. The resulting [word](../../lean/Classification/General/PreMeshWord.lean)
starts at height at most $24D+a$, reaches $s b^{24}$ on its last
cell and does so by clock $s b^{23}$. The word is obtained by existence
and projection. Its entries are never enumerated.

## 3. The two tables

A first-price failure is already accounted for if every required
preceding phase admits arbitrarily high zero-lead hits. Otherwise the
[first table](../../lean/Classification/General/PreMiss.lean) contains
one record per tag, at least one hit, and at least one record other
than a zero-lead hit. The price is at most $L+2$.

The [tracking argument](../../lean/Classification/General/PreTrack.lean)
uses the short witnesses to obtain a bounded deficit on a miss at
the next price. With a price increase $1\le r\le b$ the allowed
tracking gap is $b^2+r-1$. The signed lower estimate and the
[upper estimate](../../lean/Classification/General/PreFourth.lean)
give a [second table](../../lean/Classification/General/PreNext.lean)
at price $a+1$ unless that price supplies the required zero leads.
For two signed launches of the same phase on this table,
the two states coincide by the first common record time.

The fast comparison in
[PreSecond](../../lean/Classification/General/PreSecond.lean) asks for
the passage property in the presence of both single-valued tables.
This is distinct from existence of either table. The
[combined reduction](../../lean/Classification/Native/PreHold.lean)
now uses the [final-image theorem](../../lean/Classification/General/PreOuter.lean). The unit launch condition is supplied by the [image theorem](LeanImageNet.md).
[The six-word extraction](LeanThrough256.md) supplies the affine family
used in [LeanPreHold](LeanPreHold.md).

## Reaching the outer window

For the affine family, set $T=b^k$ and $P=bT$. From a
clock-one or clock-two input between $3T$ and $4T$, the path reaches
$P$ by $(b-1)T/b+1$. The [proof](../../lean/Classification/General/PreFamilySource.lean)
starts at the strictly positive cut $T/b$. Retention up to that
cut puts the trajectory at height at least $2T$.

On the segment beginning at $jT/b$ subtract $(j+1)T$ in space.
The two removed prefixes differ in digit sum by one. Up to the next
target the resulting signed comparison has price $g+1$, on either
side of zero. A first hit leaves an admissible initial height at
the next cut by the reverse bound. A miss leaves a bounded deficit
by the fixed mesh theorem. At the final cut one more update covers
that deficit by complementation. This proves
[the segment iteration](../../lean/Classification/General/PreFamilyReach.lean)
without prescribing an artificial initial state at clock zero.

For any fixed $K>0$, [the tail bound](../../lean/Classification/General/PreFamilySupply.lean)
now confines $x(t)-P$ between $-D(k+1)-\lfloor D(k+1)/K\rfloor$ and
a linear function of $k$ throughout the last $T/b-1$ inputs, with
$D=b-1$. If $x(T)+1+u=P$, the [last update](../../lean/Classification/General/PreFamilyCut.lean)
gives
$$
 x(T+1)-P=Dk-A,\qquad A=u+s_b(u)+2-D-g.
$$
Its residue is determined by the final phase. It suffices to make
$u$ constant over the [specified interval of orders](../../lean/Classification/General/PreFamilyInterval.lean).
The tail bound alone does not prove this constancy.

## Four words with a common terminal phase

Put $M=b^{h+1}$, $Q=b^h$, $Y=(b-d)M$ and
$J=Dh+(b-d)+Y-Q$. In the range $J\le Dk\le J+5V$ define
$L=Dh+(b-d)+Y-Dk$. At the last four complete words of length $M$
read $w=Y+x-P$. The [entry bound](../../lean/Classification/General/PreFamilyRead.lean)
and the [exact transfer](../../lean/Classification/General/PreFamilyWords.lean)
give ordinary updates at prices $g+d+j$ for $j=3,2,1,0$ when $w<Y$.
For $w\ge Y$ the update uses $w-Y$ and adds $L$.
The clock runs from zero in each word.

The formal [series](../../lean/Classification/General/PreFamilySeries.lean)
retains $L/2\le w\le Y+2D(h+1)$ at every time, including every
reset output. It has $4b(Q-L)\le Q$, $L\le Q$, and
$L\equiv 2(b-d)\pmod D$. The terminal phase is fixed.
[The reduction](../../lean/Classification/General/PreFamilyCommon.lean)
needs choices of $h,d$ for which all such series end at a common
$W=Q+O_b(h)$ for one prescribed terminal phase. The constant in the
error is chosen before $V$. In particular the final deficit is then
$Y-1-W$. This yields the affine family without any assumption about
the time of the first stable mark.

## Separating the last reset from the signed comparison

A [late final reset](../../lean/Classification/General/PreWrapReset.lean)
means a hit of $Y$ between $(p+d+2)Q$ and $(b-1)Q+1$, inclusive,
with no later hit in the last word. Here $p=\lfloor 14b/25\rfloor$. The [kernel comparison](../../lean/Classification/General/PreWrapPrice.lean) uses the largest low representative plus two on a failing group.
The next value differs from $L$ by $O_b(h)$.
For an excess over $Q$, removal of $(p+d+2)Q$ in time and $Q$ in
space gives a coefficient below the floor. This proves the
[linear upper bound](../../lean/Classification/General/PreWrapPeak.lean).

At the later of the reset output and $(b-1)Q$ the state is within
$Q/(2b)$ of $Q$ from below. Removing $(b-1)Q$ in time and $(b-1)Q/b$
in space leaves price $g+d$. The [matched cuts](../../lean/Classification/General/PreWrapApproach.lean)
from the first positive subcell now use $g+d+1$. They force a return
to $Q$ with at least a full subcell to spare. The reverse bound keeps
the deficit at most $Dh+\lfloor h/1000\rfloor$ thereafter.

The [final signed comparison](../../lean/Classification/General/PreWrapTrace.lean)
has clock length $Q/b$, price $g+d+1-2D$ and the same terminal
residue. Agreement for these comparisons implies agreement in the
four-word problem. The [selection](../../lean/Classification/General/PreWrapAgreement.lean)
requires both the late final reset and the signed agreement for the
same height and digit. For every fixed $B$ and large $n$ the chosen
height must satisfy $n+3\le h$ and $B(h+1)\le b^n$.

## A common timing test

For $z=(12b-1)/(12b)$ or $z=(b-5)/b$, write
$B(i)=\sum_{j<i}z^j$. If an ordinary portion at price $g+q$ starts at
height at most $xM$ between clocks $uQ$ and $vQ$, the inequality
$$
 B(v)-B(u)<z^q\big(B(y)-B(x)\big)
$$
excludes attainment of $yM$ by $vQ$ at all sufficiently large heights,
for $0\le x<y\le b$ and $0\le u<v\le b$. The
[exact test](../../lean/Classification/General/PreWrapRate.lean) works
with integer numerators after shifting the spatial prefix by $b-y$.
Its proof uses the [two-digit comparison](../../lean/Classification/General/PreLongGrid.lean)
also used in the long reset words.

One [common threshold](../../lean/Classification/General/PreWrapUniform.lean)
works for both weights and all the leading digits when $q\le b$.
Decreasing $q$ preserves the test. If only a duration of at most $tQ$
is specified, the [duration bound](../../lean/Classification/General/PreWrapDuration.lean)
uses the interval from zero through $(t+1)Q$.

## Cost of a failed outer digit

Use $M=b^{h+1}$ and $Q=b^h$. The
[outer tests](../../lean/Classification/General/PreWrapPair.lean) are
strict inequalities at the two existing weights. Assume these tests
for one digit $d$, and the two comparison tables. If the four words
fail the late-reset conclusion, each of the first two has a single
hit. At index $q=d+3,d+2$ respectively its clock lies in
$[(q-1)Q,qQ)$. The argument includes initial hits and hits on the
last output of a word.

For a high starting point we remove a spatial prefix, obtaining a
raised coefficient $A$ with $3D+16<4A$ and $A\le2D$. The
[strict passage lemma](../../lean/Classification/General/PreWrapStrict.lean)
uses six disjoint phase gains in the last digit block. It applies to
a simple target $jM$ for every $1\le j<b$. For an early reset, matching
the prefixes at the next price forces a second hit or a high input
in the following word. For a late reset the first-price terminal
alternative applies to the remaining portion.

A [failed digit](../../lean/Classification/General/PreWrapWitness.lean)
therefore supplies a next-price portion ending at clock $(b-d-2)Q$.
Its endpoint is the initial value of the second word. Once the
[mark and remaining duration](../../lean/Classification/General/PreWrapCharge.lean)
are fixed, two different digits would give initial values differing
by exactly the difference of the two targets. The digit identity
would then force identical hit clocks. The half-open intervals above
are disjoint. This proves uniqueness of the digit for that pair.
The separate [counting and price tests](LeanRecordCounts.md) apply this
result to the actual rows.

[Counting large records](LeanRecordCounts.md) gives the order-by-order
bound used to count the failures.
