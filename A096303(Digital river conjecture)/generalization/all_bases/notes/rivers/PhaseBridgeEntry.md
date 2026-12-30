# Which entries suffice for the finite passage construction?

Use the symbols of [FiniteBridge](FiniteBridge.md), in particular $P=b^h$, $H=Dh$ and the outer cut $Y$. Its preceding block has effective drift $d_-=P-H-A$. We give conditions under which the unbounded part of the unit-clock problem reduces to bringing the orbits into two ranges of offsets in that block. The terminal step uses **every** admissible first-passage pair in a fixed rectangle. Computing the occurring pairs or proving uniqueness for each phase is unnecessary.

## 1. Comparison assumptions

Let $\mathcal P$ be a nonempty subset of $-\mathcal R$ preserved by multiplication by $2^{b^r}$ for every sufficiently large $r$. In local comparisons use
$$
 x'=F(x)+A-s(i),\qquad
 p=2^{-i}(x-i+A-1)\bmod m\in\mathcal P . \tag{1}
$$
Suppose $A$ is the upper threshold for this set in [GrowthEquivalence](../comparison/GrowthEquivalence.md) with modulus $m$ and stride one. Assume the **exit hypothesis** of [RepeatedPassages](../common/RepeatedPassages.md) on this set at $A$. In detail, entries at clock zero or one hit $P$ by clock $P$ or exit below zero by a fixed clock $I-1$. Entries at any clock $0,\ldots,I$, $I\ge2$, of height at least a fixed $R$ and below $P$ hit $P$ by clock $P$ with no previous loss. These statements are required for all sufficiently large $h$.

Use also the following two properties, which follow from the preceding assumptions for all sufficiently large radices by Section 3.

1. The fastest critical speed for the ordered upper comparison on the **stable lifts** modulo $D$ of $\mathcal P$ is one.
2. First hits by clock $P$ from any fixed polynomial floor in $h$ cannot have clock exactly $P$, for sufficiently large $h$.

We use a floor here to allow arbitrary starting clocks with a nonnegative input at most the floor. A hit is the first output at least $P$ with no previous negative output. For the second property only entries with enough remaining time for the exclusion in Section 2 are needed.

**Bounded table.** There are constants $T,W$ such that every hit by clock $P$ from the polynomial floor has the form
$$
 x_{P-\tau}=P+w,\qquad 1\le\tau\le T,\quad 0\le w\le W .
$$
Here and below the polynomial is fixed in advance. In fact the upper threshold on the stable lifts equals $A$. Projection modulo $m$ gives the lower bound $A$ on this threshold. Conversely choose any phase in $\mathcal P$, its unique lift divisible by $2^\alpha$ modulo $D$, and a fixed $x_0\ge R$ in the corresponding residue for (1) at clock zero. The exit assumption makes its exact path reach arbitrarily high targets at coefficient $A$. Its ordered phases modulo $D$ are the lifted ones throughout. This proves the reverse bound.

An exact path entering with only a condition modulo $m$ follows the stable lifted order after at most $\alpha$ steps, since $x-i+A-1$ doubles modulo $D$. No hit is possible during these first steps from a polynomial floor for large $h$, by the one-step upper gain $H+|A|$ below $P$. The enlarged entry is still polynomial. The stable phase set has the required translation invariance by uniqueness of the lifts. [CriticalPassages, Section 1](../comparison/CriticalPassages.md) at speed one now bounds $\tau,w$ uniformly. Property 2 removes the value $\tau=0$.

## 2. A short exclusion of a hit at the deadline

For $A\le0$ the final step from below $P$ gives at most $P-1+A$. For $A=1$ equality at $P$ is necessary, and the residue in (1) at that output is zero. This excludes a deadline hit on a nonzero label.

For $A\ge2$ let $r$ be the least positive integer with $2^r>2A-2$. A sufficient condition for Property 2 is
$$
 2A+2r\le b+2 . \tag{2}
$$
Indeed a first hit $P+w$ at clock $P$ would have $0\le w\le A-1$. On the last $r$ updates put $z_u=P-1-x_{P-u}$, so $z_0=-1-w$ and $z_u\ge0$ for $u>0$. The updates exist for large $h$ since a polynomial floor plus $r(H+|A|)$ is below $P$. Complementation gives
$$
 F(z_u)=z_{u-1}+A+s(u-1) \qquad(1\le u\le r). \tag{3}
$$
Inductively $z_{u-1}\le u+A-3$, starting with $z_0\le-1$. Thus the right side is at most $2u+2A-4<b+1$. As $F(z)\ge b+1$ for $z\ge b$, we have $z_u<b$. Also $u-1<b$ by (2). Therefore $2z_u=z_{u-1}+A+u-1$, giving
$$
 z_u=u+A-2-\frac{A-1+w}{2^u}.
$$
This gives the inductive bound and at $u=r$ contradicts integrality. The exclusion needs no phase test for $A\ge2$. Outside (2), failure of all finite inverse branches of (3) at any one fixed depth also suffices.

The distinction matters for the construction. A deadline hit is the point $Y-1-w$. Its next step lands at $Y+P+H-1-A-F(w)$, a whole row beyond the small offsets used in FiniteBridge. A lead of **one** is covered there with no extra condition.

## 3. Why both properties hold in sufficiently large bases

For any sufficiently large $b$ take the doubling cycle of the stable lifts of $-\mathcal R$ modulo $D$ and its rotation measure $\mu$. In the notation of [PhaseSpeed](../comparison/PhaseSpeed.md) put
$$
 H_\mu=\tfrac12\mathbb E_\mu\|\alpha'\|
$$
where $\alpha'$ is the residue divided by $D$ and the norm is distance to an integer. In particular $H_\mu\le1/4$.

The proof of Section 4 there uses a coefficient $1-\delta_0$ satisfying $\delta_0/b\ge-1.001 H_\mu$ at which a fixed admissible exact input reaches all large $P$ by clock $P$. This assertion holds for **each starting rotation** by [AllDepthThreshold, Section 1](../comparison/AllDepthThreshold.md) and [FasterMargin](../comparison/FasterMargin.md). Choose a rotation in the lifted set and a nonnegative initial count large enough for the starting input to be nonnegative. The path projects to the required phase of (1) at that coefficient, so
$$
 A\le1-\delta_0\le1+1.001 b H_\mu .
$$
This reasoning uses the available path at a specified coefficient. The critical coefficient of a proper subset need not equal that for the whole cycle. The displayed bound implies (2) eventually whenever $A\ge2$.

Apply the **crossing bound** of PhaseSpeed to the ordered stable upper comparison at $A$, since $(1-A)/b\ge-1.001 H_\mu$. It forbids reaching $bP-o(P)$ from $o(P)$ in $P$ steps, uniformly in the rotation. The fastest critical speed on the lifted subset is attained as a line and is an integral power of $b$ by [GrowthEquivalence](../comparison/GrowthEquivalence.md), so it is at most one. The exact exits from one fixed lifted input in Section 1 ensure speed at least one. This proves Property 1. The asymptotic results used here do not give a practical lower cutoff on $b$.

## 4. A sufficient condition on physical entrances

For simplicity take $\mathcal P=-\mathcal R$ in Section 1. For any fixed integer $a\ge1$ use the following two ranges of offsets $z$ on first entering the last block $[Y-P^2,Y)$,
$$
 [0,2H]\quad\text{and}\quad[P-h^a,\ P+H+o(h)]. \tag{4}
$$
The error in this condition is uniform over the starts in question. Alternatively the upper endpoint may be $P+H+C$ for a fixed $C$.

**Proposition.** For arbitrarily large choices of $h,Y$ in FiniteBridge, every pair of starts on $\mathcal R$ arriving in (4) meets under $T_e$. The same result holds on any prescribed arithmetic progression of heights. Thus it suffices for the conjectured single class to bring each prescribed finite collection of earlier orbits into (4) at a common such placement. For example, a uniform entry proof for all sufficiently large heights of one progression and the fixed last prefixes of FiniteBridge suffices.

**Proof.** On entering at offset $z$ write $z=P-1-x$ at clock zero. In general the local position is $(i+1)P-1-x$. At $x\ge0$ use (1) while $x<P$. If a tentative output is $P+w$ at clock $i+1$, the same physical point may be written at clock $i$ with depth $w$. This is a row repetition. On $x<0$ the next depth at $i+1$ is
$$
 x'=x+H+A-s(i+1)-s(-1-x).
$$
The phase in (1) is minus the current physical phase times $2^{-i}$. It remains on the prescribed negative cycle after a repetition.

For the second interval of (4), a nonnegative initial depth is already polynomially bounded. A negative depth has $-1-x\le H+o(h)$. At clock one its output is either nonnegative of order $O(h)$, or still negative of magnitude $o(h)$ and then $H-o(h)$ at clock two. Thus we can invoke the early exit assumption. If a short lower loss occurs from clock zero or one, the negative output has bounded magnitude at some clock at most $I-1$. Its next input is $H+O(1)$ at a clock at most $I$, hence forces the upper exit. In every case we have a hit by clock $P$ from a polynomial floor.

For the first interval of (4), before the first repetition use $z_i$ for the offset relative to $iP$, starting at $z_0=z$. Its rule is
$$
 z_{i+1}=F(z_i)+s(i)-H-A .
$$
The first negative output is a repetition with reset depth $-1-z_{i+1}$ at clock $i$. If still nonnegative, the outputs at the first two steps are at most $H+O(\log h)$ and $O(\log h)$ respectively. Hence a repetition occurs at index zero, one or two. Its depth is $O(h)$, and in the last case it is $H-O(\log h)$. The exit assumption applies at that index with the same treatment of a short loss. We obtain a further hit from a polynomial floor.

In both cases take the rectangle of Section 1 for a common polynomial large enough for these entries. Before the desired hit the comparisons use only inputs below clock $P$ and remain inside the physical block. Indeed the early exceptions have bounded clocks and polynomial depths, and on the final nonnegative portion the local position is at most $(i+1)P-1<P^2$. The hit has $\tau\ge1$ and bounded $w$, so is also inside the block. The physical point is one of those in (1) of FiniteBridge. Use the construction there for **all** pairs of this rectangle on the given label. Its choice is independent of which pairs actually occur and of the times of the incoming trajectories. This proves the proposition. $\square$

If $\mathcal P$ is smaller, the same proof works for those entrances whose phase in (1) is in $\mathcal P$ on the initial polynomial portion in the second range, or after the first repetition in the first range. Multiple sets with the same $A$ may be combined by taking the union of their rectangles.

## 5. The remaining entry issue

[RepeatedPassages](../common/RepeatedPassages.md) achieves small offsets at a selectable cut and then chooses a drift for equality at one common time per phase. Its bound by $P^\eta$ at that cut does not imply the first range $[0,2Dh]$ of (4). Also the cut must precede a block with the right effective drift and the right final carry for the construction above. A first-passage argument is still needed for arbitrary earlier orbits which do not yet have such entries. No bound on their number is inferred here.
