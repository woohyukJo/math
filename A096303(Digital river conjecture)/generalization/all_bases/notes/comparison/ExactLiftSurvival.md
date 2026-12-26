# Exact survivors at a critical coefficient and repeated passages

Let $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$,
$F(x)=x+s(x)$. Use unit clock and the exact rule
$$
 x(t+1)=F(x(t))+a-s(t),\qquad
 x(t)-t+a-1\equiv 2^t p\pmod M. \tag{1}
$$
Use $M=m$, or $M=D$ and the stable residues (multiples of $2^\alpha$).
The admissible set of phases $p$ is permuted by $2^{b^n}$ for all
sufficiently large $n$. Stop at a negative output. A survivor through a
clock $T$ has stayed nonnegative up to and including $T$.

We prove two results.

* At the first growing coefficient of the ordered **upper** comparison,
  all exact survivors from clocks and heights at most $H$ have just
  $(\log H)^{2+o(1)}$ or fewer distinct states at one common clock of
  order $H^5$. This is unconditional. We also obtain a deadline for
  passages of infinite exact survivors.
* The class bound of [RepeatedPassages](../common/RepeatedPassages.md)
  follows from a survival assumption at the upper coefficients. It
  requires no prescribed positive lower speed. The proof spreads phase
  changes over several physical blocks and counts only paths still
  outside the final invariant region.

Existence of the required exact survivors remains a hypothesis. Even a
translated repetition for the upper comparison need not be an exact path.

## 1. Few states of exact survivors

Fix an admissible phase set and take $a$ equal to its upper threshold
in [GrowthEquivalence](GrowthEquivalence.md). Put
$$
 r=\lceil\log_b H\rceil,\qquad T=b^{5r}.
$$
Allow every integer starting clock in $[0,H]$ and every initial state
in $[0,H]$ satisfying (1). As $H\to\infty$,
$$
 \#\{x(T):\text{survivors through }T\}\le r^{2+o(1)} . \tag{2}
$$
The estimate also bounds the number of distinct continuations after $T$
until a later stopping condition determined by the state and clock.

**Proof.** Write $X_n=x(b^n)$ for $r\le n\le 2r$. We first have, uniformly,
$$
 b^{n-O(\log n)}<X_n\le O(n b^n). \tag{3}
$$
For the upper bound, below $b^{2n}$ each gain is at most $2Dn+|a|$.
Starting at most at $H$, this precludes a first crossing of $b^{2n}$
through clock $b^n$ and gives the claimed bound.

For the lower bound put $k=n-\lceil\log_b n\rceil$. For large $r$ the
gap $n-k$ exceeds the required constant times
$\sqrt{(1+\log(k+2))\log(2+\log(k+2))}$ in
[GrowthEquivalence, (2)](GrowthEquivalence.md). If $X_n\le b^k-k^3$,
that estimate bounds the entire remaining path by
$b^k+O(k)\le 2b^{2r}$. In the last $b^{2r+1}$ inputs before $T$, the
clock cost is at least $D(3r-1)$ by complementation, whereas the state
cost is at most $D(2r+1)$. Every step decreases by at least one. There
are more such steps than the available height, a contradiction.

Let $U_0$ be the late-entry threshold of
[GrowthEquivalence, (3)](GrowthEquivalence.md). Define
$$
 I_k=Dk+|a|+2,\qquad
 G_k=\lceil 2 I_k(1+U_0(I_k))\rceil=k^{2+o(1)} .
$$
Choose a fixed lower cutoff $k_0$ with $G_k<b^k/2$ for $k\ge k_0$.
Let $k_n$ be the least $k\ge k_0$ with $X_n\le b^k-G_k$. Then
$k_n=n+O(\log n)$ by (3).

On $[b^n,b^{n+1})$ subtract $b^n$ from the clock. Its digit sum loses
one throughout. For $k=k_n$, a nonnegative excess over $b^k$ has upper
coefficient $a$ on this local clock by subadditivity. The translated
phase belongs to the same set. Every crossing from below enters the
excess at height at most $I_k$, and the gap $G_k$ delays all those
entries past $U_0(I_k)$. Hence the late bound gives
$$
 X_{n+1}\le b^k+O(k),\qquad k_{n+1}\le k_n+1.
$$
Whenever $k_{n+1}=k_n+1$, minimality gives the two-sided restriction
$$
 b^{k_n}-G_{k_n}<X_{n+1}\le b^{k_n}+O(k_n). \tag{4}
$$
There are at least $k_{2r}-k_r\ge r-O(\log r)$ such indices on each
path. Over all paths the total number of possible records
$(n,k_n,X_{n+1})$ in (4) is at most
$O(r\log r)\,r^{2+o(1)}$. Distinct terminal values cannot share a
record, by determinism of (1). Dividing by the number of records per
path proves (2). $\square$

Only the last counting step needs exact updates. The proof applies to a
subset of the specified starts, and the estimate is uniform in that
subset. No condition on the sign of a path after $T$ is used.

## 2. A deadline without a speed assumption

Keep the upper threshold $a$ and write
$$
 E(v)=\sqrt{(1+v)\log(2+v)},\qquad P=b^h .
$$
For a sufficiently large constant $C$ put
$$
 u=1+\lceil C E(\log(h+2))\rceil,\qquad Q=b^{u-1}=h^{o(1)} .
$$
Every infinite survivor of (1) starting before $QP$, below $P$, hits
at least $P$ by clock $QP$. Indeed failure gives
$x(QP)<P\le b^{h+1}-(h+1)^3$. Apply
[GrowthEquivalence, (2)](GrowthEquivalence.md) with exponents
$h+u-1$ and $h+1$. The resulting bounded tail cannot stay nonnegative,
since $s(t)$ is unbounded. The constants are uniform over any fixed
finite collection of phase sets with their respective upper thresholds.

Consequently the following condition on any one set is equivalent to
the same condition with 'survives forever' replaced by 'hits $P$ by
$QP$ with no prior loss for all sufficiently large $h$ with input below
$P$', with one uniform cutoff in $h$.

**Survival condition.** There are fixed integers $I\ge2$ and $R\ge0$
such that

* at every starting clock $0,\ldots,I$ each permitted input $\ge R$
  survives forever,
* at clocks $0,1$ each smaller permitted nonnegative input either
  survives forever or gives a negative output by clock $I-1$.

For the converse, any path ending at a finite negative exit has finite
peak before that exit. It cannot meet arbitrarily large targets.
The original exit condition in RepeatedPassages implies this survival
condition, since it gives the stronger deadline $P$. Here even a survivor
with $x(b^n)/b^n\to0$ would qualify.

## 3. Conditional class bound

Fix a nonzero physical doubling cycle $\mathcal R$ modulo $m$, of
length $l$. For $M=D$ lift it bijectively to the stable residues, and
use the same notation for the lift. Partition $-\mathcal R$ into
nonempty sets $\mathcal P_r$ indexed modulo $g$, with
$2\mathcal P_r=\mathcal P_{r+1}$ and $g\mid b^{s_0}$ for some $s_0$.
Let $a_r$ be the ordered upper threshold for $\mathcal P_r$ in (1).
Set
$$
 A=\max_r a_r,\qquad
 \mathcal M=\{r:a_r=A\},\qquad
 \mathcal S=-\bigcup_{r\in\mathcal M}\mathcal P_{r-1}.
$$

**Theorem.** Assume the survival condition of Section 2 on each
$\mathcal P_r$ at $a=a_r$. For every fixed integer $e\ge0$, the map
$X\mapsto F(X)+e$ has at most
$$
 |\mathcal S|=(l/g)|\mathcal M| \tag{5}
$$
meeting classes on the label $X+e\bmod m\in\mathcal R$. Meetings allow
different numbers of steps. In particular if $g=l$ and there is a
unique maximizing index the bound is one.

We give the details of the modified block argument. In particular, when
using a longer clock than $P$, one cannot assume that an inherited
offset just before a multiple of $QP$ is still $O(h)$.

### The signed coordinates

Use
$$
 d=P-Dh-A,\quad B_j=b^jP^2,\quad N_j=D b^jP,\quad
 j_0=\lceil10\log_b(h+2)\rceil,\quad J=\lfloor h^{1/3}\rfloor .
$$
In the local orbit at drift $d-1$, start anywhere in $[0,2P)$ on the
prescribed label at this drift. Let $x_j$ be the first offset at or
above $B_j$, $j_0\le j\le J$. As in
[RepeatedPassages, Sections 2–3](../common/RepeatedPassages.md),
$$
 0\le x_j\le P+Dh+Dj+O_b(1),\qquad x_j+d\bmod M\in\mathcal R .
$$
For $M=D$ the orbit has already taken at least $\alpha$ steps, so its
shifted residue is stable. The local drift between $B_j$ and $B_{j+1}$
is $d$ and the length is $N_jP$.

In this interval let $X$ denote the position relative to $B_j$. Start
at $i=0$, $w=P-1-x_j$ and keep
$$
 X=(i+1)P-1-w,\qquad
 2^i p\equiv w-i+A-1\equiv-(X+d)\pmod M, \tag{6}
$$
where the phase identity is a congruence and $p$ is stable if $M=D$.
For $w\ge0$ compute $W=F(w)+A-s(i)$. If $W\ge P$, use $w'=W-P$
and retain $i$ (a repetition). Otherwise use $w'=W$ and advance $i$
by one. For $w<0$ advance $i$ by one with
$$
 y=-1-w,\qquad y'=F(y)+s(i+1)-Dh-A,\qquad w'=-1-y'.
$$
Each repetition advances the phase index by one. Every ordinary advance
keeps the phase $p$ unchanged.

Write $\eta=1/32768$. Throughout each block, while $w<0$ we have
$0\le y\le P^\eta$. Indeed each such portion starts at $O_b(h)$,
including an initial $x_j\ge P$. Complement the clock $i+1$ below
$b^{h+j+1}$ and apply [AnyStride, (9)](AnyStride.md) at the reverse
coefficient $D(j+1)-A$. The logarithm of the resulting bound is
$O_b(1+j^2+(1+j+\log_b^*h)\log(2+h))=o(h)$ uniformly. This proves
the asserted chart range by first crossing. All resets in $w$ and all
sign changes have magnitude $O_b(h)$.

### A permanent range

Call an offset acceptable if $x_j\le P^\eta$ and
$x_j+d\bmod M\in\mathcal S$. Its **permanent range** additionally
requires $x_j\ge h^5$. Call a repetition late if $i\ge h^3$.
Every late repetition reaching a maximizing phase set places the next
offset in the permanent range.

In fact after this repetition, on each nonnegative portion of $w$ the
late-entry bound at $A$ applies with floor $O_b(h)$ on the full clock
$i$, using [FiniteBounds, Section 1](../common/FiniteBounds.md) or
GrowthEquivalence. Thus $w=O_b(h)$ on that side and no further
repetition occurs. The same conclusion holds after a sign change on
a maximizing set at $i\ge h^3$ if there are still at least $4h^5$
rows to go.

For clarity the last $4h^5$ input rows before $N_j$ allow no repetition,
even on other paths. Both $s(i)$ and $s(i+1)$ there, whenever the
arguments are strictly below $N_j$, exceed $Dh+|A|+1$ by complementation
and $j\ge j_0$. A nonnegative $w=O_b(h)$ becomes negative in $O_b(1)$
steps and all $y\ge0$ then gain at least one per step. Thus in the
case just described the exit is at $i=N_j-1$ with $h^5\le y\le P^\eta$.
Equation (6), $g\mid N_j$ and $M\mid N_jP$ give the index one below
the maximizing index for $-(x_{j+1}+d)$. This proves the permanent
range assertion.

If $x_j\le P^\eta$ there is a first repetition before $i=P^{2\eta}$.
Until this repetition $z=P-1-w$ starts at $x_j$ and obeys
$$
 z'=F(z)+s(i)-Dh-A .
$$
It decreases by at least $Dh/2$ while nonnegative on this time range.
Its first negative output is the repetition. This repetition is late
if $x_j\ge h^5$, since all one-step decreases are $O_b(h)$.
Consequently the permanent range is invariant. If $x_j>P^\eta$ every
repetition is late, using the initial distance to $P$ in $w$, or the
$O_b(h)$ height after a first sign change. After any first repetition
the $O_b(h)$ reset likewise makes every subsequent repetition late.

### Forcing one advance in a block

Write $r_0$ for the index of $-(x_j+d)$ and use the index
$$
 r=r_0+{\bf1}_{x_j\le P^\eta}\pmod g . \tag{7}
$$
This counts the first repetition in advance when one was guaranteed
above. We call the remaining repetitions in this block additional
repetitions. All of them are late.

Suppose first that $r\notin\mathcal M$. We show there must be an
additional repetition. Work up to the first such event. Put
$d_r=A-a_r\ge1$ and choose a fixed $K\ge0$ with $s(K)=d_r-1$.
Use the common $u,Q$ of Section 2, and the consecutive intervals
$$
 k_v=K b^u+b^v,\qquad
 k_vP\le i<k_{v+1}P,\qquad 0\le v<u .
$$
Their combined endpoint is $(K+1)b^uP<N_j-4h^5$ for large $h$.
The repetition counted in (7), if any, has already occurred at the
start of these intervals. For $0\le t<D b^vP$,
$$
 s(k_vP+t)=d_r+s(t).
$$
Indeed the digit one in place $h+v$ can take the additional digits
$0,\ldots,D-1$ there without a carry. Thus the nonnegative rule in
local time $t$ has coefficient exactly $a_r$, with phase
$2^{k_vP}p\in\mathcal P_r$.

At the very first interval, if $w<0$ then
$$
 y\le Dh+o(h). \tag{8}
$$
To prove this use the preceding $P$ rows, with prefix $k_0-1=K b^u$
of fixed weight $d_r-1$. For $n=i+1$ in their interior the equation
on $y\ge0$ has the form
$$
 y'=F(y)+d_r-1-A-s(k_0P-1-n).
$$
During the first $\lfloor P^{1/2}\rfloor$ rows of this interval even
an inherited $y\le P^\eta$ must leave this side, since
$s(n)\le d_r-1+Dh/2+O_b(1)$ and $s(y)\le D\eta h+O_b(1)$.
The same argument starts at $n=1$ if $K=0$. Every fresh entrance on
this interval has $y\le Dh+O_b(1)$ by the bound on $s(i)$ at the
crossing step. Now [AnyStride, (2)](AnyStride.md) gives (8), with a
possible last step at $n=k_0P$ included separately. Its prefix weight
is fixed too.

At the start of an interval, a nonnegative $w$ uses the survival
condition at clock zero. A permitted short negative output gives
$y=O_b(1)$ and a new $w=Dh+O_b(1)$ one step later within the large-input
test. If the initial $w$ of the first interval is negative, (8) gives
either a nonnegative $w$ at clock one or a remaining $y=o(h)$ there,
followed by $w=Dh-o(h)$ at clock two. The possible short loss at
clock one is treated in the same way. These claims use the bounded
costs of the fixed early clocks. Thus unless a repetition has occurred,
each interval ends in a nonnegative $w$ by survival, ready for the
next interval. On the last interval the length $DQP$ exceeds the
deadline in Section 2. A repetition is forced.

If $r\in\mathcal M$ and $x_j>P^\eta$, no repetition was counted in
(7). Start directly at $i=0$, where a negative $w$ has
$y\le Dh+o(h)$ by the entrance bound. The same argument with the full
clock at coefficient $A$ forces a late repetition by $QP$. For
$h^5\le x_j\le P^\eta$ and $r\in\mathcal M$ we already have the
permanent range.

### Accounting for the next cut

Let $r'$ be the phase index after the repetitions of this block. There
are exactly two types of first exit.

* At $i=N_j-1$ we have $w<0$ and $x_{j+1}=y\le P^\eta$. By (6)
  the new raw index is $r'-1$. Formula (7) for the next block restores
  it to $r'$.
* At $i=N_j$ the raw index is $r'$. Here $x_{j+1}\ge h^5$.
  Indeed if $w<0$ at the exit, $x_{j+1}\ge P$. Otherwise $w$ was
  nonnegative on the last $2h^5$ inputs, since any negative $w$ in
  that range would have persisted through $i=N_j-1$. Then
  $z=P-1-w$ gained at least one on each of those inputs. Thus if
  (7) advances the index further, this is a late repetition in the
  next block.

Earlier exit is impossible by $y\le P^\eta<P$. In particular an
advance to a maximizing set during the additional repetitions forces
the permanent range at the next cut. An advance to it at the second
type of exit places the next offset itself in the permanent range.
From a nonmaximizing index in (7), at least one advance is forced per
block until such a set is reached, with no intervening backward move
in the normalized indices. From a maximizing index and $x_j>P^\eta$
the first late advance is forced as well. Thus an unacceptable offset,
or any offset at least $h^5$, reaches the permanent range within at
most $g+2$ further blocks whenever these blocks are available. A path
can be unacceptable at no more than $g+2$ cuts in $[j_0,J]$, counting
also a possible final truncated run.

### Counting the paths still to follow

At $j=j_0$ it remains only to treat acceptable $x_j<h^5$. Their first
repetition is by $i\le h^5+1$ from the decreasing estimate in $z$ and
reaches a maximizing set. If late, it gives the permanent range.
If a second repetition occurs, all repetitions from the second onwards
are late. Either they reach a maximizing set and give the permanent
range, or the accounting at the next cut gives a nonmaximizing index
or the permanent range there. These paths therefore reach the permanent
range within $g+3$ blocks.

Suppose the first repetition is early and there is no second one in
this block. Take $H=h^8$, $T=b^{5\lceil\log_b H\rceil}$. A sign
change between $h^3$ and $T$ again gives the permanent range by the
late-entry argument. Otherwise $w\ge0$ throughout $[2h^5,T]$. Indeed
an earlier negative $w$ could not persist on these polynomial clocks,
where $y\le P^\eta$ decreases by at least $Dh/2$ while nonnegative
and every fresh $y$ starts at $O_b(h)$. After the early reset all
gains in $w$ are $O_b(h)$, so $w(2h^5)\le H$. The remaining path
through $T$ is an exact survivor on a maximizing set at its upper
threshold. By (2) there are at most $(\log h)^{2+o(1)}$ states there,
also after summing over the fixed number of sets.

Each such state fixes the local physical position by (6) and determines
every subsequent first exit under the single drift $d-1$. Past the
first $g+3$ blocks all paths outside this list are already in the
permanent range. The list excludes at most
$(g+2)(\log h)^{2+o(1)}$ choices for the last cut $j$, less than the
available $J-j_0-g-3$ for large $h$. Choose a cut where every path is
acceptable.

### Realizing the class bound

As in [RepeatedPassages, Section 6](../common/RepeatedPassages.md),
use [PowerDrift](../rivers/PowerDrift.md) with size $\lceil P/3\rceil$
to choose $P/3\le d_*<3P/4$ congruent to $d$ modulo $D$ that merges
all offsets up to $P^\eta$ of the same residue modulo $m$ in one
common number of steps. For a repunit $U$ of length $d_*-e$, put
$$
 \tau=(d-d_*)/D,\qquad Y=(U b^\tau-1)B_j,\qquad Z=Y+B_j .
$$
The drift is $d-1$ on $[Y,Z)$ in coordinates from $Y$ and $d_*$
on $[Z,Z+b^\tau B_j)$ in coordinates from $Z$. These identities
follow from the two prefix weights. The latter interval contains all
the merging steps since $\tau\gg P$. The preceding block of width
$B_j$ has drift $d-2$ and the total digit length up to $Z$ is $O_b(P)$.
Thus any fixed finite family of older starts enters that preceding
block for large $h$, and their first offsets at $Y$ are below
$d-2+D(2h+j)<2P$. They were all included in the local construction.
At $Z$ the shifted residues are in $\mathcal S$ and its stable elements
are distinct modulo $m$. Hence this family occupies at most
$|\mathcal S|$ meeting classes. Applying the argument to any proposed
$|\mathcal S|+1$ disjoint orbits proves (5). $\square$

The [integer checks](verify_exact_lift_survival.py) compare the signed
coordinates with direct iteration, test both types of cut and check the
chained intervals used for one phase advance. These are finite identity
checks. They neither assume that a sample coefficient is critical nor
certify the survival condition.
