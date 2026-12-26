# Reusing exact clock intervals in first-passage tests

Let $b\ge3$, $D=b-1$, $s=s_b$, $L=b^h$ and use the unit-clock rule
$$
 x(t+1)=x(t)+s(x(t))+a-s(t). \tag{1}
$$
Stop at the first output $x<0$ or $x\ge L$, or at the deadline $B$,
counting an exit on that last output as an exit. The initial clock and
height are integers $0\le t_0\le B$, $0\le x_0<L$. The coefficient is
fixed. All complexity estimates are at a fixed radix.

There are two computations, with different outputs.

1. For $1\le B=O_b(L)$, one can classify all $L$ inputs at clock zero,
   including the exit time and output of each, in
   $L\,\operatorname{poly}(h)$ bit operations. For $N\le L$ specified
   starts the cost is at most $\sqrt{NL}\,\operatorname{poly}(h)$.
   Here $\operatorname{poly}(h)$ denotes a fixed polynomial bound in
   $h$. No growth, phase or criticality hypothesis is required.
2. At a certified ordered upper threshold and its fastest speed, the
   entire set of exact triples $\mathcal T_h$ in
   [CriticalPassages](CriticalPassages.md) can be computed in
   $\operatorname{poly}(h)$ bit operations. This second algorithm can
   reject some unsuccessful starts before learning whether they go
   negative or survive to the deadline.

The [Python implementation and tests](verify_exact_lift_algorithm.py)
use integer arithmetic. The first computation applies in particular
to $a=a_0+1$ and $B=bL$ without a certificate for either coefficient.
The second needs the upper parameters only once for a given phase set.
Neither computation turns agreement of two finite tests into proof of
an all-depth exit statement.

## 1. Exact words at any coefficient

Let
$$
 I=D\max(h,\lceil\log_b B\rceil)+|a|+1,\qquad
 R=b^{\lceil\log_b(2I+1)\rceil}.
$$
Each individual displacement up to and including the stopping step
has absolute value at most $I=O(h)$. For an aligned interval of
$S=b^k\le L$ steps write the starting clock and state as
$$
 t=iS,\qquad x=yS+z,\qquad 0\le z<S.
$$
The answer for this interval consists of the type of stopping event,
the elapsed time and the displacement from $x$. If the interval ends
without exit we keep the same two integers for the whole interval.

For each input at local time $u<S$ write the current state as
$(y+\delta)S+w$ with $0\le w<S$. We have $|\delta|\le I$, including
on the final output, by the total displacement bound $IS$. The exact
increment at this input is
$$
 s(w)+a-s(u)+s(y+\delta)-s(i). \tag{2}
$$
The following data determine the answer.

* Keep $S,z$ and the case of the following split.
* If $y<I$ or $y+I\ge L/S$, keep $y,s(i)$. These also give the
  stopping boundaries in relative coordinates.
* Otherwise put $y-I=qR+r$ with $0\le r<R$. Keep
  $r,s(q)-s(i),s(q+1)-s(i)$. In this case no exit can occur. For
  $|\delta|\le I$, the low part $r+I+\delta$ is in $[0,2R)$, so (2)
  uses only the indicated two high digit sums after subtracting $s(i)$.

To justify reuse, compare any two intervals with identical stored
data. Inductively the local time and displacements are equal, hence
so are $\delta,w$ and the next increment by (2). Boundary tests agree.
No information about the individual steps is needed after storing the
answer. In particular, a downward step through several cells causes
no difficulty.

On a first visit to data of length $S>1$, evaluate $b$ consecutive
children of length $S/b$, stopping at the first exit. Store the answer
under the parent's data. Use the actual incoming clock and state to
form each child's data. On a later visit, just translate the stored
elapsed time and displacement. At length one apply (1) directly. Any
integer interval $[t_0,B)$ splits into $O_b(1+h)$ aligned intervals
of length at most $L$, by using the largest aligned power that fits
at each successive cut.

### Size

For $S=L/b^j$ the prefix integers $y,i$ are at most $O_b(b^j)$.
There are $S$ low inputs $z$. At most $2I$ choices of $y$ are close
to an edge, and each allows $O_b(j+1)$ digit costs $s(i)$. The other
case uses at most $R=O_b(h)$ low remainders and two differences of
size $O_b(j+1)$. A second bound follows by simply counting $y,s(i)$.
The number of distinct entries at this length is thus at most
$$
 C_b S\min\{b^j(j+1),\ h(j+1)^2\}. \tag{3}
$$
Constants here may also depend on $a$ and the fixed bound for $B/L$.
For a batch of $N$ starts there are at most $O_b(Nb^j)$ visited
intervals of this length before any reuse, by disjointness on each
path. Taking the minimum with the second bound in (3) gives at most
$O_b(\sqrt{NL}\,h^{3/2})$ distinct entries at each length, proving
the stated batch estimate after summation. Splitting the original
intervals costs only $O_b(N(1+h))$ additional calls.

For all inputs the sum of (3) is actually
$O_b(L(1+\log h)^2)$. Use its first bound through
$j=\lceil\log_b h\rceil$ and its second bound in the geometric tail.
Each new entry causes at most $b$ child calls. All arithmetic uses
$O_b(h)$-bit integers and a dictionary of exact keys can be implemented
by a binary tree of key bits in polynomial time per operation.
These bounds concern the number of entries and bit complexity, without
requiring constant-time arithmetic or assuming that hash values are unique.

For a prescribed set of permitted stable phases at clock zero, filter
the starting integers by $x_0+a-1\bmod D$. The same calculation then
counts every failure, separating negative exits from arrivals still
below target at the deadline. The corresponding Python call is
`ExactWords(b, a, h, b**(h+1)).census(phases=phases)`.

## 2. A polynomial strip for critical hits

Use $M=m$ (the odd part of $D$) or $M=D$ with stable residues. Fix a
phase set $\mathcal P$ permuted by $2^{b^{s_0}}$ for some $s_0\ge1$.
The ordered comparison requires
$$
 x(t)-t+a-1\equiv 2^t p\pmod M,\qquad p\in\mathcal P .
$$
Now $a$ is the upper threshold of
[GrowthEquivalence](GrowthEquivalence.md) and $V=b^v$ its fastest
upper speed from [CertifiedSpeed](CertifiedSpeed.md). In particular
a successful bounded-test depth $r_0\ge s_0$ is available for all
coefficients below $a$. Use the certificate in
[FiniteBounds, Section 1](../common/FiniteBounds.md), with the same
allowed translations in the stable version modulo $D$.

Take $B=b^{h-v}$, $H=h^{12}$ and $H<L$. A fixed polynomial floor
$H=H(h)<L$ works too. For every permitted initial clock in $[0,B]$
and state $0\le x_0\le H$ we want the exact hits by clock $B$ without
previous loss. On a hit at time $t_*$ keep the triple
$$
 \left(2^{B-t_0}(x_0-t_0+a-1)\bmod M,\ B-t_*,\ x(t_*)-L\right). \tag{4}
$$
The phase is evaluated at the deadline. We first give an explicit
test to discard paths that cannot hit.

Put
$$
 I_0=Dh+|a|+2,\quad d=\max(r_0,\lceil\log_b I_0\rceil),\quad
 J=b^{13d},\quad Z=2b^{6d},\quad G=I_0(J+1).
$$
Let $W=b^k$ be the least power satisfying $W>H+G+Z$ and $k-v\ge s_0$.
For fixed certificates this is $O_b(1+H+h^{14})$. If $W>L$, take
the trivial strip of radius $2L$ instead. Otherwise $S=W/V$ divides
$B$ and we claim that every input before a successful hit satisfies
$$
 x(t)\ge Vt-2W . \tag{5}
$$

To prove this, in the clock interval $[iS,(i+1)S)$ use the position
pivot $iW$. A failure of (5) gives a gap greater than $W$ below this
pivot. Even a gap greater than $G$ will suffice. Before a hit every
gain is at most $I_0$. Thus a later entry from below into the
nonnegative excess over $iW$ has height at most $I_0$ and occurs
past clock $J$ on the local clock. The prefix sums agree and the
nonnegative excess obeys the ordered upper rule at $a$ by subadditivity.
The phase has undergone an allowed rotation. FiniteBounds gives
peak at most $Z$ on each such portion. This applies through a
putative hit step as well. Hence the entire remainder of this interval
stays below $(i+1)W-G$ because $W>G+Z$. Repeat in the next interval.
The final bound is below $L$, proving (5).

For the upper edge use an adaptive test. Start with radius
$A=2\min(W,L)$ and stop a path at any interior state outside
$$
 |x(t)-Vt|\le A. \tag{6}
$$
Test a genuine negative or upper exit before testing the strip.
Departure below the strip precludes success by (5). If any retained
path leaves above the strip, double $A$ and repeat the test.
This procedure is valid at every depth, since eventually $A\ge L$
includes the whole rectangle $[0,B]\times[0,L)$. Its polynomial cost
follows from [LogarithmicError, (2)](LogarithmicError.md) for the
ordered upper comparison. All exact paths before stopping satisfy
$x(t)\le Vt+O_b(1+H+h)$. The same phase translations apply with stable
residues modulo $D$, as in GrowthEquivalence. For $H=h^{12}$ even
the initial $A$ suffices at large $h$. This adaptive upper test avoids
needing a numerical cutoff for the logarithmic error.

## 3. Exact transfers inside the strip

Use an aligned interval of clock length $S=b^{k-v}$ and spatial width
$W'=VS=b^k>A+I$, with $0\le k\le h$ and $k\ge v$. Here $I$ is the
absolute displacement bound in Section 1. The prefix is $j$, so the
clock is $jS+u$ and the state is $jW'+z$. At entry $|z|\le A$.
Throughout the word, until stopping, $-W'<z<2W'$. For the digit
difference $s(x)-s(t)$ the three possibilities are
$$
 \begin{array}{ll}
 Dk-1+D\nu_b(j)-s(-1-z)-s(u), &z<0,\\
 s(z)-s(u), &0\le z<W',\\
 1-D\nu_b(j+1)+s(z-W')-s(u), &W'\le z .
 \end{array} \tag{7}
$$
Here $\nu_b$ counts trailing zero digits. Use a left-end flag instead
of $\nu_b(j)$ for $j=0$, and a right-end flag instead of $\nu_b(j+1)$
for $(j+1)S=B$. In either case the corresponding outside inputs have
already stopped. For a word without an adjacent global end, no output
can reach that end even on the step leaving the strip. Indeed before
the step $-A\le z<W'+A$ and the absolute increment is at most $I$.
The choice $W'>A+I$ therefore makes the two end flags sufficient.

The strip test uses $|z-Vu|$ independently of $j$. It suffices to
store the interval length, incoming $z$, the two trailing-zero counts
or end flags, and the answer in elapsed time and displacement. As in
Section 1 these data determine the answer inductively. Evaluate a
bottom interval at the least permitted $W'$ directly in
$O_b(A+I+1)$ steps. For a larger interval use its $b$ children. If
no bottom level fits, use direct iteration. There are $O_b(h)$ levels,
$2A+1$ entry offsets and at most $O_b((h+1)^2)$ pairs of counts and
flags per level. This is a polynomial number of entries, each taking
polynomial time to evaluate after its children.

Finally (5) bounds a successful starting clock by $(H+A)/V$.
Thus enumerating the possible starts and even simulating their initial
partial bottom words separately has polynomial cost. To compute just
the union of triples one may instead add all eligible inputs at each
of these early clocks and keep one copy of each active height there.
When two paths share the same state and clock, they also agree in
the first coordinate of (4), by multiplying the current congruence
forward to clock $B$. After the last insertion use the interval
tables for the remaining suffix. The union is exactly $\mathcal T_h$.
This proves the second complexity assertion. $\square$

The procedure uses polynomial space as well. Its dependence on the
fixed upper certificates, especially $r_0$, can be large. It gives no
bound on the depth of the last deletion from the nested sets
$\mathcal T_h$. The finite tests in the script compare with direct
iteration on small examples and check (4) without asserting criticality
of any sample coefficient.
