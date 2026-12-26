# Tracking an upper path with one extra unit

Fix a base $b\ge4$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and an integer
$A$. Put $a=A+1$ and $W=b^2$. At clock $t$ compare the two rules
$$
 U(t+1)\le F(U(t))+A-s(t),\qquad
 x(t+1)=F(x(t))+a-s(t). \tag{1}
$$
The exact path stops at a negative output. Both paths have the same
normalized **stable** phase $p$ modulo $D$, with their own coefficient,
so $U(t)-x(t)\equiv1\bmod D$. The upper rule is required to keep that
phase. On a single comparison step the exact rule may also have an
extra nonnegative multiple of $D$.

Our first result is a sharp local restriction. Loss of the inequality
$U-x\le b^2$ requires a carry of depth at least $b+4$. We then give
two ways to repair such losses. The first is a finite list of possible
small trajectories and a precise alternative if repair fails. The second
gives an unconditional repair estimate for a sufficiently narrow upper
path. In particular it supplies a **sufficient condition using only
upper witnesses** for the checkpoint property at $a=A+1$. We do not
know that the required narrow witnesses always exist at the upper
threshold.

## 1. The first loss

Assume $U-x\le W$ on a nonnegative input pair. If $U\ge x$, write
$d=U-x$. Then $d\equiv1\bmod D$, $0\le d\le b^2$, and
$$
 U'-x'\le F(d)-1\le b^2 .
$$
The first inequality is subadditivity. For the second, $F$ is
nondecreasing on a progression of spacing $D$ up to $b^2$, since
adding $D$ causes at most two carries there. Moreover $b^2\equiv1\bmod D$
and $F(b^2)=b^2+1$.

Otherwise $x>U$. Let $\ell$ be their highest differing digit position
and $B$ the next multiple of $b^\ell$ after $U$. Write
$$
 U=B-1-r,\qquad x=B+z,\qquad r,z\ge0,\qquad K=D\ell .
$$
The shared higher digits give $\nu_b(B)=\ell$,
$s(U)=s(B)-1+K-s(r)$ and $s(x)=s(B)+s(z)$. Consequently
$$
 U'-x'\le K-3-F(r)-F(z). \tag{2}
$$
Here $r+z\equiv D-2\bmod D$. If $r+z=D-2$ then
$F(r)+F(z)=2(D-2)$, and for larger sums the same lower bound follows
from $r+z\ge 2D-2$. A loss requires $U'-x'\ge W+D$. Thus necessarily
$$
 \boxed{\ell\ge b+4,\qquad F(r)+F(z)\le K-3-W-D.} \tag{3}
$$
In particular $x<B+b^\ell$. The depth bound is sharp for a single
step. Take $B=b^{b+4}$, $r=D-2$, $z=0$ and use equality on both
sides. Then $U'-x'=W+D$. At clock zero one can choose $A$ so the
common phase is any prescribed stable residue. This construction
concerns an isolated step at a freely chosen coefficient.

The constant $W$ is also maximal among nonnegative integers congruent
to $1\bmod D$ for which $F(d)\le W+1$ holds for all $d\le W$ in that
residue. Indeed $d=W$ forces $W$ to be a power of $b$, and for
$W=b^m$, $m\ge3$, one has $F(W-D)>W+1$.

## 2. Upper witnesses in every rotation of a minimal set

Take a minimal phase set $\mathcal P$ preserved by $2^{b^n}$ for all
sufficiently large $n$. This means a single orbit under any sufficiently
deep such rotation. Let $A$ be its ordered upper threshold and $V=b^v$
its fastest upper speed. [GrowthEquivalence](GrowthEquivalence.md)
provides a translated repetition at that speed for one phase $p_*$.
For **each** $p\in\mathcal P$ there is an upper path at $A$, from
some fixed clock on, of the form
$$
 U(t)=Vt+e(t),\qquad -C_-\le e(t)\le C_+, \tag{4}
$$
with periodic $e$ and the same bounds $C_\pm\ge0$ as on the original
repetition. We may choose a common period $m_0$ divisible by the period
of doubling on the stable residues and with $Vm_0$ integral.

To see this, take $T=q b^n$ with $1\le q\le|\mathcal P|$ such that
$2^T p_*=p$. Pass to a sequence of $n$ on which $T\bmod m_0$ is
constant. Subtract $T$ from the clock and $VT$ from the state of
the given repetition. On every fixed interval of sufficiently large
local clocks $t$, both suffixes are nonnegative and fit below
$b^n,b^{n+v}$ eventually, by (4). The prefix digit sums are equal
and the same periodic error is selected on the whole sequence.
Thus (1) holds on every such local interval, giving a single path
from a fixed clock on. This argument also transports a narrow upper
witness without assuming it is fastest.

## 3. What a high carry can leave unresolved

Fix a witness (4), for now at any fixed $b$ with $v\in\{-1,0,1\}$.
The following argument uses the exact rule for $x$. Call the paths
attached when $U-x\le W$. Consider an input at clock $t$ where they
are attached and the next step loses attachment. Use the notation
of (2), and put
$$
 T=B/V,\qquad \theta=T\bmod m_0,\qquad
 U_\theta(i)=Vi+e(T+i)=U(T+i)-B .
$$
The last formula is used on the periodic part of the path. For fixed
$b$ a sufficiently large depth ensures that all clocks used near $T$
are there. By (3) and (4),
$$
 |t-T|\le (K+C_-+C_++1)/V,\qquad 0\le z\le K . \tag{5}
$$
The following finite list depends on the witness and the fixed base,
independently of $\ell$:
$$
 \begin{split}
 &0\le\theta<m_0,\qquad 0\le i\le 2+\lceil C_-/V\rceil,\\
 &0\le y<U_\theta(i)-W,\qquad
 y-i+a-1\equiv 2^{\theta+i}p\pmod D . \tag{6}
 \end{split}
$$
At each such triple use the ordinary exact rule
$$
 y(j+1)=F(y(j))+a-s(j),\qquad j\ge i,\quad y(i)=y .
$$
Stop at a negative output or at $y(j)\ge U_\theta(j)-W$.

**Repair alternative.** If every member of (6) stops, then for every
sufficiently high loss (3) the physical state stays nonnegative and
attachment is restored by $T+O_b(1)$. Constants may depend on the
fixed witness. If high losses fail to reattach within such a uniform
time, the list contains an infinite exact survivor satisfying
$$
 0\le y(j)<U_\theta(j)-W\quad(j\ge i).
$$
In particular a finite loss of a small trajectory, however late in
its fixed local clock, does not obstruct this argument.

**Proof.** On the time side after $T$, put $y=x-B$ and $i=t-T$.
For $0\le i<b^{\ell-v}$ and $|y|<b^\ell$ the exact signed equations
are
$$
 \begin{array}{ll}
 y'=F(y)+a-s(i),& y\ge0,\\
 y'=K+a-2-F(-1-y)-s(i),& y<0 .
 \end{array} \tag{7}
$$
The phase in (6) follows since $B\equiv T\bmod D$.

If $t\ge T$ then $U(t)<B$ implies $V(t-T)<C_-$. At the loss step
$z\le K$ and (7) applies. A negative $y'$ is bounded in magnitude at
these fixed local clocks and the next step gives $K+O_b(1)$,
restoring attachment. A nonnegative $y'$ still detached belongs to
(6).

If $t<T$, put $u=T-t$. While $x=B+z\ge B$ the new deficit satisfies
$$
 B-1-x'=D(\ell-v)-a-2-F(z)-s(u-1).
$$
Below $B$, the current deficit $r=B-1-x$ satisfies
$$
 r'=F(r)-a-Dv-s(u-1). \tag{8}
$$
All fresh deficits are at most $K+O_b(1)$. As in
[FiniteExit, Section 2](../common/FiniteExit.md), the reverse estimate
[AnyStride, (2)](AnyStride.md) at fixed coefficient $-a-Dv$ keeps
them at most $K+o_b(K)$ through clock $T$. To verify the charts, (5)
gives $u=O_b(K)$, so on the side above $B$ an excess $z=O_b(K)$
decreases before $T$ for large $\ell$, while entries from below have
excess $O_b(1+\log K)$ by (8). Both sides remain within $b^\ell$
by first crossing. In particular the actual state stays positive.

At $T$ a nonnegative $y$ is either attached already or in (6).
A negative $y$ has deficit at most $K+o_b(K)$, and (7) gives
$y_1\ge-o_b(K)$. If still negative then $y_2=K-o_b(K)$ restores
attachment. Otherwise $y_1$ is attached or on the list. These arguments
can continue through an earlier restoration if necessary.

Finally the finite stopping segments assumed for (6) fit the
nonnegative chart of (7) for large $\ell$. A local negative output
has bounded magnitude and the next signed step gives $K+O_b(1)$.
The other stopping condition is attachment itself. This proves the
alternative. $\square$

Condition (6) is sufficient. In particular the failure of one of its
tests to stop need not be realizable by a true loss of attachment.
One may restrict $\theta$ to residues arising from arbitrarily large
$\ell$. Also, if a fixed phase's upper witness is changed, the small
list must be formed for that new witness.

## 4. A reverse estimate uniform in the radix

We need the following form of [LinearComparison](LinearComparison.md).
For all sufficiently large $b$ and $c\le3b$, the upper rule
$y'\le F(y)+c-s(i)$ on any $n$ consecutive nonnegative clocks in
decreasing order, with initial height at most $H$ and restarts up
to that height, has
$$
 \max y\le C(H+1+bn) \tag{9}
$$
with an **absolute** constant $C$.

Here are details to make the uniformity explicit. Use weight
$w(y)=\exp(-s(y)/b)$, $L_0=\sum_{d=0}^{D}\exp(-d/b)$ and
$\sigma=\log_b L_0$. We have $1-1/\log b\le\sigma<1$, so
$\sigma\ge1/2$ and $b^{1/\sigma}\le e^2 b$ for large $b$.
If $d b^k\le M<(d+1)b^k$, $1\le d<b$, then $[0,M)$ carries
mass at least $e^{-1}d L_0^k\ge M^\sigma/(2e)$ by the first $d$
blocks of size $b^k$. Any length-$M$ interval has mass at most
$(d+2)L_0^k\le3e M^\sigma$ by covering it with aligned blocks.

Call a level $y$ good if
$s(x)\le s(y)+3D+(y-x)/2$ for all $0\le x<y$. As in
LinearComparison, a failure forces the highest differing position
$k>3$ and $y\bmod b^k<2Dk$. In a complete power interval the bad
fraction of weight is at most
$\sum_{k>3}2Dk/L_0^k=O(b^{-3})$. Rounding $M$ up to a power
bounds the bad mass in $[0,M)$ by $O(b^{-2})M^\sigma$.
In a step at clock $i$ each good level newly passed at distance
$d'\ge1$ has weight at most $w(i)e^6 e^{-d'/(2b)}$, by the step
inequality and $c\le3b$. The sum is at most $2e^6 b\,w(i)$.
Every level above the floor and below a peak $M$ must be passed.
These bounds give
$$
 M^\sigma\le C_1((H+1)^\sigma+b n^\sigma)
$$
with an absolute constant. Raising to $1/\sigma$ proves (9).

## 5. A narrow upper path guarantees exact passage

**Theorem.** Fix $\epsilon>0$. For all sufficiently large $b$ suppose
$|A|\le b$ and a witness (4) has
$$
 V\in\{1/b,1,b\},\qquad C_-+C_+\le(1-\epsilon)b^2 . \tag{10}
$$
Periodicity is unnecessary here. Only (1), the same stable phase and
the displayed bounds on the error are used. At every fixed $C_0$,
for all sufficiently large $h$ any exact start at $0\le t_0\le C_0$
and $h^2\le x(t_0)<P=b^h$ reaches $P$ by clock
$$
 P/V+1 .
$$
At clock zero one may replace $h^2$ by a fixed threshold depending
on the witness. In particular $V=1$ or $b$ gives the hypotheses
of both [EarlyFilter](../rivers/EarlyFilter.md) and
[EntryExponent](EntryExponent.md) if the witnesses cover the prescribed
cycle. Section 2 shows how to cover a minimal phase set starting with
just one periodic witness there.

**Proof.** Start the comparison at a fixed clock on the witness,
past $C_0$, large enough that $U(t)>W$ there and thereafter.
A sufficiently large initial height ensures this start is attached,
since the total loss before that clock is bounded. The target may
already have been reached. While attached the exact height stays
nonnegative. We check every possible first loss (3), now with all
estimates uniform for $\ell\ge b+4$. On any loss before the target,
$B\le x<P$ and $b^\ell\le P-B$.

If $t\ge T$, then $i=t-T\le C_-/V\le b^3$, and at the next step
$$
 x'\ge B-O(b),\qquad U'\le B+C_-+C_++V .
$$
Indeed $s(i)=O(b)$ and (7) applies since $z\le K$. This contradicts
loss by (10).

If $t<T$, (5) gives $T-t\le 3K/V$ for large $b$. On the side below
$B$ all deficits enter at most at $K+O(b)$ and use (8) with
$-a-Dv\le3b$. By (9) they remain at most $C_2 b K/V$ with an
absolute constant $C_2$, since $V\le b$. This is below $b^\ell/2$
uniformly. To justify the other chart, on the range $u\le3K/V$
we have $s(u-1)=O(b(1+\log_b\ell))=o(K)$, uniformly as $b\to\infty$
with $\ell\ge b+4$. The same estimate holds for digit sums up to
$2C_2 b K/V$, increasing $C_2$ to at least two. Hence each
nonnegative excess $z\le 2K$ decreases before $T$ on any continued
step on that side, by the first formula before (8). Every fresh
entry to that side is $o(K)$ by (8). This proves the bounds by
first crossing and keeps the true path positive.

At $T$ or within $C_3 b/V$ further steps the height is again at
least $B$. Indeed while below $B$, (7) reduces the deficit by at
least $K/2$ per step, using the same digit estimates at those local
clocks. We may take $C_3=2C_2+4$. At the first such return at or
after $T$, the upper path is at most $B+C_++C_3 b\le B+W$.
This restores attachment. The return is before $P/V$, because
$P-B\ge b^\ell>C_3 b$. The argument also works if an earlier
attachment was passed over during this repair.

Repeat at successive losses. Every repair costs a positive number
of actual steps and restores attachment before the target deadline.
If there has been no hit by $P/V$, then
$x(P/V)\ge P-C_--W$. At the next input the clock has digit sum one,
while a height $P-1-r$ for bounded $r$ has sum $Dh-s(r)$.
Thus the next step hits for all sufficiently large $h$. $\square$

### A constraint on narrow slow witnesses

At $V=1/b$ and $A\le(1/2-\epsilon)b$, a witness (4) necessarily has
$C_-\gg_\epsilon b^3$ for large $b$. This rules out using (10) at
that speed in this coefficient range.

Indeed put $P=b^h$, $T=bP$, $d=\lfloor\epsilon b/2\rfloor$ (reduce
$\epsilon$ to at most $1/2$ if necessary), and take $h$ arbitrarily
large at this fixed base. No input among the last $db$ steps before
$T$ can be at least $P$. Otherwise its excess is bounded by $C_+$,
while its next clock charge $D(h+1)-s(T-t-1)$ tends to infinity.
The next upper output would break the fixed lower bound in (4).
Writing $r_i=P-1-U(i)$ on these inputs gives
$$
 r_{i+1}\ge F(r_i)+D-A-s(T-1-i).
$$
The first $db$ nonnegative integers have mean digit sum
$(D+d-1)/2$. Thus
$$
 C_--1\ge r_T\ge db\left(D-A-\frac{D+d-1}{2}\right)
                  \gg_\epsilon b^3 .
$$
For sufficiently large radices the whole-cycle upper threshold
satisfies $|A|\le b/4$ by the bounds in
[ExactLiftDeadline, Section 6](ExactLiftDeadline.md), and
[PhaseSpeed](PhaseSpeed.md) gives $V\le1$ at that threshold.
The narrow-witness criterion is especially relevant at speed one.

## 6. A certificate with only the upper deviation restricted

At speed one we can remove the bound on the **negative** error in
(10) for the following common form of upper witness. Let
$L=b^k$ with $1\le k\le b+1$. Take a positive period $m$ of cells
and arrays $Y_q(u)$, periodic in $q$ modulo $m$, $0\le u<L$.
Write $Y_q(L)=L+Y_{q+1}(0)$. Require
$$
 \begin{split}
 &-L\le Y_q(u)<L,\qquad Y_q(u)\le u+C_+,\quad
       C_+\le(1-\epsilon)b^2,\\
 &Y_q(u)-u+A-1\equiv 2^{qL+u}p\pmod D,\qquad 2^{mL}p=p\pmod D,
 \end{split} \tag{11}
$$
on the inputs, and the following inequalities at each step with
$Y=Y_q(u)$:
$$
 Y_q(u+1)\le
 \begin{cases}
 F(Y)+A-s(u), & Y\ge0,\\
 Y+Dk-1-s(-1-Y)+A-s(u), & Y<0 .
 \end{cases} \tag{12}
$$
The second line uses only the minimum possible carry depth $k$.
Thus $U(qL+u)=qL+Y_q(u)$ is an upper path from $q=1$ on. An actual
prefix $q$ adds $D\nu_b(q)\ge0$ to the right side on the negative
side. The construction may use negative errors almost as large as
the entire cell.

**Theorem.** For every fixed $\epsilon>0$, all sufficiently large $b$,
and $|A|\le b$, (11)–(12) give the exact passage conclusion of Section 5
at $V=1$, hence the deadline $P+1$.

**Proof.** The proof of Section 5 for a loss before $T=B$ used only
$C_+$ in $B-t\le K+C_++1$ and in the final reattachment. It therefore
works unchanged. Suppose instead $t\ge B$ and a loss is possible.
Since $\ell\ge b+4>k$, the cut $B$ is a multiple of $L$.
The condition $U(t)<B$ forces $t=B+i$ with $0\le i<L$ by
$Y_q(u)\ge-L$. Write $U(t)=B-1-r$, $x(t)=B+z$. The negative line
of (12) at prefix $q=B/L$ and the exact formula above $B$ give
$$
 U(t+1)-x(t+1)\le Dk-3-F(r)-F(z)<b^2 .
$$
Here $z\le K<b^\ell$ by (3), so the digit addition at $B$ is exact.
This contradicts a first loss. $\square$

### A finite search

For given $k,C_+,p$ this is a finite directed graph. At the beginning
of a cell the vertices specify $Y_q(0)$ and the current stable phase
$2^{qL}p$. An edge consists of a word of length $L$ satisfying (11)–(12)
and ending at the next vertex with the prescribed subtraction of $L$.
A directed cycle beginning at phase $p$ gives the certificate. A cycle
through a rotation by a multiple of $L$ can also be indexed to visit $p$.

At $k=2$ the update is particularly simple. Put $Z=L+Y$. Both lines
of (12) are the single upper update
$$
 Z'\le F(Z)+A-1-s(u),\qquad 0\le Z<2L .
$$
On the required progression modulo $D$, $F$ is nondecreasing on this
whole interval. Indeed $2b^2<b^3$, so the addition of $D$ within
the interval causes at most two carries. For a prescribed incoming
vertex it therefore suffices to follow the largest admissible output
at each interior step, cutting it down in the required residue to
satisfy the two ceilings. If it falls below the lower bound there is
no edge. On the last step every allowed endpoint below the resulting
ceiling in the required residue is possible. For larger $k$ one can
instead retain the greatest reachable ceiling and maximize $F$ over
the reachable progression below it. A maximum need not occur at the
ceiling itself.

### Removing the positive ceiling by a finite test

There is a different version at **every** $b\ge4$, $|A|\le b$,
$1\le k\le b$. Require the same cell certificate with no restriction
on $C_+$ other than $C_+\le L$. Only finitely many carry depths need
an additional test. In particular the small survivor alternative of
Section 3 requires no assumption for this version.

First, a loss at $t\ge B$ is still impossible by the proof above.
Also
$$
 U(B)-B\le A-1,\qquad U(B+1)-B\le W . \tag{13}
$$
The first inequality follows at the last input of the preceding cell
since $F(Y)\le L-1+Dk$ for $0\le Y<L$ and $s(L-1)=Dk$.
For the second, use $Dk+A-2\le W$ if $U(B)<B$ and
$F(U(B)-B)+A\le3b-2\le W$ otherwise. These bounds concern actual
periodic boundary clocks $B$ of depth $\ell\ge b+4$.

Choose $N>b+4$ so that for all $\ell\ge N$, with $K=D\ell$,
$$
 \begin{gathered}
 K>8(L+2),\qquad 3K<b^\ell,\qquad
 |a|+2D\lceil\log_b(3K+2)\rceil+5\le K/8,\\
 \mathscr R_{-a}(K+|a|+2)\le 5K/4 .
 \end{gathered} \tag{14}
$$
The last bound uses the decreasing-clock peak of
[FiniteExit, Section 1](../common/FiniteExit.md). These are effective
eventual requirements. For a first loss at $t<B$ the time remaining
is at most $L+K$ by (3) and $U(t)-t\le L-1$. The waiting argument in
Section 3 now works with the bounds in (14). Positive excesses
decrease while still on that side, since their two low digit sums
and $|a|+1$ together are below $K/8$ for excesses at most $2K$.
A return from below enters with excess at most $K/8$. All deficits
stay at most $5K/4$. If the state at $B$ or $B+1$ is at least $B$,
(13) restores attachment there. Otherwise the deficit after clock
$B$ is at most $K/2$ and (7) gives $x(B+2)-B\ge K/4>L+2$.
This also restores attachment.

For $b+4\le\ell<N$ perform the following finite test. Use every
residue $\theta$ of $B$ modulo $mL$ possible with $\nu_b(B)=\ell$.
These may be found by taking $B=q b^\ell$ with $b\nmid q$ over
$1\le q\le b mL$. Use local time $i=t-B$ and
$U_\theta(i)=i+e(B+i)$ with the periodic errors extended to all
integer indices. Test $-L-K\le i<0$, $r=-1-U_\theta(i)\ge0$ and
every $z\ge0$ allowed by (3) and $r+z\equiv D-2\bmod D$.
Start $y=z$ and use for $i<0$
$$
 y'=\begin{cases}
 F(y)+a+1-K+s(-1-i), &y\ge0,\\
 -1-F(-1-y)+a+s(-1-i), &y<0 .
 \end{cases} \tag{15}
$$
For $i\ge0$ use (7). Require that after at least one step
$y\ge U_\theta(i)-W$ at the then current clock, strictly before
$i=b^\ell$, keeping $-b^\ell\le y<b^\ell$ throughout the test.
The initial times fit since $L+K<b^\ell$. The displayed updates are
exact within the two adjacent cells. The true state $B+y$ stays
nonnegative, and the test restores attachment before $P$ whenever
$B<P$ is met on the way to $P=b^h$, since $P-B\ge b^\ell$.

Thus a successful finite test gives the same passage by $P+1$ as
above, on starting the comparison sufficiently late on the periodic
witness. Neither the size cutoff (14) nor the finite tests are claimed
to be practical in every radix.

## 7. What is obstructed without a narrow witness

Suppose a fixed witness (4) has $V>1/b$, $v\in\{0,1\}$, with arbitrary
finite $C_\pm$. If a start at a bounded clock with $x_0\ge h^2$
fails the deadline $bP$, there must have been a first loss (3) for
all sufficiently large $h$. Indeed the same fixed initial comparison
as in Section 5 works. Without a loss the path stays nonnegative and
ends at height at least $VbP-C_--W>P$ unless it has already hit.
For $V=1/b$, without a loss the conclusion is the slightly later
deadline $bP+1$.

At the first loss,
$$
 x(t)=B+O_b(\ell),\qquad t=B/V+O_b(\ell),\qquad
 B\ge (1-o(1))x_0 . \tag{16}
$$
Only the last assertion needs explanation. With a scaling power large
enough to cover $x_0,B$ and comparable to their maximum, the elapsed
time is bounded by a constant times that scale. The complement
estimate in [LimitPaths, Section 1](LimitPaths.md) gives a decrease
of at most $o(\max(x_0,B))$ over the exact path up to that input,
also from a bounded initial clock. As $\ell\le\log_b B$ and
$x_0\to\infty$, (16) follows. This localizes a possible failure at
large spatial values. It does not assert that the carry depth $\ell$
must itself tend to infinity.

The [integer checks](verify_exact_lift_one_more.py) verify the local
bound and its sharp depth, the two signed formulas, and finite upper
pieces. No numerical test here identifies a universal upper threshold
or asserts (11)–(12) at every such threshold.
