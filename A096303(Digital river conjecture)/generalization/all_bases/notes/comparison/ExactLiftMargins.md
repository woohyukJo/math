# The exact tracking margin on a residue progression

Let $b\ge4$, $D=b-1$, $F(x)=x+s_b(x)$. Consider an upper comparison
at coefficient $A$ and an exact comparison at $A+c$ for an integer
$c\ge1$. The unit clock and normalized phase modulo $D$ are common
to the two paths. Hence their difference $U-x$ is always congruent to
$c\bmod D$. We extend the one-unit estimate of
[ExactLiftOneMore](ExactLiftOneMore.md). At two or three extra units
the admissible error becomes much larger.

## 1. An extremal calculation

Write $[u]_D$ for the least nonnegative residue. Define
$$
 W_0=0,\qquad
 n_c=\frac{W_{c-1}+c+1+2[-c]_D}{D},\qquad
 W_c=W_{c-1}+b^{n_c}\quad(c\ge1). \tag{1}
$$
These are integers. In particular
$$
 n_1=2,\quad W_1=b^2,\qquad n_2=b+3,\quad W_2=b^2+b^{b+3},
 \qquad n_3=2+\frac{b^2+b^{b+3}-2}{D}.
$$
For $c=D$ the residue in (1) is zero, including $b=4,c=3$.

**Theorem.** $W_c$ is the largest nonnegative $Y\equiv c\bmod D$
satisfying
$$
 F(d)\le Y+c\qquad(0\le d\le Y,\quad d\equiv c\bmod D). \tag{2}
$$
Moreover $s_b(W_c)=c$.

**Proof.** Integrality in (1) follows inductively from
$W_{c-1}\equiv c-1\bmod D$. Consecutive exponents satisfy
$$
 D(n_{c+1}-n_c)=b^{n_c}+1+2([-c-1]_D-[-c]_D)
                         \ge b^{n_c}-1 .
$$
Thus the powers are distinct, $W_{c-1}<b^{n_c}$ and $s_b(W_c)=c$.

We use the elementary minimum
$$
 \min_{r\ge0,\ r\equiv u\bmod D} F(r)=2[u]_D .
$$
The first representative gives equality. Every later representative
is already at least $[u]_D+D>2[u]_D$.

At $c=0$ the only possible $Y$ is zero. Assume the theorem for smaller
indices. In checking $Y=W_c$, the inputs $d\ge b^{n_c}$ reduce to
the assertion for $W_{c-1}$ after deleting a leading one. Below this
power write $d=b^{n_c}-1-r$, so $r\equiv-c\bmod D$ and
$$
 F(d)=b^{n_c}-1+Dn_c-F(r)
 \le b^{n_c}-1+Dn_c-2[-c]_D=W_c+c .
$$

Conversely let $Y=e b^n+r$ satisfy (2), with $1\le e\le D$,
$0\le r<b^n$, $n\ge1$. The smaller $Y<b$ are already covered.
Taking $d=Y$ gives $s_b(Y)\le c$, hence $e\le c$. The inputs in the
last partial block give (2) at $Y=r$ with index $c-e$, so
$r\le W_{c-e}$. Taking $d=e b^n-1-[e-1-c]_D$ gives
$$
 Dn\le r+c-e+2+2[e-1-c]_D \le D n_{c-e+1}.
$$
For $e\ge2$ this puts $Y<b^{n_c}$. For $e=1$ use
$n\le n_c$ and $r\le W_{c-1}$. This proves maximality. $\square$

This differs from the unrestricted extremum of
[SparseBoundary](../rivers/SparseBoundary.md). The prescribed
progression is essential for the starting value $W_1=b^2$.

## 2. The first adverse carry

Use
$$
 U'\le F(U)+A-s_b(t),\qquad
 x'=F(x)+A+c-s_b(t)
$$
at nonnegative inputs with $U-x\le W_c$. If $U\ge x$, apply
subadditivity and (2) at $d=U-x$ to keep $U'-x'\le W_c$.
If $x>U$, take the highest differing digit position $\ell$ and the
next multiple $B$ of $b^\ell$ above $U$. Put $U=B-1-r$, $x=B+z$
with $r,z\ge0$. The digit identities at that carry yield
$$
 U'-x'\le D\ell-2-c-F(r)-F(z)
         \le D\ell-2-c-2[-c-1]_D . \tag{3}
$$
Indeed $r+z\equiv-c-1\bmod D$ and $F(r)+F(z)\ge F(r+z)$.
A loss $U'-x'>W_c$ requires $U'-x'\ge W_c+D$ by the common phase.
Consequently
$$
 \boxed{\ell\ge n_{c+1}+1.} \tag{4}
$$
Equality of depths is attained in a single step by choosing
$B=b^{n_{c+1}+1}$, $r=[-c-1]_D$, $z=0$ and equality in the upper
rule. At clock zero one can choose $A$ to give any required stable
phase. This example is a local sharpness statement.

In particular up to but excluding the target $b^{n_{c+1}+1}$ in the
exact coordinate there can be no loss. The statement also applies
to both paths started later with the same normalized phase. A loss
of nonnegativity can still stop a comparison whose upper witness is
small.

## 3. Passing unbounded targets at a fixed margin

The following uniform statement is for $c=1,2,3$, or any other fixed
positive $c$. Fix $\epsilon>0$. Suppose $b$ is sufficiently large,
$|A|\le b$, and the given phase admits an upper path, from a fixed
clock on, satisfying
$$
 U(t)=Vt+e(t),\qquad V\in\{1/b,1,b\},\qquad
 -C_-\le e(t)\le C_+,\qquad
 C_-+C_+\le(1-\epsilon)W_c , \tag{5}
$$
where $C_\pm\ge0$. No periodicity is required. Then for every fixed
$C_0$ there is a fixed $H$ such that **all** exact inputs at
$t_0\le C_0$ of that phase and height $H\le x(t_0)<P=b^h$ reach
$P$ by clock $P/V+1$ with no negative output, for all sufficiently
large $h$.

**Proof.** We include the estimates to track uniformity in the new
error. Start the comparison on the upper path past $C_0$ and with
$U(t)>W_c$ thereafter. Only bounded loss is possible before this
fixed clock, so large enough initial heights ensure attachment
$U-x\le W_c$ at that point unless the target was already reached.

At the first loss before the target, put $K=D\ell$ and $T=B/V$ as above.
Then $K\ge W_c$ by (3), and $r,z\le K$. Write $v=\log_b V$.
If $t\ge T$, then $0\le t-T\le C_-/V\le bK$ and
$$
 x'\ge B-O(b\log_b(2+K)),\qquad
 U'\le B+C_-+C_++V .
$$
Here the useful digit bound is actually
$s_b(t-T)\le D(1+\log_b(2+bW_c))=o(W_c)$ uniformly since
$W_c\ge b^2$. Also $s_b(t)=s_b(B)+s_b(t-T)$ and
$s_b(x)=s_b(B)+s_b(z)$, since $K<b^\ell$ and
$bK<b^{\ell-v}$ for large $b$. These bounds contradict loss in (5).

Otherwise $T-t\le 3K/V$, since $U=B-1-r$.
Use the waiting formulas of
[ExactLiftOneMore, Section 3](ExactLiftOneMore.md) with $a=A+c$.
Below $B$ the deficit $B-1-x$ enters at most at $K+O(b)$ and has
reverse coefficient $-a-Dv\le3b$. The uniform estimate (9) there
gives peak $O(bK/V)$. For the chart check, all digit sums up to a
fixed multiple of $bK/V$ are $O(b(1+\log_b K))=o(K)$, uniformly
for $K\ge b^2$. Thus before $T$ excesses above $B$ starting at most
at $2K$ decrease, and fresh excesses have size $o(K)$.
Both charts are valid by first crossing since $bK/V=o(b^\ell)$.

At $T$ or within $O(b/V)$ steps thereafter the state is at least
$B$. Indeed the signed negative-side update there decreases the
deficit by at least $K/2$ while needed. The upper witness at that
return is at most $B+C_++O(b)\le B+W_c$, restoring attachment.
All these states are positive. Each repair ends before $P/V$ because
$P-B\ge b^\ell$ at every loss before hitting $P$.

Iterate up to the target deadline. If there was no earlier hit,
$x(P/V)\ge P-C_--W_c$. This deficit is fixed as $h\to\infty$.
The next clock cost is one and the input digit sum is $Dh-O_b(1)$,
giving the required hit. $\square$

## 4. A reverse bound near the whole-cycle threshold

In this section $b$ is sufficiently large. Work on a nonzero stable
cycle $\mathcal P$ modulo $D$ and let $\Lambda$ be its normalized
threshold in [RotationIteration](RotationIteration.md).
Write $\eta=\eta_b$ and $h_0$ for the margin and number of scales
of [FasterMargin](FasterMargin.md). Thus $\eta=o(1)$ and
$h_0=o(b)$. Take $A$ to be the ordered upper threshold for the cycle
or for a subset preserved by sufficiently high power clock shifts.
The same proof works for any $A$ in the interval
$$
 2-\lceil b(\Lambda+\eta)\rceil\le A
       \le 1-\lfloor b(\Lambda-\eta)\rfloor. \tag{6}
$$
These threshold bounds follow from
[AllDepthThreshold](AllDepthThreshold.md) with FasterMargin. The
upper bounded side there treats every rotation, and on the growing
side a fixed input of nonnegative count can be chosen in any rotation.
In particular $|A|\le b/4$ eventually by the bounds on $\Lambda$
in [BroadRows](../rivers/BroadRows.md).

Consider a clock $u$ decreasing by one and an upper comparison
$$
 r'\le F(r)+d-s_b(u),\qquad
 r-u+d+1\bmod D\in-\mathcal P . \tag{7}
$$
Require the residues to double at every step. A floor $H$ permits
arbitrary starts or restarts of height at most $H$. The sign of the
cycle in (7) is important.

**Lemma.** Uniformly over $H\ge1$ and $d\le-A+1$, the peak in (7) is
at most
$$
 H b^{o(b)} . \tag{8}
$$
Uniformly for $H\ge W_2$ and $d\le-A$, the sharper bound
$$
 (b+o(1))H \tag{9}
$$
holds. All $o$ terms here tend to their indicated limits as
$b\to\infty$.

**Proof.** Put $d_0=\lfloor b(\Lambda-\eta)\rfloor$. For every
$d\le d_0$ the peak from floor $b^p$, $p\ge h_0$, is below $b^{p+2}$
by [AllDepthThreshold, Section 3, (6)](AllDepthThreshold.md) with
the reverse estimates of [FasterMargin, Section 2](FasterMargin.md).
There the forward rotation is on $\mathcal P$, and its negative in
forward order is precisely the order used in (7).

Suppose the peak at every coefficient at most $d-1$ is below
$b^m$ from a common floor $H<b^m$, where $m\ge h_0$ and $d\le b/4+1$.
We claim that at $d$ the peak is below $b^{m+3}$ from the same floor.
It suffices to consider descending lists below $b^n$ and their
segments. Use induction on $n$. For $n\le m+1$ the uniform linear
estimate (9) of [ExactLiftOneMore](ExactLiftOneMore.md) gives
$O(b^{m+2})<b^{m+3}$.

At a larger depth write the list as $b$ descending children of depth
$n-1$. Except for the final child, subtracting a positive clock
prefix gives coefficient at most $d-1$, with the same ordered residues
since the subtracted clock prefix is congruent to its weight modulo
$D$. Hence after a start at the floor the older bound applies inside
each nonfinal child. We explain why an inherited input below $b^m$
also suffices on a child starting at its left endpoint.

On that child write $d'\le d$ for the adjusted coefficient and
$y=b^m-1-r$. With $t$ increasing from zero by complementation of
the child's clock, the lower rule is
$$
 y'\ge F(y)+D(n-1-m)-d'-s_b(t).
$$
Its coefficient is at least $D-b/4-1\ge\lceil b/2\rceil+8$.
By [SpeedB, part 1](SpeedB.md) the state cannot become negative
before hitting $b^m$, and that hit is forced by $b^{m-1}+1$ if the
path continues. This argument is uniform in $m\ge h_0$ here. In the
proof of SpeedB the last extra step requires only
$Dm-s_b(r_*)+\lceil b/2\rceil+7>8b$ at $0\le r_*<8b$,
which holds for $m\ge20$ and large $b$. We may increase $h_0$ to
at least 20 for the floor bound. Thus the inherited portion stays
below $b^m$ in $r$ and must end, restart, or reach the floor before
the child ends. After the floor use the older bound for each
nonfinal child and the induction hypothesis on depth for the final
one. A partial first child starts from the floor directly. This
proves the claim, including partial last children and restarts.

Take $p=\max(h_0,\lceil\log_b H\rceil)$. By (6) at most
$2b\eta+O(1)=o(b)$ coefficient raises suffice from $d_0$ to
$-A+1$. Thus a bound $b^{p+2+3\max(0,-A+1-d_0)}$ proves (8).

For (9) use the least power $Q=b^m\ge H$. An excess above or at
$Q$ has coefficient at most $-A+1$, with the same phase after
adding one to $d$ and subtracting $Q$. Its floor may be taken as
$Dm+|A|+2$, since $F(Q-1)=Q-1+Dm$ is maximal below $Q$.
By (8) its peak is at most $(Dm+|A|+2)b^{o(b)}=o(H)$ uniformly
for $H\ge b^{b+3}$. Indeed $m\ge b+3$ and $H>b^{m-1}$, and the
ratio of the linear factor to $b^{m-1}$ decreases with $m$ there.
Adding $Q\le bH$ proves (9). $\square$

## 5. A much larger range of periodic witnesses for two or three units

Use (6) and a fixed $c\ge2$. Suppose there is a unit-speed upper
witness for the given phase,
$$
 U(t)=t+e(t)
$$
from a fixed clock on, with $e(t)$ periodic of period $m$. Let $m_b$
be the largest divisor of $m$ supported on primes dividing $b$.
Fix $\epsilon>0$. It suffices that some integer $k\ge2$ satisfy
$$
 \boxed{\quad m_b\mid b^k,\qquad |e(t)|<b^k,\qquad
              Dk\le(1-\epsilon)W_c .\quad} \tag{10}
$$
Under these hypotheses, for sufficiently large $b$ the exact path at
$A+c$ in the same phase reaches $P=b^h$ by $P+1$ from any sufficiently
large initial height below $P$ at any bounded starting clock. As in
Section 3 the bound on the starting clock is fixed before taking the
threshold for the initial height. This criterion permits **$k$**
of order $b^{b+2}$ already at $c=2$. It bounds the digit length of
the error, not just the error itself.

**Proof.** Use the comparison of Section 3 until the first loss.
At its carry $B$ we have $K=D\ell\ge W_c$, so $\ell>k$. We will
use two consequences of periodicity at this cut.

First $U(B-1)<B$ for every sufficiently late such cut. Otherwise
choose arbitrarily large $B'\equiv B\bmod m$ with
$\nu_b(B')\to\infty$. Such choices exist because $m_b\mid B$ and
$b$ is invertible modulo $m/m_b$. The same nonnegative excess at
$B'-1$ is bounded at fixed $b$, and the clock cost exceeds its
matching prefix sum by $D\nu_b(B')-1$. The next step violates the
fixed lower bound on $e$. Consequently
$$
 U(B)\le B+A-1 . \tag{11}
$$
Indeed $F(B-1)$ need not be maximal over all inputs below $B$,
but $U(B-1)>B-1-b^k$ lies in the last $b^\ell$-cell.
There the complement formula gives the required maximum at $B-1$.

Second, on clocks $B+i$ with $0\le i<b^k$ and $U(B+i)<B$, put
$r=B-1-U(B+i)$. We have $0\le r<b^k$. Choose a large
$B'\equiv B\bmod m$ with $\nu_b(B')=k$, possible by taking
$B'=q b^k$ with $q$ coprime to $b$ in the required residue modulo
$m/m_b$. The congruence modulo $m_b$ is automatic. Periodicity and
the upper step at $B'+i$ give
$$
 U(B+i+1)-B\le Dk+A-2-F(r)-s_b(i). \tag{12}
$$

A first loss at $t\ge B$ is impossible. Indeed $U(t)<B$ implies
$i=t-B<b^k$. Use (12) and the exact step from $x=B+z$ with
$0\le z\le K$ to get $U'-x'\le Dk-2-c-F(r)-F(z)<W_c$.

For $t<B$ the time remaining at the first loss is at most
$b^k+K+1<b^\ell$. Before $B$, write the current clock as $B-u$.
For $x<B$ the deficit $r=B-1-x$ obeys (7) at coefficient
$d=-A-c$ with decreasing clock $u-1$. Indeed the residue in (7) is
the negative of $x-(B-u)+A+c-1$. All fresh entries from above are
at most $K+|A+c|+2$, by the fall identity of
[ExactLiftOneMore, Section 3](ExactLiftOneMore.md). Thus (9) gives
peak at most $2bK$ for large $b$.

For the other side, uniformly on this interval
$$
 s_b(u-1)\le Dk+O(b(1+\log_b K))\le(1-\epsilon/2)K .
$$
Digit sums up to $2bK$ are $o(K)$ uniformly, since $K\ge W_2$.
Hence an excess $0\le z\le2K$ over $B$ decreases before $B$ on
a continued step, using
$z'=F(z)+A+c+1-K+s_b(u-1)$. An entry from below is at most
$s_b(u-1)+|A+c|$. This verifies both charts by first crossing.

From clock $B$ onwards a remaining deficit at most $2bK$ decreases
by at least $K/2$ per step until recovery. This uses
$r'=F(r)+1-A-c-K+s_b(i)$ at clock $B+i$ and takes at most $4b+1$
steps. On this interval $i<b^k$. By (11)–(12) the starting excess
of each nonnegative portion of $U-B$ is at most $Dk+O(b)$.
Below $W_c$ the gain per step is $O(b(1+\log_b W_c))$ by
subadditivity. The total additional gain is
$O(b^2(1+\log_b W_c))=o(W_c)$ since $W_c\ge W_2$.
Thus $U-B\le W_c$ throughout, by (10) and first crossing.
Recovery restores attachment before $P$ since $P-B\ge b^\ell$.
Iteration and the possible single extra step at $P$ finish the proof.
$\square$

### Scope

At each fixed radix the upper parameters can be computed, and
[ExactLiftOneMore, Section 2](ExactLiftOneMore.md) transports a
periodic witness to every phase of its minimal set. The transport
keeps the period and the error bounds. Thus (10) can be checked on a
given unit-speed certificate. We have no general bound of this size
on the shortest period or smallest error of such witnesses. The
argument also requires the indicated coefficient on each phase set.
It does not prove that the upper threshold of the full cycle admits
growth on every subset.

The [integer checks](verify_exact_lift_margins.py) use sparse arithmetic
for the large exponents and check the progression extrema directly at
small sizes. They do not construct a digital integer of length $n_3$
or certify the existence of periodic witnesses in (10).
