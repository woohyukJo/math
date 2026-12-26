# A signed finite test for deadlines and a necessary phase condition

Let $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$.
Use unit clock, an integer $a$ and the exact rule
$$
 x(t+1)=F(x(t))+a-s(t),\qquad
 x(t)-t+a-1\equiv 2^t p\pmod M. \tag{1}
$$
Here $M=m$, or $M=D$ with stable residues (multiples of $2^\alpha$).
The set $\mathcal P$ of permitted $p$ is permuted by $2^{b^{s_0}}$
for some $s_0\ge1$. Reaching a target means attaining at least that
height with no prior negative output.

We give a sufficient condition for the checkpoint property of
[EarlyFilter, Section 1](../rivers/EarlyFilter.md), including its
arbitrarily long fixed initial delay. The finite test keeps the exact
negative side of a carry. It can use the deadline $bP$ directly, or
allow an undershoot at clock $P$ and repair it within two steps.
The phase obstruction in Section 5 is independent of this test.
We do not assume the test succeeds at one above the upper threshold.

## 1. Matched cuts and the result

Choose an integer $j\ge0$, a sufficiently large $k\ge s_0$, and put
$$
 L=b^k,\qquad S=b^{k+j},\qquad R_n=\lfloor3Dn/2\rfloor .
$$
An aligned cut has position $X=qL$, clock $T=qS$ and depth
$n=\nu_b(X)\ge k$ for $q\ge1$. The depth counts trailing zero digits.
Write $y=x-X$ and $u=t-T$. Below the next cut, the two exact formulas
on $0\le u<S$ are
$$
 \begin{array}{lll}
 y'=F(y)+a-s(u) &&(0\le y<L),\\
 r'=F(r)+1-a-Dn+s(u),\quad y'=-1-r'
    &&(r=-1-y,\ 0\le r<b^n).
 \end{array} \tag{2}
$$
Indeed $s(X)=s(T)=s(q)$ and
$s(X-1-r)=s(X)-1+Dn-s(r)$. The local phase is $2^T p\in\mathcal P$
because $X\equiv T\bmod M$.

Use the size bounds in Section 2 and the following signed test, reduced
to finitely many calculations in Section 3. For every $n\ge k$ start
at $u=0$ from all integers
$$
 -1-R_n\le y<L,\qquad y+a-1\bmod M\in\mathcal P. \tag{3}
$$
Use (2), stopping at the first output $y\ge L$. A negative input with
$r\ge b^n$ is a test failure. Require either a hit by $u=S$ or, if
there is no hit, the terminal bound
$$
 L-1-y(S)\le R_k . \tag{4}
$$
Use the **strict final test** if, at $n=k$ only, one requires the hit
itself and disallows (4). All tests concern actual updates. The signed
starts in (3) form a sufficient covering set and need not all occur
along the original orbits.

**Theorem.** If the signed test succeeds, for every fixed $C\ge0$
and all sufficiently large targets $P=b^h$, each permitted start in
$$
 0\le t_0\le C,\qquad
 (\lfloor C/S\rfloor+1)L\le x(t_0)<P \tag{5}
$$
reaches $P$ by clock $b^jP+2$. With the strict final test the deadline
is $b^jP$. In particular either of the following gives the checkpoint
property of EarlyFilter.

* Use the signed test with $j=0$.
* Use the strict final test with $j=1$.

In both cases $h^2$ eventually exceeds the fixed lower threshold in
(5), and $P+2\le bP$. At clock zero at most $L$ inputs need to be set
aside, as allowed in [EntryExponent](EntryExponent.md). On a whole
nonzero stable cycle at $a=a_0+1$, where $a_0$ is its ordered upper
threshold, EarlyFilter therefore gives
$R_{\mathcal R}(e;X)\ll_b(1+\log H_X)^p$ for some fixed $p$, in the
notation there, **if** either signed test succeeds. The criterion
introduces no test of all small nonnegative starts of (1) against
arbitrarily high targets.

## 2. Size requirements and waiting after a crossing

Use $\mathscr R_c(H)$ for the reverse upper peak with restarts in
[FiniteExit, Section 1](../common/FiniteExit.md) at unit stride and
coefficient $c$. Choose $k$ so that for $n\ge k$
$$
 \begin{gathered}
 R_n+2<b^n,\qquad
 |a|+D\lceil\log_b(R_n+2)\rceil+4\le Dn/8,\\
 \mathscr R_{Dj-a}(D(n+j)+|a|+2)\le R_n .
 \end{gathered} \tag{6}
$$
These are effective eventual bounds by the reverse estimate proved
there at fixed coefficient. We use only a fixed relative error in
the last inequality. No uniformity as $j$ varies is needed.

Suppose at some clock $t\le T$ the state is already at or above
$X$, with $t\ge T-b^{n+j}$. Stop at the overall target $P$ if it
has been reached. Otherwise wait for clock $T$, watching for a fall
from $x\ge X$ to $x'<X$ at $t<T$. If no fall occurs before $T$,
the state there is at least $X$. We may immediately start (2) if
the excess is below $L$, or watch the next cut if the excess is
already at least $L$.

At such a fall compare $t$ and $b^j x$ and let $\ell$ be their
highest differing digit position, counting from zero. Let $T'$ be
the next multiple of $b^\ell$ strictly above $t$. Because $T$ is the
next multiple of $b^{n+j}$ above $t$, we have
$$
 \ell\ge n+j,\quad T\le T'\le b^j x<b^jP,\quad
 \nu_b(T')=\ell .
$$
Use the new cut $X'=T'/b^j$, $n'=\ell-j$. Put $t=T'-u$ and
$x=X'+z$. The common higher digits give
$s(x)=s(X')+s(z)$ even if $z\ge b^{n'}$. Complementing the low
digits of $t$, the first output below $X'$ satisfies
$$
 0\le X'-1-x'=D(n'+j)-a-2-F(z)-s(u-1)
                 \le D(n'+j)+|a|+2 . \tag{7}
$$
Until the clock reaches $T'$ or the state returns to $X'$, the deficit
$r=X'-1-x$ obeys
$$
 r'=F(r)+Dj-a-s(u-1).
$$
By (6) it stays at most $R_{n'}<b^{n'}-1$ throughout. This verifies
the digit formulas by first crossing and keeps the true state positive.
On a return before $T'$ resume waiting at this cut. If still below
$X'$ at $T'$, the input belongs to (3). Every replacement cut is at
least as high as before, and every fall uses at least one actual step.
This proves the waiting rule.

## 3. Making the signed test finite

Compute $N>k$ so that for all $n\ge N$
$$
 L+D(k+j)+|a|+4+D\lceil\log_b(R_n+2)\rceil\le Dn/16. \tag{8}
$$
This is effective by elementary exponential domination. Directly test
(3) at depths $k\le n<N$.

For the entire tail $n\ge N$ the remaining finite tests use only
nonnegative local inputs $y<L$. Use (3) restricted to $y\ge0$ at
clock zero, and at clock one use the $y$ for which some residue
$r_*\bmod D$ satisfies
$$
 a-2-r_*\bmod M\in\mathcal P,\qquad
 2r_*+y+2-a\equiv0\pmod D. \tag{9}
$$
Run the nonnegative part of (2) until the first hit, the first
negative output, or clock $S$. A hit succeeds. A negative output
at clock at most $S-1$ succeeds as well. In every other case require
(4). In particular a first negative output exactly at $S$ fails.

**Proof of the tail reduction.** A negative input in (3) at clock
zero gives either $y_1\ge0$ or $0\le r_1\le5Dn/8$ by (8). In the
second case $r_2\le-Dn/4$ and $y_2\ge L$. In the first case an
unresolved input $0\le y_1<L$ has
$$
 y_1=Dn+a-2-F(r),
$$
which gives (9). Conversely each residue in (9) can be represented by
arbitrarily large $r\ge0$. Take $n=(F(r)+y_1+2-a)/D$. This is an
integer tending to infinity, with $r\le R_n$ eventually, so the input
really is obtained from (3) for some tail depth. The extra congruence
modulo $D$ in (9) also works when phases are prescribed only modulo $m$.

Any first negative output from the nonnegative rule has
$0\le r\le D(k+j)+|a|$. If another step is available, (8) forces
$y'\ge L$ on that step. Indeed this $r$ is at most $R_n$ and
$F(r)+1-a-Dn+s(u)\le-L-1$. This proves that the finite tests are
equivalent to the required tail. $\square$

## 4. From one signed test to all higher powers

For (5) watch the cut $X=(\lfloor t_0/S\rfloor+1)L$ from the starting
clock $t_0$. Then $0<T-t_0\le S$ and $x(t_0)\ge X$, as required
by the waiting rule. Take $P$ large enough that this cut lies below it.

At any aligned cut with the current state in (3), apply the signed
test. Its formulas remain valid since an actual negative-side input
has $r<b^n$ and $X\ge b^n$, so even that input represents a
nonnegative physical state. An upper exit gives the next cut or
higher by its clock. Use Section 2 again or stop at $P$. In case (4)
the next cut is reached in time with deficit at most $R_k$, which is
at most the allowed deficit there, since its depth is at least $k$.
Thus we can apply the signed test again. Each completed test passes to
a higher cut and waiting cannot require clocks after the cut watched.

At $P$ there may remain a deficit $r=P-1-x\le R_k$. Then at clocks
$b^jP$ and $b^jP+1$, as long as $x<P$, use
$$
 r'=F(r)+1-a-Dh+s(u),\qquad u=0,1.
$$
By (6), $r'\le 5Dh/8$ on the first step and $r''\le-Dh/4$ on the
second if needed. This proves the two-step allowance. For the strict
final test the only way to arrive at clock $b^jP$ still below $P$ would
be (4) on the immediately preceding interval. Its left cut is
$P-L$ of depth exactly $k$ when $h>k$, where this alternative is
forbidden. This proves the theorem. $\square$

## 5. Necessary phase and speed conditions at one above threshold

Use a whole nonzero stable cycle and partition it into the minimal
sets $\mathcal P_r$ preserved by a sufficiently high clock shift
$2^{b^n}$. Index them with $2\mathcal P_r=\mathcal P_{r+1}$.
Let $a_r,V_r$ be the ordered upper threshold and its fastest speed for
each, using [GrowthEquivalence](GrowthEquivalence.md) and
[CertifiedSpeed](CertifiedSpeed.md). The whole-cycle threshold is
$a_0^{\rm all}=\min_r a_r$, since an ordered upper path uses one
fixed normalized phase and the union is finite.

**Necessary condition.** At $a=a_0^{\rm all}+1$ either the
EarlyFilter checkpoint property or the bounded-exception condition
of EntryExponent requires
$$
 \max_r a_r\le a_0^{\rm all}+1,\qquad
 V_r\ge 1/b\quad\text{whenever } a_r=a_0^{\rm all}+1 . \tag{10}
$$
If the second bound holds with equality on a set with $a_r=a$,
its exact $\mathcal T_h$ of [CriticalPassages](CriticalPassages.md)
must also be nonempty at every sufficiently large depth.

Indeed if $a<a_r$ the upper peak from any height at most $\epsilon P$
is $O_b(1+\epsilon P)$, strictly below $P$ for small enough fixed
$\epsilon>0$ and large $P$. If $a=a_r$ and $V_r<1/b$, the upper
line of [LogarithmicError](LogarithmicError.md) is at most
$V_r bP+O_b(\epsilon P+h)$ through clock $bP$, again insufficient.
In each case a positive fraction of all the clock-zero starts in
$[h^2,\epsilon P]$ are permitted for this set and fail. In the
equality case of (10) the deadline for $\mathcal T_h$ is exactly
$bP$. Both proposed hypotheses supply a hit from a permitted input
in $[h^2,h^{12}]$ at clock zero. Absence of all triples at one depth
above the certified nestedness cutoff therefore suffices to rule out
both hypotheses. [ExactLiftAlgorithm](ExactLiftAlgorithm.md) gives
a finite calculation of those triples.

For completeness every nonnegative integer shift $u$ satisfies
$$
 a_{r-u}\le a_r+s(u),
 \qquad V_{r-u}\ge V_r\quad\text{if equality holds in the first bound}.
$$
Translate an upper path at $a_r$ forward by $u$ in clock, keeping
the same heights and using coefficient $a_r+s(u)$. Subadditivity
preserves the upper inequality, and $s(u)\equiv u\bmod D$ changes the
normalized phase by $2^{-u}$. The inverse acts on stable residues.
Apply this to an infinite repeated path of speed $V_r$. In particular
when there are at most two phase sets, the coefficient part of (10)
is automatic by taking $u=1$. These arguments give no converse to (10).

## 6. Wider allowed deficits and a fast outer cell

In Sections 1–4 one may replace the allowed deficit $R_n$ in (3) by
$$
 \widehat R_n=\max(R_n,W-1),\qquad W=L/b,
$$
and the right side of (4) by $\widehat R_k$. Keep the same strict
alternative at depth $k$. This trades more signed inputs for a wider
terminal interval. The waiting bound still suffices and (8) already
implies $\widehat R_n=R_n$ on the tail. For the final two-step
argument take $h$ sufficiently large that $R_h\ge\widehat R_k$,
which is possible at fixed $k$. In fact any fixed deficit less than
$L-1$ may be used in place of $W-1$ in these maxima.

There is a useful simplification at $a=A+1$ for $M=D$ on nonzero
stable phases. Suppose the second part of [SpeedB](SpeedB.md)
applies at coefficients $A+D,A+D+1$ and target $W$. In particular
this holds for sufficiently large $b$ with $-b/3\le-A$ and
$1-A\le b/5+C_0$ and sufficiently large $k$ at that radix.
Both bounds hold uniformly for the whole-cycle upper threshold $A$
in sufficiently large bases. Indeed [EntryExponent, Section 4](EntryExponent.md)
places $1-A$ between $b(\Lambda-\eta_b)-1$ and
$b(\Lambda+\eta_b)$, where $\eta_b\to0$ and
$-1/8\le\Lambda\le1/6$ by [BroadRows](../rivers/BroadRows.md).

* Every input $L-W\le y<L$ at $u=0$ hits $L$ by clock $W/b$.
  Indeed $z=y-DW$ has coefficient $A+D+1$ until leaving $[0,W)$.
  Use SpeedB with $\delta=-A$ and the congruence
  $z-u+A+D\equiv y-u+a-1\bmod D$.
* Every input $-W\le y<0$ in (3) returns to $y\ge0$ by clock $W/b$,
  with no violation of the digit chart. Up to this return put
  $z=W+y=W-1-r$. Formula (2) gives
  $$
   z'=F(z)+A+D+D(n-k)-s(u).
  $$
  The extra term is a nonnegative multiple of $D$ and
  $z-u+A+D-1\equiv y-u+a-1\bmod D$. Thus SpeedB gives the return.
  Its output lies between zero and $Dn+|a|+2$ in the $y$ coordinate
  by (2). Only the remaining passage has to be tested.

More generally take $0\le d\le D$ with $a+d\ge\lceil b/2\rceil+8$.
Every $y\ge dW$ in the nonnegative cell at clock zero hits $L$ by
$L/b+1$. Until that hit put $z=y-dW$. While $0\le z<L-dW$ we have
$s(y)=d+s(z)$ since the leading digits add without a carry. Apply
part 1 of SpeedB at coefficient $a+d$ to target $L$ in $z$,
stopping earlier at $L-dW$. The lower bound keeps $z$ nonnegative.
The same proof works from any fixed later clock $u$ if $y\ge dW+bu$.
These simplifications leave the passage from the smaller positive
inputs to be proved.

The [integer checks](verify_exact_lift_deadline.py) compare (2) and
(7) with the original equation and test the tail reduction for finite
examples. They do not verify (6) or a general choice of $a$.
