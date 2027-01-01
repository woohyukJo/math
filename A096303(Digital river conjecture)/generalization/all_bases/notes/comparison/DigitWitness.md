# A two-digit witness and a finite test for a common early exit

**Status.** A criterion for every $b\ge128$. Section 7 gives the Lean proof of the common early exit for $128\le b\le256$. It produces an actual common early exit when two finite comparisons pass. We do not assume an exact speed or the existence of a successful launch at a smaller coefficient.

Use $D=b-1$, $B=b^2$, $s=s_b$, $F(x)=x+s(x)$. On a nonzero stable cycle modulo $D$, write $d_{t+1}=2d_t-D\epsilon_t$, $0<d_t<D$, $\epsilon_t\in\{0,1\}$. A path at coefficient $a$ has phase $x(t)-t+a-1\equiv d_t\bmod D$. The exact comparison on ordinary nonnegative inputs is
$$
                       x(t+1)=F(x(t))+a-s(t) .                      \tag{1}
$$

## 1. The two tests

Fix $-b/4\le a\le b/3-1$ and put $A=a+1$. For each initial phase seek a periodic sequence $n_t$ with period a common multiple of $B$ and the cycle length. Write
$$
 \begin{gathered}
          i=t\bmod B,\qquad u=t\bmod b,\qquad
          v=i+1-a+d_t-Dn_t,\qquad U(t)=t-i+v,\\
          -9B\le v-i\le B-22b,\qquad v<B .                         \tag{2}
 \end{gathered}
$$
The first test is
$$
        n_{t+1}\ge n_t-\epsilon_t+
               \left\lfloor\frac{u+1-a+d_t+n_t}{b}\right\rfloor
                +\lfloor v/B\rfloor .                              \tag{3}
$$
All floors here are mathematical floors, including at negative inputs. One may take the largest possible $v$ after each update consistent with (2), and increase the count at the end of the period to return to its initial value. The test is the existence of the displayed **finite** inequalities. We make no claim about termination of any particular search strategy for them.

For $t$ divisible by $B$ write $\lambda(d_t)$ for an upper bound on $t-U(t)=Dn_t+a-1-d_t$ in the chosen witnesses. At each phase $d$ take $J=mB$ with a fixed integer $1\le m<b$. Start $v_0$ at the largest integer at most $J-1+\lambda(d)+B$ congruent to $A-1+J-1-d\bmod D$. Start a second test with this value, then for $j=J-1,\ldots,0$ in order use
$$
                      v\ \gets\ F(v)-A-s(j).                       \tag{4}
$$
Stop as soon as the value is negative, including if initially negative. Require such a stop by the end for every $d$, with all inputs below $b^3$.

**Theorem.** Under (2)–(3), at coefficient $A$ on this cycle all sufficiently large ordinary starts at bounded clocks are positive forever and satisfy $x(t)\ge t-O_b(1+\log(2+t))$. In particular every exact finite-peak threshold $c_i$ on the cycle satisfies $c_i\le A$. If (4) also passes, then the **common early exit** of [WeightedBridge, Section 1](../rivers/WeightedBridge.md) holds at $A$. The second conclusion needs no condition on the sign of $A$.

The first comparison keeps an upper witness near the unit line. In the second we assume an actual miss and bound its final deficits from above. The coefficient increase between them is just one.

## 2. A reverse estimate with explicit constants

We use a form of the weighted estimate behind [ExactLiftOneMore, Section 4](ExactLiftOneMore.md). Take $K\ge b^2$ and a nonnegative portion of
$$
                      z'=F(z)-A-s(j)
$$
on at most $K$ consecutive decreasing nonnegative clocks. From height at most $K+b$ its peak is **below $16bK$**.

Use the potential $V$ of [PhaseCharge, Sections 2–3](PhaseCharge.md) with $r=e^{-1/b}$ and $L=\sum_{d=0}^D r^d$. Only the phase-free part of its one-step estimate is needed. Each gain is at most $e^{(-A-1)/b}r^{s(j)}<1.4r^{s(j)}$. For rows of width $b$ the weights are at most $r^{s(q)}$ on row $q$. On the first $b^n$ rows the total loss from those unmodified weights is at most $E L^n$, where
$$
     0.63b<L<0.64b,\qquad E\le 2/b+9/b^2,\qquad EL<1.33 .
$$
The upper bound on $L$ follows from $L\le(b+1)(1-e^{-1})$. These bounds hold at $b\ge128$.

Take $b^s\le K<b^{s+1}$ and $p=\lfloor K/b^s\rfloor$. The initial potential is at most $L^s+1$, since the initial row index is at most $b^s$. The total clock weight is at most $(p+1)L^s$ by considering low $s$ digits. Thus at every subsequent observation the potential divided by $L^s$ is at most $1.01+1.4(p+1)$. If $z\ge16bK$, the first $16p b^s$ rows have already been passed. Each of the following lower bounds contradicts that estimate.

* When $16p\le b$, take these rows. The lower bound is $16p/e-EL$.
* When $16p>b$ and $4p<b$, take the first $b^{s+1}$ rows. The lower bound is $(1-E)L$.
* When $4p\ge b$, take the first $4b^{s+1}$ rows. The lower bound is $(4e^{-3/b}-EL)L$.

This proves the reverse estimate, including a portion ending at its peak. The proof of PhaseCharge, (7), used here with its factor $1-0.45X$ replaced by one, does not require the phases of (1).

## 3. One unit of tracking

The witness $U$ is an ordered upper path at $a$ whenever its inputs are nonnegative. For $t=qB+i$ use the signed digit $S_2(v)=s(v\bmod B)+\lfloor v/B\rfloor$. Since $v<B$ and $qB+v\ge0$,
$$
           s(qB+v)\ \ge\ s(q)+S_2(v).
$$
Indeed removing $k$ from the prefix can lower its digit sum by at most $s(k)\le k$. Formula (3) is exactly the upper update $U(t+1)\le U(t)+S_2(v)+a-s(i)$ by the two-digit expansion of $S_2$. In particular $U(t+1)-U(t)\le3b$, even on the auxiliary negative part of the witness.

At coefficient $A$ take an actual path $x$ with the same phases as $U$. We follow $U-x\le B$. While $0\le x\le U$, subadditivity and the common residue give
$$
        U'-x'\le F(U-x)-1\le B
$$
since $U-x\equiv1\bmod D$. In the other order use [ExactLiftOneMore, (2)–(3)](ExactLiftOneMore.md). A first loss of this bound on an update must have
$$
 \begin{gathered}
      U=Y-1-z,\qquad x=Y+w,\qquad z,w\ge0,\qquad
        k=\nu_b(Y)\ge b+4,\qquad K=Dk,\\
                       F(z)+F(w)\le K-3-B-D .                       \tag{5}
 \end{gathered}
$$
Here $\nu_b$ counts trailing zero digits. If $t\ge Y$ then $t-Y\le9B$ by (2). Since $s(x)\ge s(Y)$, the output satisfies $x'\ge Y+A-s(t-Y)\ge Y-4b$ while $U'\le Y+3b$. This excludes a loss.

Consequently $t<Y$ and $Y-t\le K$ by (2) and (5). Until clock $Y$ each fall below $Y$ has entry deficit $Y-1-x\le K+b$ by $s(t)\le s(Y)-1+K$. On the lower side use the reverse rule of Section 2 with $j=Y-1-t$ by complementing the $k$ low digits. This bounds the deficit by $16bK$. The two charts are valid by first crossing. Indeed on either side before the cut a single increase is at most $2K$, so the excess stays at most $K+2K^2$, and both bounds are smaller than $b^k-1$.

At clock $Y$ a remaining deficit $v=Y-1-x$ has the following update at local clock $i\ge0$ until it becomes negative:
$$
                        v'=F(v)+1-K-A+s(i) .                        \tag{6}
$$
For $v\le16bK$ we have $s(v)\le0.05K$, since $1+\log_b(16b^2 k)<0.05k$ for $b\ge128$, $k\ge b+4$. Also $s(i)\le2D$ through $20b$. Thus (6) decreases the deficit by more than $0.9K$ per step until return. By time $Y+20b$ the state is at least $Y$ at some clock at or after $Y$. At that clock $U\le Y+20b+B-22b<Y+B$, so tracking has resumed. All positions during this recovery are strictly positive. If $Y$ is strictly below an as yet unattained power target $P$, then $P-Y\ge b^k$. In particular every such recovery ends before $P-mB$.

For sufficiently large starts from a bounded set of clocks, maintain positivity up to clock $12B$ or the last starting clock plus $12B$, whichever is larger, by the elementary bound on clock costs. Take the initial heights large enough also to have $x\ge U$ there. From then on an attached position is positive by (2), and the recovery argument covers all intervening clocks. During a recovery $Y-t\le Dk$ before the cut, $k\le\log_b Y$, and the deficit is $O_b(k)$. Thus $x(t)\ge t-O_b(1+\log(2+t))$ everywhere beyond this initial interval. In particular peaks from a fixed floor are unbounded on each orbit, proving $c_i\le A$.

## 4. Getting an early exit, including from small inputs

Start at clock zero or one at any nonnegative height. Assume no negative output by clock $12B$. The witness has a last negative input before that clock, or is nonnegative throughout from the start. In the first case attach on the next input since $U$ there is at most $3b$. In the second case $U$ at its very first clock is at most $B$ by (2). Thus tracking applies from the chosen input, even if the exact height is small. Up to $12B$ positivity of the actual path is given and beyond it Section 3 supplies it. This also proves the required large-start assertion from any of clocks zero through $12B+1$ by attaching after those bounded clocks as in Section 3.

Suppose now there is no hit of $P=b^h$ by clock $P$. By (5) every recovery uses a level $Y\le x<P$, so at $t=P-J$ the path is attached. For the phase $d$ there its deficit $v=P-1-x$ is at most the initial ceiling in (4), with the indicated congruence. At any of the remaining inputs use $j=P-1-t$. Since $P$ is a power the update on deficits is exactly (4). On a fixed progression modulo $D$, $F$ is nondecreasing below $b^3$. Indeed adding $D$ without reaching $b^3$ uses at most two carries, and the change of $F$ is $2D$ minus $D$ per carry. All the deficits after one step still agree in residue by the phase rule. Thus (4) is a true upper bound until it becomes negative, contradicting the assumed miss. This gives the two clauses of the common test with $I=12B+1$. The hit on a nonzero label has positive lead at large orders by [ThirdPassage, Section 4](ThirdPassage.md) for polynomial starts.

## 5. Certifying a lower bound on the finite-peak thresholds

Here is a separate short test at $-b/2\le a'\le b/4$. Put $H_0=25D$, $V=28D$. On a word of length $B$ or $bB$ at $a'$ start with bound $V$. At each clock allow a restart up to $H_0$. Take the largest nonnegative input within the bound (enlarged to $H_0$ if necessary) on its phase progression and update (1) at $a'$. Require the peak below $b^3$ and the output bound at the end at most $H_0$. Test every initial phase. As above, this is an upper comparison since $F$ is nondecreasing on the progression in the indicated range.

**Lemma.** This test gives $c_i\ge a'+1$ for all the orbits in the cycle.

First, on a word with coefficient $a'-\delta$, $\delta\ge0$ integral, the weak return bound $V$ holds and all peaks are below $b^4$. If $\delta\ge3D$, $V$ itself is invariant since $s(x)\le2D$ there. Otherwise use $y=x-\delta$ on nonnegative excesses. The phase agrees with that at $a'$, and
$$
                y'\le F(y)+a'-s(t)
$$
by $s(y+\delta)\le s(y)+\delta$. From $x<\delta$ a fresh nonnegative $y'$ is at most $a'-2\le H_0$. The original starts and restarts fit the bounds on $y$ as well. Thus $x$ returns below or at $H_0+\delta\le V$. A higher clock prefix only subtracts from the coefficient and rotates the phase on the cycle. Concatenation proves this bound from floor $H_0$ at arbitrary clocks, at all coefficients at most $a'$.

In a word of length $bB$ one may accordingly skip a string of whole $B$-cells once the current bound is at most $V$ and their coefficients are at most one already certified on the shorter word. Resume at $V$ for the final cell and check its stronger return to $H_0$ directly. The skipped peaks still fit below $b^4$ and the same argument with $\delta$ applies to this long word with this larger allowance. More precisely the shifted long word from $x$ first compares $y$ with the long word at $a'$ including **all** skipped cells. Its bound is below $b^3+3D$ there by the short test with a decreased coefficient. Thus the extra shift of $x$ still keeps it below $b^4$.

To extend to linear peaks at arbitrary floors use the pivot argument of [UpperDigit, Section 3](UpperDigit.md). We include constants as the small-word allowance has changed. For an integral floor $H>25D$ take
$$
               l=1+\max(10,\lceil\log_b(2H)\rceil),\qquad Y=b^l .
$$
We claim the peak is at most $2Y$. The crossing from below $Y$ has excess at most $H'=(l+1)D<H$. On this excess in any block of $b^j$ clocks other than the first the coefficient is at most $a'$ after both translations. Use
$$
  m=\begin{cases}
       4 & l\le24,\\
       1+\max(10,\lceil\log_b(2H')\rceil)& l\ge25 ,
     \end{cases}
               \qquad j=2m+1 .
$$
The small-floor bound or induction gives peak at most $2b^m$ for this excess. No crossing is possible during the first block since
$$
                 H+(b^j+1)(l+1)D<Y,\qquad 2b^m<Y .
$$
For $11\le l\le24$ use $j=9$ and $H\le Y/2$. For $l\ge25$ use $b^j\le\max(b^{23},4b^5(l+1)^2D^2)$, first at $l=25$ then by increments. During the last $2b^m$ inputs of a later block the low clock cost is at least $(m+1)D-1$, whereas the excess digit sum is at most $mD+1$. Hence a continuing excess decreases by at least one per step, and only a fresh crossing can be left with a positive value at the next block start, at most $H'$. The translations are valid up to the bounds just established by first crossing. This completes the induction. Since $Y=O_b(H+1)$, [ExactFloor](ExactFloor.md) proves the lemma. $\square$

## 6. Certificates

For $128\le b\le256$ the [C99 test](verify_digit_witness.c) reports, on each nonzero cycle, the base, least representative, period, certified common lower bound for the $c_i$, upper bound from (3), common early coefficient $C$ from (4), and the lower bound using only the short word. The upper witness and the terminal comparison use $m=6$ in (4). For a period of length $\ell$ there are $\gcd(B,\ell)$ distinct sequences of phases at $B$-cell origins. The verifier checks each starting rotation modulo this gcd and uses $\ell/\gcd(B,\ell)$ consecutive cells. Translation by whole cells supplies every other rotation. The integer count formula is checked against $S_2$ directly on the retained witnesses. The initial and final counts need only permit the inequality on return to the start of the period.

The searches use fixed limits. A failed candidate is never used to infer an inequality about a threshold. All the reported bounds are rechecked at the printed coefficients. The arithmetic, including the period rotations, is independent of the physical drift.

The [secondary checks](verify_digit_witness.py) include the two signed charts at a large carry, the exact phase and digit updates, the constants, and a check of the cycle inventory if the C output file is supplied. All 742 nonzero cycles in this range admit a common early coefficient from these tests. The certified values of $C$ range from $-17$ to $4$. The third clock digit improves the lower bound in 655 cases. The largest difference between $C$ and the certified lower bound for $c=\min_i c_i$ is 14.

The original finite comparisons use C integer operations on the indicated words. The unbounded-order conclusions use Sections 2–5.

## 7. Lean verification of the early exit

For $128\le b\le256$ the [generator](emit_witness.py) retains just one signed height at each cell origin for each phase. The [Lean check](../../lean/Classification/General/WideWitnessEval.lean) starts at each of these heights. It follows the local recurrence at $A-1$, checks the admissible strip, verifies the lower bound at the next origin and tests the final deficit at $A$. The [coverage proof](../../lean/Classification/General/WideWitnessCover.lean) matches the rows and their phases to the timing data. The C search supplies candidates. Only the Lean tests enter the theorem.

The [tracking proof](../../lean/Classification/General/WidePivot.lean) uses both congruence gaps at a first loss. For the actual height $x$ and the witness $U$, the input gap satisfies $x+1-U\ge b-1$ and the output gap satisfies $U'-x'\ge b^2+b-1$. Together they force a carry of order at least $b+4$. [Recovery](../../lean/Classification/General/WideRecover.lean) and the [terminal comparison](../../lean/Classification/General/WideFinish.lean) then give the early exit for arbitrary sufficiently large orders.

[CommonExit](../../lean/Classification/Native/CommonExit.lean) combines this with the proof through base 127. Its finite tests use `native_decide` and depend on `Lean.ofReduceBool`. The [reproduction script](../../lean/check-early.ps1) accepts `-Refresh -Jobs 2`. The early exit is independent of the [pre-hold conditions](../../lean/Classification/General/PreReduce.lean) still needed for coalescence in this range.
