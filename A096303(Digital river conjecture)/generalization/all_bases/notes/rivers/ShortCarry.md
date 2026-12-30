# Tracking at the same coefficient across a high carry

**Status.** Hand criterion with integer certificates in [short_carry.c](short_carry.c) and [the driver](verify_short_carry.py). It supplies a common early exit and the matching lower bound for the finite-peak threshold on the labels of [FiveSteps](FiveSteps.md).

Fix $11\le b\le31$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $M=b^4$, $B=bM$, $E=b^2$, and an integer $-1\le A\le2$. Take one stable nonzero cycle on the negative lift with representatives $d_i$ in doubling order. Use the ordinary rule
$$
 x(t+1)=F(x(t))+A-s(t),\qquad x(t)-t+A-1\equiv d_{p+t}\pmod D,       \tag{1}
$$
stopping at a negative output. An early exit means the two conditions of [WeightedBridge, Section 1](WeightedBridge.md) for every initial phase on the chosen cycle.

The obstacle to following a lower bound at the same coefficient is the loss of monotonicity at an earlier carry of the actual trajectory. We compare across bounded strips, allow an interruption at a higher carry, and show that the comparison has resumed by the end of its first clock row.

## 1. The finite-peak lower bound

Set $a=A-1$, $H=6D+\max(0,a)$, and $V=H+D$ if $a\le0$, $V=H+2D$ otherwise. For $x\ge0$ write
$$
             F^+(x)=\max_{0\le y\le x,\ y\equiv x\bmod D} F(y).
$$
On a clock word $0\le t<M$ at coefficient $a$ use the progression in (1) with $a$ in place of $A$. Start at the largest admissible input at most $V$. At each input allow a restart up to $H$ by taking the maximum with the largest admissible value at most $H$. Update by $F^+(x)+a-s(t)$. Test every rotation, requiring all clipped inputs in $[0,B-D)$ and the final output at most $H$.

**Claim.** Success implies $c_i\ge A$ on every rotation orbit for the exact thresholds of [ExactFloor](../comparison/ExactFloor.md).

Here are the size details of the [small-pivot argument](RowBarriers.md). At any coefficient $a-\eta$, $\eta\ge0$, the word from the same upper start $V$ with restarts at $H$ returns to at most $V$. When $\eta<V-H$ subtract $\eta$ from the height. The progression agrees, and on nonnegative translated portions use $s(y+\eta)\le s(y)+\eta$. A new translated entry from below zero is at most $a-2$. The peak before translating back is below $B$ since every nonterminal output is bounded by the next clipped input. When $\eta\ge V-H$, the interval up to $V$ is invariant. If $a\le0$, $V=7D$ and $F(x)\le V+D$ on that interval by separating the last row. For $a=1$, $V=8D+1<b^2$ and $s(x)\le D+8\le2D-a$. Thus the peak on the actual rule is below $B+2D$. Clock prefixes subtract their digit sum from the coefficient, so this bound applies to an arbitrary entry up to $H$ at any clock.

For an arbitrary entry bound $X\le b^6/4$, use the pivot $b^6$. No crossing before clock $M$ is possible since $X+MH<b^6$. Each crossing supplies excess at most $H$. The spatial digit at the pivot is paid for by the nonzero clock prefix, and the preceding word argument bounds the excess below $b^6$. Hence the peak is below $2b^6$.

For integral $X>b^6/4$ put $v=\max(16,1+\lceil\log_b(2X)\rceil)$, $Y=b^v$ and $X'=vD+1<X$. Use $m=6$ for $X'\le b^6/4$, or the same formula as for $v$ at $X'$ otherwise. Then for $j=2m+1$,
$$
                 X+(b^j+1)X'<Y,\qquad 2b^m<Y .
$$
For $m=6$ use $v\ge16$ and $j=13$. In the other case $v>36$ and $b^j\le\max(b^{33},4b^5(vD+1)^2)$, which gives the bounds at 36 and then by the ratio at successive integers. Now apply induction as in RowBarriers, Section 2. There is no crossing during the first $b^j$ clocks, and the excess in each later block from $X'$ has peak at most $2b^m$. In the last $2b^m$ clocks the digit cost is at least $(m+1)D-1$ against an excess digit sum of at most $mD+1$ with coefficient at most one. This restores the incoming bound $X'$ at the next block. All phase translations preserve the cycle. The peak bound $2Y=O_b(1+X)$ proves the claim.

The formal proof uses an [upper-word checker](../../lean/Classification/General/PeakCheck.lean) and a [version that skips certified two-digit cells](../../lean/Classification/General/PeakSkipRotations.lean). In the four-digit test the relevant class has indices modulo $\gcd(\ell,b^4)$, even when a physical group is smaller. At base 194, for example, the rows with representatives 1 and 5 have $\ell=96$ and 32 physical groups but only 16 four-digit classes.

The [large-pivot induction](../../lean/Classification/General/PeakLift.lean) in Lean uses the coarser uniform constant $2b^{21}$. It applies to every lower coefficient as well. For the [base-eleven row](../../lean/Classification/General/PeakElevenRow.lean), kernel reduction gives the four final values $56,60,58,54$ at $a=0$ against the ceiling 60. This verifies the peak condition on that row. The lower comparison needed for passage is a separate test.

## 2. A periodic lower bound

Put $\Gamma=4D+\lfloor b/3\rfloor$ and
$$
 G(y)=y+s(y\bmod M)+\lfloor y/M\rfloor,\qquad
 G^-(y)=\min_{y\le z<M,\ z\equiv y\bmod D}G(z).
$$
At each rotation $p$ choose an initial value $Y_p$ with $M-B\le Y_p\le-\Gamma$ and $Y_p+A-1\equiv d_p\bmod D$. Use (1) in signed coordinates on one word starting from $Y_p$. Require inputs $-B<y_i<M$ with the indicated progression and
$$
 \begin{gathered}
 y_i\le\min(M-\Gamma,i+E),\qquad
               y_i\le0\quad(0\le i\le b),\\
 y_{i+1}\le G^-(y_i)+A-s(i),\qquad
           y_M=M+Y_{p+M}.                                          \tag{2}
 \end{gathered}
$$
The endpoint convention concatenates the words. A final test, from $v=M-1-Y_p$, takes clocks $u=M-1,\ldots,0$ in descending order. Use
$$
                            v'=F^+(v)-A-s(u).                       \tag{3}
$$
Require a negative output by the end, with all preceding inputs below $B-D$.

At $t=qM+i$ the translated lower bound is $U(t)=qM+y_i$, using the word of phase $p+qM$. If $x(t)\ge U(t)$ and $x(t)<(q+1)M$, then $x(t+1)\ge U(t+1)$. Indeed with $z=x(t)-qM$,
$$
                 s(x(t))\ge s(q)+s(z\bmod M)+\lfloor z/M\rfloor .
$$
For negative $z$ use $s(q)\le s(q-j)+j$ with $j=-\lfloor z/M\rfloor$. The difference from the lower bound is a multiple of $D$, so (2) applies. This argument compares paths at the very same coefficient $A$.

## 3. When the actual path goes over a higher carry

Suppose $x(t)\ge(q+1)M$ and the comparison is about to fail. Let $k\ge4$ be the highest place where $x(t)$ and $t$ differ, and $Z$ the next multiple of $b^k$ above $t$. Then $Z\le x(t)$ and $\nu_b(Z)=k$. Write $K=Dk$, $u=Z-1-t$. The common parent gives
$$
 x(t+1)=Z+F(x(t)-Z)+1+A-K+s(u).
$$
We have $U(t+1)\le Z-\Gamma$, including a change of word. Hence a loss requires $k\ge5$. It also requires $x(t+1)\le U(t+1)-D$ by congruence. Since $U(t+1)\le t+1+E$, this implies $Z-t\le K+E$.

Watch the actual path until clock $Z$. On portions below $Z$ put $v=Z-1-x$. These are reverse comparisons with
$$
          v'=F(v)-A-s(u),\qquad v-u-A+1\equiv-d_{p+t}\pmod D .      \tag{4}
$$
A fresh entry is at most $K-2-A-s(u)$. At local time $j=t-Z\ge0$ while still below $Z$ we have
$$
                           v'=F(v)+1-K-A+s(j).                      \tag{5}
$$
It suffices to recover to height at least $Z$ at **some** clock $Z+j$ for $0\le j\le b$. At that clock (2) ensures $x\ge U$, and the comparison resumes.

The digit identities used here stay valid by first crossing. Immediately after the loss $x<Z$ with deficit at most $K+b$. While $|x-Z|<b^k$ each absolute change up to local time $b$ is at most $3K+2b$, by subtraction of the shared prefix or complementation just below $Z$. The allowance
$$
             K+b+1+(K+E+b)(3K+2b)<b^k
$$
holds first at $k=5$ for $b\ge11$ and persists since the left side grows at most quadratically in $k$. This proves positivity throughout, including under further falls below $Z$.

**Large carries.** If $K\ge b^4$, apply [BlockPotentials, (8)](../comparison/BlockPotentials.md) to the last reverse portion in (4), with $a=-A$. It gives $v<.975 bK$ at the matched clock. In (5), while $0\le v<.975 bK$ and $0\le j<b$, we have
$$
     s(v)+1-A+s(j)\le D(3+\log_b K)+2<.025K .
$$
The last bound holds at $K=b^4$ and the ratio decreases. Each step decreases a remaining deficit by more than $.975K$. This proves recovery within $b$ steps.

**Shorter carries.** For $5\le k$ and $Dk<b^4$ use the following exact tests. On a proposed interval $i\le k\le j$ write $K_-=Di$, $K_+=Dj$ and $G_0(v)=\max_{0\le w\le v}F(w)$. Start at $v=-1$. For $u=K_++E-1,\ldots,0$ replace
$$
             v\ \gets\ \max(G_0(\max(v,0)),K_+-2)-A-s(u).
$$
This includes all possible fresh entries, even when the loss is much later. In the recovery test (5) replace $F$ by $G_0$ and $K$ by $K_-$. If the remaining bound becomes negative within the allowed steps the entire interval passes. Otherwise bisect it or refine the single order.

In a single-order refinement retain the progression. For each rotation of the phases on the same descending list, a new entry has bound
$$
             K-2-2r-A-s(u),\qquad r=(d_{p+t}-u-A)\bmod D .
$$
Indeed $x(t)-Z$ before the fall has residue $r$, and $F(w)\ge2r$ on that progression for $w\ge0$. At an input with current $v\ge0$ take the maximum with $F^+(v)-A-s(u)$. The two choices have the same output residue. Again allow every fresh entry from any time in the list. Use (5) with $F^+$ during recovery. All the tested orders pass.

## 4. The early exit

Take a target $T=b^h$ with $h$ sufficiently large. The argument applies up to the first attainment of $T$. At any interruption of the comparison we have $Z\le x(t)<T$, so $k<h$ and $T-Z\ge b^k$. Consequently every recovery ends before $T-M$, since $k\ge5$. Thus a path still present without a hit at $T-M$ is attached to the lower bound there. The initial deficit $T-1-x(T-M)$ is bounded by $M-1-Y_p$ at the corresponding rotation and has its residue. By complementation below $T$, while the target is missed its later deficits follow the equality in (3) with $F$ itself. The tested maximum is an upper bound, contradicting a miss through the final clock.

At clock zero or one the lower bound is nonpositive. Allow a first negative output through clock $B$ and otherwise use the comparison. At all clocks from $B$ on, $U$ is positive, and the interruptions preserve positivity. Sufficiently large starts at bounded clocks can be taken above $U$ initially and kept positive through $B+1$ by the finite clock cost. This gives the common early exit with $I=B+1$. It also gives $c_i\le A$ on every rotation orbit by applying it to a fixed sufficiently large entry on the progression and arbitrarily high powers. Together with Section 1 we have $c_i=A$ simultaneously.

## 5. Computing the envelopes

On an interval between successive multiples of $b^3$, $F$ is nondecreasing on a progression of spacing $D$, since adding $D$ without crossing the interval boundary gives at most two carries. The same property holds for $G$ there. On $[-B,0)$ use $G(x)=x+s(B+x)-b$. To compute $F^+$ below $b^6$ it suffices to compare with the last compatible point before the preceding boundary if within $8D$ of that boundary. At distance at least $8D$ the entire earlier range is excluded by $s(x)\le6D$. For $G^-$ use the first compatible point at or after the next boundary when within $8D$. An increase of at least $8D$ cannot lower $G$ since its low digit contribution is at most $4D$ and $\lfloor x/M\rfloor$ is nondecreasing. Both envelope operations preserve the prescribed output residue.

[The program](short_carry.c) searches for the $Y_p$ by traversing the phase cycles of addition by $M$ on the list of rotations, starting with the maximal input at most $-\Gamma$. It clips at the bounds in (2) on the input progression. It then checks all concatenations directly, so the number of search rounds is immaterial. Time and state inputs in the word tests have magnitude at most $B$. The reverse interval maxima are computed by a prefix scan, with arguments checked below $10^7$ and below $b^6$. The short tests use signed 32-bit integers. The graph and the rational estimates for large carries use the separate arithmetic described in BlockPotentials.
