# Discrete crossing estimates in Lean

This is a finite-scale version of the harmonic argument in
[CrossingPotential](../comparison/CrossingPotential.md).
The [certificate theorem](../../lean/Classification/General/RadixCrossCertificate.lean)
derives a uniform delay from inequalities between integers.
All arguments are in Lean core. The existence of useful certificates
throughout a proposed base range is a separate question.

## Crossing a spatial cell

Fix a rotation group, a peak floor $D$ and a bound $K(x+1)$ on
exact nonnegative portions at coefficients below $D$. Here $D$ is
a coefficient. Assume the group is preserved by clock shifts
divisible by $b^k$ for sufficiently large $k$.
Use the comparison $x(t+1)=x(t)+s_b(x(t))+A-s_b(t)$.

Write $Q=b^{k+1}$ and $R=b^k$. A parent portion first hits $bQ$
before $(M+1)Q$ and starts at height at most $WQ+E(k+2)^3$.
For each $W\le i<b$, stop at the first hit of $(i+1)Q$ and keep
the last stretch above $iQ$, including equality. The entry excess
is bounded by a constant times $(k+2)^3$ by the one-step digit bound.

Choose an input of this stretch with two leading clock digits
$u,z$. Removing $iQ$ in space and $(bu+z)R$ in time gives the
[exact coefficient](../../lean/Classification/General/RadixCrossCut.lean)
$A+i-u-z$ until the first clock digit changes.
If this is below $D$, advance to the next second-digit boundary.
The excess plus one grows by a factor of at most $K+1$.
There are at most $b^2$ cells. For fixed $b,K,E,A$ the resulting
cubic bound is eventually smaller than $Q$. Thus
[an active input](../../lean/Classification/General/RadixCrossActive.lean)
with $d_i=A-D+i-u_i-z_i\ge0$ must exist before the next hit.

## Children and thresholds

The indices $bu_i+z_i$ are nondecreasing. If $u_i=u_{i+1}$, the
[translated portion](../../lean/Classification/General/RadixCrossChild.lean)
first hits $Q$ strictly before $(z_{i+1}-z_i+1)R$. Its starting
height is bounded by a fixed multiple of $(k+1)^3$.
Call a hit cofinal if it exists with one such fixed multiplier at
arbitrarily high orders. There are only finitely many triples of
level, clock index and digit difference. Choosing the parent order
above the cutoffs for all noncofinal triples gives the
[recurrence](../../lean/Classification/General/RadixCrossRecurrence.lean)
on cofinal hits.

A step from $d$ to $y$ requires a cofinal child at coefficient
$D+d$, from cubic entry height, with clock bound $v+1$ in the
smaller cells and $y+v=d+1$. Let $T_i$ be the least starting
deficit for $i$ steps, capped at $L$. In particular $T_0=0$.
The use of the first hit of the next level allows the row to
start at $W$ itself.

## Integer potential

Take $q\ge1$ and $S$ divisible by $1,\ldots,q$. In the formal
definitions the scale $S$ is called `R`.
For $a\ge0$ put
$$
 F(a)=\sum_{i=0}^{q-1}
 \big(T_{i+1}-\max(T_i,a)\big)_+\frac{S}{\max(1,i)}.
$$
The weight of a group of equal first digits is at most $S$:
if it has $n$ steps then its first argument $A-D+i-u_i$ is
at least $T_n$, so the decrease per step is at most $S/n$.
A change of first digit cannot increase the argument.
For $A\ge D$ and $L+M+1\le b$ this gives
$$
 F(0)\le (A-D+W+M+1)S.
$$
A minimizing run at $T_{i+1}<L$ supplies a child with
$v\le T_{i+1}+1-T_i$. Its terminal argument is at least $b-2$.
For $L+2\le b$ we obtain
$F(T_{i+1})\le (T_{i+1}-T_i+2)S$, also true at the cap.

Write $F_i=F(T_i)$ and $H=\sum_{i=2}^j S/i$. For $1\le j\le q$,
[discrete summation](../../lean/Classification/General/RadixCrossHarmonic.lean)
gives
$$
 S(T_j S+jF_j)+2SH\le SF_0+HF_1+2(j-1)S^2,\qquad
 F_1\le\min\{(F_0+2S)/2,F_0-T_1 S\}.
$$
The code uses the argument $j-1$ for the tail sum.

For any certified lower sequence $\sigma_i\le T_i$, replacing
$T$ by $\sigma$ in $T_jS+jF_j$ can only decrease it.
The [comparison](../../lean/Classification/General/RadixCrossEnvelope.lean)
is proved by telescoping the nonincreasing weights.
It suffices to make the resulting lower bound exceed the upper
bound at $F_0=(U+W+M+1)S$ for the chosen $A-D\le U$.

## Checking the lower sequence

For a unit-price offset $m$ and a calibrated weight $r$,
a positive next threshold $y$ after $x$ is valid if
$$
       r^{m-(y-1)}(1-r^{y-x+1})<1-r^b.
$$
A smaller starting deficit would force a child excluded by this
inequality. The [price argument](../../lean/Classification/General/RadixCrossPrice.lean)
allows an arbitrary cubic entry constant. Each threshold can use
its own rational weight.
The result excludes a hit by clock $Mb^h+(h+1)^3+1$ from height at most
$Wb^h+(h+1)^3+1$ when the target is $b^{h+1}$.
[Crossing.harmonic](../../lean/Classification/General/RadixCrossInputs.lean)
combines the group certificates with the physical entrance argument.

## One template for an unbounded range

[The fixed template](../../lean/Classification/General/RadixCrossTemplate.lean)
uses 24 steps. With $S=5354228880$ its reference thresholds are

$$
\begin{array}{rrrrrrrrr}
0&54&85&107&124&138&150&160&169\\
177&184&190&196&201&206&210&214&218\\
222&225&228&231&234&237&239
\end{array}
$$

The kernel checks the successive inequalities at the reference
ratio $79/80$ with a tail allowance $1/100000$. For integers
$s\ge1$, $80s\le k$ and $12k\le b$, use $r=(k-1)/k$.
Bernoulli's inequality gives $r^s\ge79/80$, and $r^b\le1/100000$.
Consequently the same finite checks apply after
[dilation by $s$](../../lean/Classification/General/RadixCrossDilate.lean).
For a unit-price offset $0\le m\le80s$ one can also
[add $\lfloor m/2\rfloor$](../../lean/Classification/General/RadixCrossRebate.lean)
to every positive threshold. At the first jump this follows by
convexity of the powers on either side of the reference point.
The remaining jumps have unchanged differences.

Let $p$ bound the gap available above the unit price, in the
sense that every speed-$b$ coefficient is at least the unit price
plus $p$. Assume $k(k-1)^p\le k^p$. The
[uniform certificate](../../lean/Classification/General/RadixCrossAllowance.lean)
applies with $t=U+W+M+1$ if either
$$
 5t+6\le588s+4\lfloor m/2\rfloor
 \quad\text{or}\quad
 3t+2\le348s+3\lfloor m/2\rfloor .
$$
Here $U$ bounds the coefficient difference $A-D$, $W$ is the
entry width, and $M$ is the clock bound in units of one cell.
For example $U=M\le58s-2$ and $W\le\lfloor m/2\rfloor+2$
suffice. [The common schedule](../../lean/Classification/General/RadixCrossScale.lean)
takes the speed gap in the sufficient form $p=kt'$,
$k\cdot60^{t'}\le163^{t'}$ and $p\le b$.

There is a [strict gain](../../lean/Classification/General/RadixCrossGain.lean)
even for zero offset. Take $k=80s$, $U=M=56s$ and $W=2$.
The harmonic certificate works and the scalar test fails at
this same weight. For $s=1$ a speed gap of 349 suffices for
every $b\ge960$. This is a comparison theorem. It does not
assert that the actual speed gap on every cycle meets this bound.
