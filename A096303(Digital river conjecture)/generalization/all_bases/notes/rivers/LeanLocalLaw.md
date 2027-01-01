# Fixed local digit laws and nearby starts

The [product law](../../lean/Classification/General/PreLawUniform.lean) and
the [nearby meeting theorem](../../lean/Classification/General/PreLawMeet.lean)
are kernel proofs for every $b\ge2$. They require no numerical certificates.

## Statement

Fix an integer $A$ and a starting clock $s$. Start from $x_s=v$ and use
$x_{t+1}=x_t+s_b(x_t)+A-s_b(t)$. For every fixed $n,e$, the first
$n$ observations modulo $b^e$ become jointly uniform on a long interval
of starting values, uniformly in its location. The formal statement
tests any bounded integer function with zero sum on the finite product.
The encoded update truncates negative outputs to zero. For a fixed
number of steps only boundedly many small inputs can be affected.

For each integer radius $K$ and each positive integer $k$, there are
$H,M$ with the following property. On $[a,a+T)$ with $a+T\le b^p$ and
$T>M(p+1)$, at most $T/k$ starting values fail to meet every start
within distance $K$ in the same residue modulo $b-1$ within $H$ steps.
These meetings have equal clocks and ordinary nonnegative inputs.
The proof establishes the fixed-clock statement needed in
[LocalLaunches](../comparison/LocalLaunches.md). It does not assert a
rate for a growing number of observations.

## A carry affecting only the last observation

Write $D=b-1$. Suppose the product law holds for the first $n$ coordinates.
Choose a pair of digit positions starting at $j\ge e$. Require its
two-digit value to be $1$ in the first $n-1$ coordinates and $0$ in
coordinate $n$. Add $Db^j$ to the starting value. Every earlier pair
changes from $01$ to $10$, with no change in the digit sum. The last
pair changes from $00$ to $0D$. Thus the first $n$ low residues are
unchanged and the next residue advances by $D$. This is the
[exact coupling](../../lean/Classification/General/PreLawCouple.lean).
For a fixed pair of positions the ends of the sampling interval cost
a bounded number of points.

The indicator of this pattern, multiplied by $(b^2)^n$ and centered
by subtracting one, has mean zero under the product law. For disjoint
pairs the centered indicators have zero covariance. The same holds for
the translated patterns. The [second moment argument](../../lean/Classification/General/PreLawAverage.lean)
uses arbitrarily many fixed disjoint pairs before sending the sampling
length to infinity. It removes the two indicator weights from the
coupling. Translation of the last residue by $D$ therefore preserves
every limiting average. Since $D$ is coprime to $b^e$, averaging over
all last residues proves the induction step.

## Meeting

The [integer potential](../../lean/Classification/General/PreNearbyEnergy.lean)
on a signed gap $z$ is $|z|+6\mathbf1_{z\ne0}$. On a finite low-digit
window a carry leaving the window is counted as a failure. With a
sufficiently deep window the total potential decreases on every nonzero
gap in the chosen range, after averaging over a uniform input.
[Finite absorption](../../lean/Classification/General/PreNearbyBank.lean)
bounds the failed fraction. The product law transfers this estimate to
the actual orbit. A finite union over the permitted gaps proves the claim.

For the pre-hold argument the [image theorem](LeanImageNet.md)
reduces the density condition to bounded gaps in the input of a finite
sequence of digit additions. [PreLaw](../../lean/Classification/General/PreLaw.lean)
converts that hypothesis to the required sparse exceptional set.
