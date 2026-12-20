# A positive-width interval of bounded growth below the two-digit threshold

We use [the cycle threshold](CycleThreshold.md) and the final-drop argument of [ThresholdReturn.md](ThresholdReturn.md). The logarithmic margin there can be replaced by a positive fraction of the radix. The main change is to allow the upper comparison to rise through several multiples of $b^2$ before proving a return. All constants below depend only on the fixed cycle.

Let $D=b-1$, $M=b^2$, $F(x)=x+s_b(x)$ and let $d_i=D\alpha_i$ describe a fixed nonzero doubling cycle of period $l$. Use the threshold $\theta$ determined by $J(\theta)=1$. The integer $b$ tends to infinity through the allowed residue class.

**Theorem.** There exists $\varepsilon>0$ such that for all sufficiently large allowed $b$ and every integer
$$
 \delta\ge(\theta-\varepsilon)b,
$$
the phase-restricted comparison
$$
 x'\le F(x)+1-\delta-s_b(i),\qquad x_i-i-\delta\equiv d_i\pmod D
$$
has a polynomial bound at every entry size. Specifically, from entries at most $100D$ it stays below $b^3$ and returns to at most $100D$ at every multiple of $M$, if still present. From entries at most $b^r$, $r\ge2$, the peak is at most $b^{3r}$, with return to $b^r$ at every power $b^n$ for $n\ge6r+1$. Arbitrary start times, restarts and cyclic rotations are allowed.

In particular if $\theta-\varepsilon<a<\theta$ and $\delta=\lfloor ab\rfloor$, the exact comparison from $x_0=\delta+d_0$ reaches $b^2$ before time $b^2$ but never reaches $b^3$. Indeed the first crossing follows from Section 4 of the threshold note and the second assertion from the present theorem.

The proof uses the constants
$$
 \kappa=\frac{\theta}{32l},\qquad \gamma=\frac{\kappa}{48l},\qquad
 S=2+\lceil 4/\gamma\rceil,\qquad
 \varepsilon=\min\left\{\frac{\kappa}{16(S+2)},\frac1{100l^2}\right\}.
$$

## 1. Two short estimates

At a clock $i=qb+t$, $0\le t<b$, denote the total constant cost by $A$, so the local rule is
$$
 y'\le F(y)+1-A-t,\qquad y-t-A\equiv d_i\pmod D .
$$
Use $y=t+A+d_i+Dn$, $Z=t+A-n$. The autonomous lower walk for $Z$ and the integral bound on its passage time are (2) and (4) in the threshold note. We use only that $1/V\le l$, the walk has increments at most 5 on $[0,4b]$, and each full period at nonnegative $Z$ adds at least one unit.

**Two blocks from small entries.** Suppose $A$ and $A+1$ are the costs in two consecutive blocks and
$$
 (\theta-\varepsilon)b\le A\le\theta b+o(b).
$$
From entries at most $100D$ the state stays below $M$ in both blocks.

For a fresh entry at $t_0$ in the first block, $Z\ge\theta b+t_0-\varepsilon b-100$. The integral on $[\theta+t_0/b,\theta+1]$ is at most $1-t_0/b$ since $1/V$ is nonincreasing and $J(\theta)=1$. Thus the lower walk would reach $\lceil(\theta+1)b\rceil$ within $b-t_0+l\varepsilon b+O(1)$ steps. Its endpoint after $b-t_0$ steps is at least $(\theta+1)b-5l\varepsilon b-O(1)$. After subtracting $b$ at the seam, the next initial $n$ is at most $5l\varepsilon b+o(b)$. The same upper bound holds for a fresh entry in either block. Over any part of a block with nonnegative $Z$ the increase in $n$ is at most $b-b/l+1$. This keeps $y$ strictly below $M$ in both blocks.

**Dropping one level.** Consider $S$ blocks with costs increasing by one at each seam and lying in
$$
 [(1+\theta-\kappa/4)b,2b] .
$$
Starting at most at $M+100D$ and allowing later entries at most $100D$, the state ends at most at $100D$.

First $y\le M+100D$ throughout. An excess over $M$ up to $100D$ has digit sum at most $D+100$ in its own coordinates and is nonincreasing, since the excess update has cost $A-1$. An entry from below is at most $2D$. In the last $\lfloor\theta b/4\rfloor$ steps of the first block we therefore have $n\le b+102$ and $Z\ge(1+\theta/2)b$. Each increment of $Z$ is at least $2-\epsilon_i$ with $\epsilon_i=\lfloor2\alpha_i\rfloor$. The end count $n$ is at most $b-\kappa b$, so the next scalar start is at least $(\theta+\kappa/2)b$.

The inequality $J(\theta+\kappa/2)\le1-\kappa/12$ and $2l\gamma=\kappa/24$ imply that each subsequent scalar block gains at least $b+\gamma b$ at the least such starting integer. This follows by enlarging the upper integral endpoint by $2\gamma$, then applying the uniform passage-time error. Larger starting values have at least the same gain, since every scalar increment is nondecreasing. Thus the starting $n$ falls by at least $\gamma b-1$ at each subsequent seam. There are enough blocks to force either a negative output or a return below the small ceiling. After any fresh entry the one-block return of the threshold note applies directly. This proves the second estimate.

## 2. Moving the pivot

It suffices to treat $i=qb+t$ for $0\le q<b$. Any higher clock prefix increases the cost and rotates the cycle. Set $C=2000l^4$. If $\delta\ge\theta b+C$, the theorem follows directly from the threshold note. Otherwise let
$$
 R=\lceil\theta b+C-\delta\rceil,\qquad 1\le R\le\varepsilon b+C+1.
$$
For large $b$ we have $(S+2)R<b$.

At a pivot $rM$, $0\le r\le R$, the nonnegative excess $y=x-rM$ follows the local upper comparison with cost
$$
 A=\delta+q-r .
$$
Indeed $s_b(rM)=r$ and $s_b(rM+y)\le r+s_b(y)$. The phase translates as required. Every crossing from below is at most $3D$ by $F(rM-1)=rM-1+(r-1)+2D$ for $r\ge1$. An excursion that ends below the pivot may be followed by a new one, with this same small entry bound.

**First $2R$ blocks.** In blocks $q=2r,2r+1$ use pivot $rM$, in order $r=0,\ldots,R-1$. The first effective cost is $\delta+r$ and lies between $(\theta-\varepsilon)b$ and $\theta b+C$. By the two-block estimate each pair starting at most at $rM+100D$ stays below $(r+1)M$. This supplies the next entry and brings the state below $RM$.

**Middle blocks.** From $q=2R$ keep the pivot $RM$. The effective cost is at least $\delta+R\ge\theta b+C$. The one-block bound of the threshold note keeps the excess below $M$ and returns it to at most $100D$ at each endpoint.

**Last $SR$ blocks.** Use $R$ groups of $S$ blocks. For $r=R,R-1,\ldots,1$, start the group at most at $rM+100D$ and take the lower pivot $(r-1)M$. The effective costs are no greater than $2b$ and at least
$$
 \delta+b-SR-R\ge(1+\theta-\kappa/4)b
$$
for large $b$ by the choice of $\varepsilon$. The second estimate of Section 1 returns the state to at most $(r-1)M+100D$. The last group therefore gives the original small ceiling. If a path begins inside any of these groups, the small-entry case applies from that point.

All peaks are below $(R+1)M<b^3$. This proves the block assertion. The power-floor induction in Section 4 of [ThresholdReturn.md](ThresholdReturn.md) now applies with the same pivot $b^{3r-1}$. In the initial case replace the excess peak $2M$ by $b^3$, still strictly below the pivot. In every translated block the effective cost is at least $\delta$, so the induction and its final return are unchanged. $\square$

The constant $\varepsilon$ is deliberately conservative. The argument gives a sufficient boundedness condition and does not identify the threshold for growth through every power.
