# Counting large terminal records

This note concerns the fast comparison between the two tables in
[LeanFastMesh](LeanFastMesh.md). Put $D=b-1$, $S=b^h$, $B=bS$ and
let $u=\ell/G$ be the number of phases on the rotation orbit.
The first price is $g$. The next price is $g+1$.

## The partial map

[Vertices at the next price](../../lean/Classification/General/PreGraphCore.lean)
are the observed hits and misses of deficit at most $B/8$ from
ordinary entries with the same linear allowance as the first-price
projection. The clock of entry may vary. Each step records the next
observation one clock cell later. For
$a\le b$, call cut $a$ high if there was a hit of $aB$ by $aS$ or a
miss with deficit at most $B/8$ there.

From the second cut onwards the
[projection](../../lean/Classification/General/PreGraphProject.lean)
of a high observation is a vertex. Two consecutive high cuts give an
[edge](../../lean/Classification/General/PreGraphEdges.lean). A high
cut followed by a low cut is a terminal vertex. The raw observation
is unique even if the output misses by more than $B/8$.

Let $I_j$ be the set of vertices surviving in the image of $j$ steps
and put $K=\lceil 23b/40\rceil-5$. The loss at order $h$ is
$Z_h=|I_0|-|I_K|$. If $m$ distinct terminal vertices belong to $I_k$,
$k\le K$, each belongs to all $I_j$ for $j\le k$. For $j<k$ it
provides no point in $I_{j+1}$. Thus $km\le Z_h$ by
[successive image sizes](../../lean/Classification/General/PreChainLoss.lean).
This proof avoids choosing longest paths in a finite graph.

## The order increment

If a cut $i$ is low, remove $iS$ in time and $(i-1)B$ in space. The
remaining price is $g$. At the original cut the nonnegative part
above the removed height is at most $7B/8$. A later fresh entry has a
linear allowance. Two [kernel-checked tests](../../lean/Classification/General/PreGraphWideTests.lean)
reduce a wide start to an excess of at most
$\lceil 3b/10\rceil S$ through the first cell. The next cut has a
linear upper excess. At the third cut the ordinary
[projection or delay](../../lean/Classification/General/PreGraphThird.lean)
therefore applies. At $nS$, with $n\ge i+3$, the original height
is at most $(i+2+3b/10)B$ or the path continues a first-price
record at the spatial level $(n-1)B$.

Write $N_h=|I_0|$ for the number of vertices at order $h$. In a
witness for a vertex one order higher every cut from 2 through $K+2$
is observed. Either all are high and the vertex is determined by a
member of $I_K$, or an early low cut forces a first-price record.
One such record determines the subsequent endpoint independently
of the cut chosen. There are at most $u$ first-price records by
uniqueness on each phase. This gives the [integer inequality](../../lean/Classification/General/PreGraphTower.lean)
$$
                  N_{h+1}+Z_h\le N_h+u
$$
at all sufficiently large orders.

## Choosing two heights

The [summation argument](../../lean/Classification/General/PreChainBudget.lean)
retains the initial value $N_H$. It produces an order with $Z_h\le u$
in every sufficiently long multiplicative interval. For $A>0$,
the number of orders $h<m$ with $Z_h\ge A$ is at most
$(mu+N_H+AH)/A$. For the
[overlap theorem](../../lean/Classification/General/PreChainSelect.lean)
it suffices to have more than this many candidate outer heights
coming from the inner comparison. The digit inequalities used for this step are described below.

## The outer count and the integer tables

For a failed digit $d$ let $n=b-d-2$. The
[intermediate height estimate](../../lean/Classification/General/PreGraphCost.lean)
gives a terminal record with at least $k$ predecessors in succession,
and a remaining duration $t$ in the interval
$$
                     d-1\le t<d+e+3+3b/10.
$$
Here $e$ is the width parameter from the digit test. At any one mark
the possible durations for the prescribed final phase are congruent
modulo $u$. The [next-hit argument](LeanFastMesh.md) makes the
digit unique once the mark and duration are fixed. If $n_0$ tested
digits all fail and the interval from 2 through the last permitted
duration fits in $B_0$ blocks of length $u$, the [loss bound](../../lean/Classification/General/PreGraphOuter.lean)
is $Z_h\ge k\lceil n_0/B_0\rceil$.

[The generator](emit_window_prices.py) proposes two lists of windows
for each radix. Run it with `--check` to compare the generated source.
[The kernel](../../lean/Classification/General/PrePricesChecked.lean)
evaluates the integer inequalities for 8,989 retained windows and
checks coverage of all 236 base and period pairs on the 742 rows.
For an inner digit $d=i+5$, the two permitted ranges for the reset
height in units of $b^\ell$ are
$$
                [1,J_i],\qquad [b-d+3,b-1].
$$
They contribute a total length of $J_i+i$.
The [packing calculation](../../lean/Classification/General/PrePricesPacking.lean)
includes the rounding losses before the limit in the order is taken.
The smallest difference between the two limiting fractions is
$601/691680$ at $b=132$, $u=65$. Only the strict inequality is
needed by the proof.

The [combined reduction](../../lean/Classification/General/PrePricesSelect.lean)
uses these counts and the loss inequality. The [extraction theorem](../../lean/Classification/General/PreExtractLaw.lean)
supplies signed agreement on the inner intervals with $Z_\ell\le u$.

## Inner words

Use the same two weights at indices five through zero. For two
[aligned six-word comparisons](../../lean/Classification/General/PreInsideSeries.lean),
a high or moderate input at index three on both paths forces agreement.
The lower range of reset heights gives the ordinary meeting at index
one. In the upper range, removing the same leading digit from time
and position leaves three spare spatial cells. This gives a return
before the deadline and the signed meeting at index zero. The
[meeting theorem](../../lean/Classification/General/PreInsideMeet.lean)
covers both ranges.

Otherwise word five supplies a
[terminal graph vertex](../../lean/Classification/General/PreInsideCost.lean).
At a fixed digit $d$ the remaining duration satisfies
$d-1\le t<d+5+3b/10$. The retained depth $k$ satisfies either $k>u$,
or both $2k>u$ and $u-\gcd(u,D)\ge 6+3b/10$.
With $Z_\ell\le u$ the first case is already impossible. The second
allows just one terminal vertex. Change the clock prefix by steps of
$bD$. Among all failures choose the least remaining duration. A
[checked shift](../../lean/Classification/General/PreInsideJump.lean)
decreases this duration modulo $u$ by $\gcd(u,D)$. Any wrap would
leave its allowed interval. Thus [some prefix works](../../lean/Classification/General/PreInsideJoint.lean).
This argument uses a single common final phase throughout.
