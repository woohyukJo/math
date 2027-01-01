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
in every sufficiently long multiplicative interval. A condition
requiring $Z_h\ge A$ fails to be excluded on at most
$(mu+N_H+AH)/A$ orders below $m$ for $A>0$. For the
[overlap theorem](../../lean/Classification/General/PreChainSelect.lean)
it suffices to have more than this many candidate outer heights
coming from the inner comparison. The finite digit inequalities
and the realization of the inner comparison are separate inputs.
