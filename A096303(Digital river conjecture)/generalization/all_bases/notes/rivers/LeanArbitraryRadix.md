# Arbitrary radices in Lean

The classification [through base 256](LeanThrough256.md) is a
separate result. This note records the steps that have no upper
bound on the radix.

## Stable phase cycles

Write $b-1=2^\alpha m$ with $m$ odd. After $\alpha$ simultaneous
steps, equal shifted residues give either the aligned zero case or
the negative of a nonzero stable residue. In the latter case the
[cycle construction](../../lean/Classification/General/RadixLift.lean)
rotates to the least representative and finds the least positive
return $\ell\le m$. No enumeration of cycles is needed. Distinct
phases within one period give distinct representatives.

Let $G=\gcd(\ell,b^\ell)$. The
[stabilization proof](../../lean/Classification/General/RadixGCD.lean)
gives $\gcd(\ell,b^h)=G$ as soon as $2^h>\ell$. Each strict increase
at least doubles the previous divisor. The resulting
[rotation groups](../../lean/Classification/General/RadixGroups.lean)
are exactly the index classes modulo $G$. From any one phase,
fewer than $\ell/G$ additions of $b^h$ suffice to reach any phase
of its group. The quotient $\ell/G$ is coprime to $b$.

## Physical placement

[The reduction](../../lean/Classification/General/RadixPlacement.lean)
has two alternatives. A common height on one prescribed progression
uses the unconditional finite bridge. A height selected by avoiding
finitely many translated exceptional sets uses the local exit law.
Both accept arbitrary nonnegative drifts and allow different arrival
times. The required path estimates at those placements remain
hypotheses above the finite range.
