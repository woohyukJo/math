# The large-base criterion and the earlier reductions

Take $D=b-1=2^\alpha m$ with $m$ odd. Fix an external drift $e\ge0$ and a doubling cycle $\mathcal R$ of $x+e\bmod m$ of length $\ell$. The goal is one meeting class under $T_e(x)=x+s_b(x)+e$, allowing different step counts. The [current proof candidate](../rivers/AllLargeBases.md) handles all sufficiently large integer bases. A numerical lower cutoff and a treatment of every remaining base are still missing.

### The current long-period argument

1. [NestedHolds](../rivers/NestedHolds.md) uses both widths in [PositiveWraps](../rivers/PositiveWraps.md). Choose an interval of heights where almost every tested block in a failing path would supply an ordinary comparison just below a power. [FastReduction](../rivers/FastReduction.md) gives the two observations and the table placement.
2. Such an observation would force a large unsuccessful input at the first coefficient $g$ for speed $b$. The stabilized records of [FastRecords](../comparison/FastRecords.md) guarantee at least one source of successful inputs on an orbit encountered by the failed path.
3. [ThreeCrossings](../rivers/ThreeCrossings.md), using only its larger digit here, and [FastTransfer](../rivers/FastTransfer.md) give an exact translation at clock one after a larger cut. [ReverseFastTransfer](../rivers/ReverseFastTransfer.md) uses positivity at speed one to reverse this transfer for a prescribed failed input at $g$. A whole interval of failures would follow. The next orders may be chosen in a prescribed progression, so repetition contradicts the source of successful inputs.
4. [AllLargeBases](../rivers/AllLargeBases.md) combines this with the shorter-period argument and the zero label. The implication is a hand argument. The sections below describe estimates and alternative reductions developed before this step.

**Short periods and an earlier density theorem.** [CoefficientSweep](../rivers/CoefficientSweep.md) gives $N_e(\mathcal R)-1\ll(\ell\log b/b)^2$ and hence one meeting class for $\ell\le c b/\log b$ with some absolute $c>0$. This includes every bounded period once the base is sufficiently large. Summing gives at most $O((\log b)^2)$ classes in excess of the number of labels. The full criterion follows on a density-one set of bases by the normal order of the Carmichael function. Large orders of two modulo the odd part of $b-1$ remain possible. No Lean check of this argument is claimed.

### How the finite comparison enters

1. [AdjacentVisits](../rivers/AdjacentVisits.md) counts distinct visits required by a physical path avoiding the final list. [GridTransport](../rivers/GridTransport.md) transfers that lower bound to the eventual grid rank at one coefficient and then to every coefficient in a later band.
2. [FiniteHarmonic](../comparison/FiniteHarmonic.md) bounds passage times at specified orders. [FiniteFastAgreement](../comparison/FiniteFastAgreement.md) places the collisions that force uniqueness inside towers of bounded height. [FiniteLayers](../comparison/FiniteLayers.md) starts at a finite lower endpoint and charges deletions of records even when their last occurrence is unknown.
3. [FiniteRepeated](../rivers/FiniteRepeated.md) bounds a sum of exceptional pairs on finite order intervals. [FiniteGrid](../rivers/FiniteGrid.md) bounds the eventual rank by a composition of two maps at such an order.
4. At that order a constant increase in coefficient controls every adverse carry, by [ExactLiftMargins](../comparison/ExactLiftMargins.md). The sum of widths telescopes over coefficients, so one composition has rank $O(\ell/(\Xi+\Lambda)^2)$. [PhaseBridge](../rivers/PhaseBridge.md) joins the listed visits at suitably chosen heights. The remaining count gives the bound above.

[CenteredDigits](../comparison/CenteredDigits.md) and [PowerCopies](../comparison/PowerCopies.md) give a separate interpretation of the eventual ranks by integer trajectories on a common clock. They are not prerequisites of the coefficient sweep.

### Earlier bounds and first offsets

[PeriodBound](../rivers/PeriodBound.md) gives
$$
       \sup_{e\ge0}N_e(\mathcal R)\le\ell,\qquad\sup_{e\ge0} N_e\le m
$$
for all sufficiently large integer bases, where $N_e$ counts meeting classes on all labels. [DenseTables](../rivers/DenseTables.md) gives the same bounds on first offsets at $b^k$ from permitted starts below $b^{k-1}$ for $e\le k^{1-s}$, $s=(\log\log b/\log b)^{1/3}$ and sufficiently large $k$ at the given base. The constrained minimum rank of [TileRanks](../rivers/TileRanks.md) divides $\ell$ and bounds the class count on a label. This still allows several classes on a nonzero label.

[AllLinearDrifts](../rivers/AllLinearDrifts.md) allows $0\le e\le k-(b+1)\log_b k-6b$ at the cost of the larger total bound $m+o(m/\log b)$ on first exits. At fixed $e$, [QuadraticWindows](../rivers/QuadraticWindows.md) places that many possible visits in an interval immediately after $X$ of length $O_{b,e}(X^{1-1/b}(\log X)^{1+1/b})$ for all starts through $X$. On many intervals the necessary and sufficient length for the stated allowances is of order $(\log X)^2$.

The earlier steps are [FiniteClasses](../rivers/FiniteClasses.md) for uniform finiteness and [LinearClasses](../rivers/LinearClasses.md) for an $O(m)$ bound. [RadixCount](../rivers/RadixCount.md) permits a choice of how many whole blocks to use. [NearPhaseCount](../rivers/NearPhaseCount.md) restricts the index of a lost record using the position needed in the next block. [WitnessTransport](../comparison/WitnessTransport.md) and [TypicalRadices](../rivers/TypicalRadices.md) yield the quantitative upper bound $m(1+O((\log b)^{-1/2}))$ on a density-one set of bases.

The step to all bases uses two distinct rotation thresholds. [RotationStep](../comparison/RotationStep.md) and [UnitFront](../comparison/UnitFront.md) locate $\Xi$ for speed $b$. Write $-\Lambda$ for the limiting normalized coefficient at speed one. For $a/b$ strictly between them, away from the endpoints and with the cycle condition of [PassageExponent](../comparison/PassageExponent.md), the time from a small admissible height to $P=b^h$ is
$$
              (P/b)\ b^{(\Xi-a/b)/(\Xi+\Lambda)+o(1)} .
$$
[Interpolation](../comparison/Interpolation.md) gives the faster direction of the estimate by using the time left in a clock period to cover a partial spatial interval. [RelativeFront](../rivers/RelativeFront.md) controls the width of the interval of possible exceptional positions even if it approaches zero. When counting a terminating chain, its length and the number of possible final indices then carry the same small factor. This removes the common-divisor condition in [AllRadixCount](../rivers/AllRadixCount.md). For the further logarithmic saving, [WeightedBoost](../comparison/WeightedBoost.md) forces any fixed multiple of speed $b$ at a coefficient of order $b^2/\log b$. [ShorterShifts](../comparison/ShorterShifts.md) uses successive one-digit shifts to cut the required carry order to $O(b/\log b)$. This reduces the number of preceding orders that can contribute large deficits in [LogarithmicCount](../rivers/LogarithmicCount.md). Finally [NormalizedRuns](../rivers/NormalizedRuns.md) counts the whole exceptional run. Adding the block number times $P/b$ to each terminal depth gives an index multiplicity of at most three. Counting the union of relative deficits before averaging over the length after the run gives the absolute additive error in ConstantExcess.

[SimultaneousCoverage](../rivers/SimultaneousCoverage.md) first gave a positive lower density for bounded periods. [FastPulse](../rivers/FastPulse.md) charges short delays to the final period before the hold. Combining this with [LongHarmonic](../comparison/LongHarmonic.md) in DenseTables gives a lower density of $1-O(s/\log\log b)$ for regular heights on each label of any period. [ResetWindows](../rivers/ResetWindows.md) restricts the exceptions that need the second layer. [SaturatedRanks](../rivers/SaturatedRanks.md) shows how attainment of a finite rank bound forces permanent partitions at all larger drifts. In particular for a period of two one can test two bounded representatives at an unbounded sequence of specified drifts.

[LinearRows](../rivers/LinearRows.md), [WideLinearRows](../rivers/WideLinearRows.md) and [SuccessiveRows](../rivers/SuccessiveRows.md) use the same speed-$b$ estimates for a single ordinary drift. [FrontRows](../rivers/FrontRows.md) extends the row test to almost all drift residues on every nonzero label. [SplitRows](../rivers/SplitRows.md) moves the change of time correction into the row. [PowerRows](../rivers/PowerRows.md) gives a power saving in the uncovered fraction for long periods. [RowTuples](../rivers/RowTuples.md) counts the tuples that can avoid all such comparisons. [PulseProfile](../rivers/PulseProfile.md) gives the trajectory and a lower bound on meeting times for the separated starts. [FiniteSpeedB](../comparison/FiniteSpeedB.md) gives a finite height bound and [ZeroExit](../rivers/ZeroExit.md) gives a common visit before the next power for zero-label starts up to a power at fixed drift and large exponents. [ExitDigits](../rivers/ExitDigits.md) derives a restriction on pairs of distinct exits simultaneously over a range of digit positions. [LinearExits](../rivers/LinearExits.md) bounds the full finite exit image by $O(m)$ for fixed drift and all sufficiently high powers. [ExitStream](../rivers/ExitStream.md) gives the corresponding infinite test. By [SmallerDrifts](../rivers/SmallerDrifts.md), a counterexample forces the same pair to survive at every drift in a progression extending down to a fixed starting value.

## What the newer estimates resolve

| Question | Result | Remaining issue |
|---|---|---|
| Does a fastest limiting line for the exact rule describe an individual infinite path? | [ExactAttainment](../comparison/ExactAttainment.md) realizes it in every allowed phase. [AlignedDeficits](../comparison/AlignedDeficits.md) gives error $O_b(\log t)$. | Its speed can only be asserted to be a power of $b$. Equality to one is a separate question. |
| How precisely can the first unit coefficient be located? | [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) leaves three consecutive candidate integers. [UnitTrials](../comparison/UnitTrials.md) approaches the true value from below with at most two changes. | A long run of unchanged estimates gives no general stopping test. |
| Can the early tables in a lead test actually be determined? | [TerminalTables](../comparison/TerminalTables.md) gives a terminating procedure on an explicit interval of coefficients above the bracket. | The resulting leads are not known to force enough collisions. |
| How many consecutive heights can implement the same prescribed mergers? | [NestedPlacements](../rivers/NestedPlacements.md) gives runs of length $\gg_b\log H$ and a high proportion of usable orders over intervals of length $\asymp_b(\log H)^2$. | Coverage at some height in such an interval is unproved. |
| Where can an exceptional trajectory enter a block? | [HarmonicRuns](../rivers/HarmonicRuns.md) and [HarmonicHolds](../rivers/HarmonicHolds.md) determine the normalized depth in the open harmonic intervals on every nonzero cycle by [UniformHarmonic](../comparison/UniformHarmonic.md). | A vanishing interval in normalized units can still contain many integers. |

All of these are hand arguments. A finite computation with an unspecified large-base cutoff is not a certificate for a particular numerical base.

### Two quantitative scales

Set $L=\log b$, $P=b^h$, $Q=P/b$. Use the normalized measure on any nonzero negative stable lift. Put $\beta=\Xi+\Lambda$ and $K=\beta b/L$ with $L^{-2}\ll\beta\le2/3$. [LagGain](../comparison/LagGain.md) and [RelativeSpeedB](../comparison/RelativeSpeedB.md) control the errors relative to $\beta$ even when it tends to zero. Write $T$ for first passage through $P$ starting at fraction $\theta$ at clock zero in the comparison. In the range of [UniformHarmonic](../comparison/UniformHarmonic.md), let $x=(a-a_0+b\theta)/K$ be bounded and separated from one. The height tends to infinity first. Then
$$
 \begin{array}{ll}
    T/P=1+o(1)&(x<1),\\
    T/(KQ)=(1+H_k-x)/k+o(1)&(H_k\le x\le H_{k+1},\ x>1),
 \end{array}\qquad H_k=\displaystyle\sum_{i=1}^k1/i .
$$
The sharp leading constant in the simultaneous allowance on coefficient, entry and time is $2/3$ in units of $K$. Away from the separating depth, the first exit of a physical block can be tested again at a smaller spatial power. [RepeatedCells](../rivers/RepeatedCells.md) and [HarmonicGrid](../rivers/HarmonicGrid.md) bound the mean number of remaining exceptional offsets there by $O(\ell/L)$. This last mean estimate uses $\beta$ bounded below and excludes the separating window itself.

For the full list through the block at $C$, [HarmonicSteps](../rivers/HarmonicSteps.md), [GridDescent](../rivers/GridDescent.md) and [SeparatingStates](../rivers/SeparatingStates.md) allow the separating window. [UniformGrid](../rivers/UniformGrid.md) gives $o(K\ell)$ distinct first offsets at **every** sufficiently large order on all nonzero cycles. The grid error becomes $O(\ell/(L\beta^2))=o(K\ell)$, which suffices for the recursion with four visits and at most three parents. Averaging over the possible lengths after this list gives the estimate for near-linear drifts in AllLinearDrifts.

For the higher coefficient $aL/b^2\to c>0$, [HigherSpeed](../comparison/HigherSpeed.md) gives $T/Q=(1-\theta)e^{-c}+o(1)$ without a phase condition. [TightSpeed](../comparison/TightSpeed.md) gives the first correction even when $a/b\to\infty$ and $aL/b^2\to0$. The signed application in [LagThreshold](../comparison/LagThreshold.md) identifies the fraction of negative inputs allowed for bounded deadline errors as $\alpha^b e^{o(b)}$ when $\alpha=A/b-\Xi$ stays in a compact subinterval of $(0,1)$. [OneGapSynchronization](../comparison/OneGapSynchronization.md) merges inputs within a single surviving scale. [OneGapRecursion](../comparison/OneGapRecursion.md) compares consecutive scales. Distinct scales can still give different positions at the first deadline even at the same phase.

### Varying the power of the physical cut

Write $P=b^h$ and take cuts $P^2 b^i$ with $10\log_b(h+2)\le i\le\lambda\sqrt h$, $0<\lambda<\sqrt{2/D}$. Under drift $P-Dh-a_0$, [CriticalExits](../rivers/CriticalExits.md) permits an exit outside the two specified row windows at most once per path. The same holds at coefficient $a_0+1$ for a density-one set of heights by [OneAboveExits](../rivers/OneAboveExits.md). The proof uses [SurvivorRecursion](../comparison/SurvivorRecursion.md) and [LifetimeWindows](../comparison/LifetimeWindows.md) to control the comparison after removing the leading clock digit. At $a_0+2$, [StartingClocks](../comparison/StartingClocks.md) and [TwoAboveExits](../rivers/TwoAboveExits.md) bound the number of **consecutive pairs** of such exceptions for typical heights. A path with many nonconsecutive exceptions is still possible under those estimates.

## Two distinct issues

At a multiple $Y$ of $P^2$, $P=b^h$, the two tasks are to bring every older orbit to one of a few prescribed positions and to merge those positions. There is an unconditional solution of the second task **if all the prescribed positions are early** and the exponent can be chosen as required in [PhaseBridge](../rivers/PhaseBridge.md). They have the form
$$
                     Y-\tau P-1-w,\qquad 1\le\tau\le T,\quad 0\le w\le W ,
$$
where $T,W$ are fixed after choosing the base and label. The same placement works for all eligible pairs. Its heights may be chosen in any fixed arithmetic progression. This does not imply they meet an arbitrary set of positive lower density.

Inside the block before $Y$, with prefix contribution plus $e$ equal to $P-Dh-C$, the depth $x$ on the nonnegative side follows
$$
         x(t+1)=x(t)+s_b(x(t))+C-s_b(t).
$$
A first output $P+w$ at clock $P-\tau$ is precisely the early position above. The original river remains at drift $e$ throughout. The comparison uses the **negative** of the physical label.

## Which coefficient is meant?

On the stable lift of the negative label modulo $D$, partition the phases into the orbits $\mathcal P_r$ of a sufficiently high power-of-$b$ clock shift. The index $r$ advances by one at a repetition. The number of sets is the largest divisor $g$ of $\ell$ supported on primes dividing $b$.

| Symbol | Definition and status |
|---|---|
| $a_0$ | The ordered upper threshold on the whole stable lift. [GrowthEquivalence](../comparison/GrowthEquivalence.md) gives a terminating search using inequalities. |
| $a_r^{\rm part}$ | The corresponding threshold on one rotation set. In the conditional exit argument it can equivalently be taken modulo $m$ under the exit hypothesis there. |
| $a_{*,r}$ | First macroscopic coefficient for the exact comparison. By [CriticalLaunches](../comparison/CriticalLaunches.md) the maximal speed is attained on a set of natural density one in each fixed phase progression for sufficiently large $b$. |
| $d_r,\ p_r$ | Finite lower bounds for $c_r$. The first uses the ordered tests of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md) and the second refines it by at most three further orders in [TerminalTables](../comparison/TerminalTables.md). |
| $c_r$ | The first integer admitting an infinite **exact** comparison on $\mathcal P_r$ with $x(t)/t\to1$. [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md) proves existence and one recurring terminal record per tag, without an effective stabilization index. |
| $C$ | The chosen terminal coefficient $1-\lfloor b(\Lambda-\eta_b)\rfloor$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md). The existing lower bound at this coefficient supplies the early exits, also for signed entries. |

On the stable lift $a_0\le a_r^{\rm part}\le c_r\le C$ and $\Delta=C-a_0\le2b\eta_b+1$. Also $a_r^{\rm part}\le a_{*,r}\le c_r$ and $d_r\le p_r\le c_r\le d_r+2$. These last bounds compare finite ordered near hits with true unit speed. They do not identify $d_r$ with the ordered growth threshold. The estimate for $\Delta$ is small relative to $b$ but can be large as an integer. In particular it does not give $C-c_r\le1$.

## Sufficient routes

1. **Early exits at the separate thresholds.** [RaisedCoefficient, Section 5](../rivers/RaisedCoefficient.md) proves coalescence under the exact early exit hypothesis of [RepeatedPassages](RepeatedPassages.md) at each $a_r^{\rm part}$. The thresholds can differ. Raising the coefficient used at the end removes the extra positive offsets of the older placement in [PhaseBridgeSeveral](../rivers/PhaseBridgeSeveral.md).
2. **Exclude a run of exceptional phases.** [RecordRuns](../rivers/RecordRuns.md) gives a necessary sequence of phases for any failure of the entry argument. One can choose their order to be a single cycle. A phase in that sequence must have $C>c_r$, have an early record at $c_r$ and admit arbitrarily large unsuccessful clock-zero starts. A miss is ruled out by [RecordLaunches](../comparison/RecordLaunches.md). The run must have length at least $J_*-\Delta-3$ with $J_*$ from [ExponentialGrid](../rivers/ExponentialGrid.md). This gives a separate route to coalescence without assuming exact exits at $a_r^{\rm part}$.
3. **Use many admissible heights.** [RankIntervals](../rivers/RankIntervals.md) replaces the prescribed heights by positive lower density and a condition on differences of early leads. Its common first-exit image permits a different drift choice for each candidate pair using [IntermediateLag](../rivers/IntermediateLag.md). [HeightDensity](../rivers/HeightDensity.md) proves the density condition under $C-c_r\le1$ for all $r$ and the indicated period conditions. [TableIntervals](../rivers/TableIntervals.md) then lets several choices of terminal coefficient act on a single ordered rank test. [HalfCell](../rivers/HalfCell.md) removes the extra period hypotheses and needs just one orbit with gap at most one or no early record in each specified long string. [LeadGraph](../rivers/LeadGraph.md) applies every available lag to the same set of exits and includes equality with the difference of leads. DenseTables supplies the coverage hypothesis for every period at sufficiently large bases. Success of the graph criterion for the resulting tables remains open.
4. **Bound the size of two lists at selected orders.** For the periods in (5) of [ThickBridges](../rivers/ThickBridges.md), a counterexample forces large first-layer lists or large second-layer successor sets at the beginnings of the intervals in [NestedPlacements](../rivers/NestedPlacements.md). In particular a bound $o_b((\log n)^2)$ for their total at every sufficiently large order $n$ would suffice. The available averages bound the losses of records, which is a different quantity.

The first two routes use the specially chosen heights directly. The third needs no intersection of two separately selected sets of heights. The fourth estimates a whole interval of specially chosen heights. None of the conditional hypotheses in this list is part of the statement of the conjecture.

## The remaining comparison in the second route

Put $Q=P/b$. In a block with coefficient $C+j$, the first repetition of any exceptional path must occur at an input index
$$
                      jQ<i<(j+C-c_r)Q .
$$
Here the active rotation set is the one **after** the repetition. At clock $(j+C-c_r)Q$ subtract that clock from time to get the exact comparison at $c_r$. The unresolved trajectory starts with a large nonnegative height, stays nonnegative through the remaining portion and ends at an intermediate depth. Small entries and later returns from the negative side are covered by [StableRecords](../comparison/StableRecords.md) and FirstUnitCoefficient. [TypicalLaunches](../comparison/TypicalLaunches.md) gives success from a density-one set of heights in each allowed progression at every fixed starting clock. This does not establish success from every such large input.

For an unconditional count put $v_r=C-c_r$, $N=J_*-\Delta-3$ and $v_*=\max_r\min_{0\le i<N}v_{r+i}$. [LayerCounts](../comparison/LayerCounts.md) bounds the number of classes represented up to $X$ on a label by $O_b((1+\log(2+e+\log_b^*X))^{\max(0,v_*-1)})$. This gives finiteness if $v_*\le1$. [TwoUnitTransfer](../comparison/TwoUnitTransfer.md) and [LogStarBound](../rivers/LogStarBound.md) reduce the exponent to at most one without any gap hypothesis. The resulting bound for all labels together is $O_b(1+\log(2+e+\log_b^*X))$ in every sufficiently large radix. [BoostedShift](../comparison/BoostedShift.md) and [ImageLoss](../comparison/ImageLoss.md) improve this to $O_b((1+\log H_X)^{p_b})$ with $H_X=1+\log(2+e+\log_b^*X)$ and a fixed positive integer $p_b$. [SpeedBCeiling](../comparison/SpeedBCeiling.md) and [SpeedBRecords](../comparison/SpeedBRecords.md) now supply the bounded images needed in [FiniteClasses](../rivers/FiniteClasses.md), removing both $X$ and $e$ from the bound.

The counting approach at $c_r+1$ is in [IntermediateCounts](../comparison/IntermediateCounts.md) and [LargeDeficits](../comparison/LargeDeficits.md). It controls averages over the exponents. The growth rates used for the long-cycle counting argument are given by [GroupSpeed](../comparison/GroupSpeed.md) and [SpeedEnvelope](../comparison/SpeedEnvelope.md). All the integer scripts linked by these notes test finite identities or examples. They do not certify the large-base conclusions in Lean.

The finite lower bounds sharpen the unresolved window. Write $v_r=C-c_r$, $q=j+v_r$ and $s_r=\min(v_r,2-(c_r-d_r))$. The held input must satisfy
$$
                      (q-s_r)Q<i<qQ
$$
by [FiniteUnitBracket, Section 4](../comparison/FiniteUnitBracket.md). Thus the second layer requires $c_r=p_r=d_r$ and $v_r\ge2$. A further sufficient condition for ruling out that layer is the one-order test of [OneGapTest](../comparison/OneGapTest.md).

For bounded periods, [PhaseRouteCuts](../rivers/PhaseRouteCuts.md) allows tests at several different carries on the same list. A spread of at least three among the $c_r$ gives a proper rank reduction by [PhaseRouteGap](../rivers/PhaseRouteGap.md). [PhaseRouteSampling](../rivers/PhaseRouteSampling.md) shows that full rank forces extreme sparsity of certain smaller collisions. In the period-two case a counterexample requires a common lead $\tau$ in each covered table and, by [PhaseRouteInverse](../rivers/PhaseRouteInverse.md), $A+s_b(\tau)-1>11D/6-2$ at its coefficient $A$. None of these tests asserts that two distinct leads occur in every base.
