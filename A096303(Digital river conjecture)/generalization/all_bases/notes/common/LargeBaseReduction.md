# The large-base reduction and what remains open

Take $D=b-1=2^\alpha m$ with $m$ odd. Fix an external drift $e\ge0$ and a nonzero doubling cycle $\mathcal R$ of $x+e\bmod m$, of length $\ell$. The goal is one meeting class under $T_e(x)=x+s_b(x)+e$, allowing different step counts. This note connects hand arguments for sufficiently large $b$. The general conjecture is open. In particular an unspecified lower cutoff on $b$ would still leave a range of bases to cover even after the large-base problem is solved.

**Current unconditional hand argument.** [ConstantExcess](../rivers/ConstantExcess.md) gives
$$
                    \sup_{e\ge0} N_e\le m+O(1)\qquad(b\to\infty)
$$
over all integer bases, where $N_e$ counts meeting classes on all labels. It also bounds the entire first-exit image from permitted starts below $b^{k-1}$ at $b^k$, for fixed $0<\gamma<1$, $e\le k^\gamma$ and sufficiently large $k$ at the given base. These bounds still allow several classes per nonzero label.

The earlier steps are [FiniteClasses](../rivers/FiniteClasses.md) for uniform finiteness and [LinearClasses](../rivers/LinearClasses.md) for an $O(m)$ bound. [RadixCount](../rivers/RadixCount.md) permits a choice of how many whole blocks to use. [NearPhaseCount](../rivers/NearPhaseCount.md) restricts the index of a lost record using the position needed in the next block. [WitnessTransport](../comparison/WitnessTransport.md) and [TypicalRadices](../rivers/TypicalRadices.md) yield the quantitative upper bound $m(1+O((\log b)^{-1/2}))$ on a density-one set of bases.

The step to all bases uses two distinct rotation thresholds. [RotationStep](../comparison/RotationStep.md) and [UnitFront](../comparison/UnitFront.md) locate $\Xi$ for speed $b$. Write $-\Lambda$ for the limiting normalized coefficient at speed one. For $a/b$ strictly between them, away from the endpoints and with the cycle condition of [PassageExponent](../comparison/PassageExponent.md), the time from a small admissible height to $P=b^h$ is
$$
              (P/b)\ b^{(\Xi-a/b)/(\Xi+\Lambda)+o(1)} .
$$
[Interpolation](../comparison/Interpolation.md) gives the faster direction of the estimate by using the time left in a clock period to cover a partial spatial interval. [RelativeFront](../rivers/RelativeFront.md) controls the width of the interval of possible exceptional positions even if it approaches zero. When counting a terminating chain, its length and the number of possible final indices then carry the same small factor. This removes the common-divisor condition in [AllRadixCount](../rivers/AllRadixCount.md). For the further logarithmic saving, [WeightedBoost](../comparison/WeightedBoost.md) forces any fixed multiple of speed $b$ at a coefficient of order $b^2/\log b$. [ShorterShifts](../comparison/ShorterShifts.md) uses successive one-digit shifts to cut the required carry order to $O(b/\log b)$. This reduces the number of preceding orders that can contribute large deficits in [LogarithmicCount](../rivers/LogarithmicCount.md). Finally [NormalizedRuns](../rivers/NormalizedRuns.md) counts the whole exceptional run. Adding the block number times $P/b$ to each terminal depth gives an index multiplicity of at most three. Counting the union of relative deficits before averaging over the length after the run gives the absolute additive error in ConstantExcess.

On every bounded period at large bases, [SimultaneousCoverage](../rivers/SimultaneousCoverage.md) gives a positive lower density of heights covered by the early tables, without a gap hypothesis. [ResetWindows](../rivers/ResetWindows.md) restricts the exceptions that need the second layer. [SaturatedRanks](../rivers/SaturatedRanks.md) shows how attainment of a finite rank bound forces permanent partitions at all larger drifts. In particular for a period of two one can test two bounded representatives at an unbounded sequence of specified drifts.

[LinearRows](../rivers/LinearRows.md), [WideLinearRows](../rivers/WideLinearRows.md) and [SuccessiveRows](../rivers/SuccessiveRows.md) use the same speed-$b$ estimates for a single ordinary drift. [FrontRows](../rivers/FrontRows.md) extends the row test to almost all drift residues on every nonzero label. [SplitRows](../rivers/SplitRows.md) moves the change of time correction into the row. [PulseProfile](../rivers/PulseProfile.md) gives the trajectory and a lower bound on meeting times for the separated starts. [FiniteSpeedB](../comparison/FiniteSpeedB.md) gives a finite height bound and [ZeroExit](../rivers/ZeroExit.md) gives a common visit before the next power for zero-label starts up to a power at fixed drift and large exponents. [ExitDigits](../rivers/ExitDigits.md) derives a restriction on pairs of distinct exits simultaneously over a range of digit positions. [LinearExits](../rivers/LinearExits.md) bounds the full finite exit image by $O(m)$ for fixed drift and all sufficiently high powers. [ExitStream](../rivers/ExitStream.md) gives the corresponding infinite test. By [SmallerDrifts](../rivers/SmallerDrifts.md), a counterexample forces the same pair to survive at every drift in a progression extending down to a fixed starting value.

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
| $c_r$ | The first integer admitting an infinite **exact** comparison on $\mathcal P_r$ with $x(t)/t\to1$. [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md) proves existence and one recurring terminal record per tag, without an effective stabilization index. |
| $C$ | The chosen terminal coefficient $1-\lfloor b(\Lambda-\eta_b)\rfloor$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md). The existing lower bound at this coefficient supplies the early exits, also for signed entries. |

On the stable lift $a_0\le a_r^{\rm part}\le c_r\le C$ and $\Delta=C-a_0\le2b\eta_b+1$. This estimate is small relative to $b$ but can be large as an integer. In particular it does not give $C-c_r\le1$.

## Three sufficient routes

1. **Early exits at the separate thresholds.** [RaisedCoefficient, Section 5](../rivers/RaisedCoefficient.md) proves coalescence under the exact early exit hypothesis of [RepeatedPassages](RepeatedPassages.md) at each $a_r^{\rm part}$. The thresholds can differ. Raising the coefficient used at the end removes the extra positive offsets of the older placement in [PhaseBridgeSeveral](../rivers/PhaseBridgeSeveral.md).
2. **Exclude a run of exceptional phases.** [RecordRuns](../rivers/RecordRuns.md) gives a necessary sequence of phases for any failure of the entry argument. One can choose their order to be a single cycle. A phase in that sequence must have $C>c_r$, have an early record at $c_r$ and admit arbitrarily large unsuccessful clock-zero starts. A miss is ruled out by [RecordLaunches](../comparison/RecordLaunches.md). The run must have length at least $J_*-\Delta-3$ with $J_*$ from [ExponentialGrid](../rivers/ExponentialGrid.md). This gives a separate route to coalescence without assuming exact exits at $a_r^{\rm part}$.
3. **Use many admissible heights.** [RankIntervals](../rivers/RankIntervals.md) replaces the prescribed heights by positive lower density and a condition on differences of early leads. Its common first-exit image permits a different drift choice for each candidate pair using [IntermediateLag](../rivers/IntermediateLag.md). [HeightDensity](../rivers/HeightDensity.md) proves the density condition under $C-c_r\le1$ for all $r$ and the indicated period conditions. [TableIntervals](../rivers/TableIntervals.md) then lets several choices of terminal coefficient act on a single ordered rank test. [HalfCell](../rivers/HalfCell.md) removes the extra period hypotheses and needs just one orbit with gap at most one or no early record in each specified long string. [LeadGraph](../rivers/LeadGraph.md) applies every available lag to the same set of exits and includes equality with the difference of leads. Neither coverage nor success of this graph criterion has been established for all actual tables.

The first two routes use the specially chosen heights directly. The third needs no intersection of two separately selected sets of heights. None of the conditional hypotheses in this list is part of the statement of the conjecture.

## The remaining comparison in the second route

Put $Q=P/b$. In a block with coefficient $C+j$, the first repetition of any exceptional path must occur at an input index
$$
                      jQ<i<(j+C-c_r)Q .
$$
Here the active rotation set is the one **after** the repetition. At clock $(j+C-c_r)Q$ subtract that clock from time to get the exact comparison at $c_r$. The unresolved trajectory starts with a large nonnegative height, stays nonnegative through the remaining portion and ends at an intermediate depth. Small entries and later returns from the negative side are covered by [StableRecords](../comparison/StableRecords.md) and FirstUnitCoefficient. [TypicalLaunches](../comparison/TypicalLaunches.md) gives success from a density-one set of heights in each allowed progression at every fixed starting clock. This does not establish success from every such large input.

For an unconditional count put $v_r=C-c_r$, $N=J_*-\Delta-3$ and $v_*=\max_r\min_{0\le i<N}v_{r+i}$. [LayerCounts](../comparison/LayerCounts.md) bounds the number of classes represented up to $X$ on a label by $O_b((1+\log(2+e+\log_b^*X))^{\max(0,v_*-1)})$. This gives finiteness if $v_*\le1$. [TwoUnitTransfer](../comparison/TwoUnitTransfer.md) and [LogStarBound](../rivers/LogStarBound.md) reduce the exponent to at most one without any gap hypothesis. The resulting bound for all labels together is $O_b(1+\log(2+e+\log_b^*X))$ in every sufficiently large radix. [BoostedShift](../comparison/BoostedShift.md) and [ImageLoss](../comparison/ImageLoss.md) improve this to $O_b((1+\log H_X)^{p_b})$ with $H_X=1+\log(2+e+\log_b^*X)$ and a fixed positive integer $p_b$. [SpeedBCeiling](../comparison/SpeedBCeiling.md) and [SpeedBRecords](../comparison/SpeedBRecords.md) now supply the bounded images needed in [FiniteClasses](../rivers/FiniteClasses.md), removing both $X$ and $e$ from the bound.

The counting approach at $c_r+1$ is in [IntermediateCounts](../comparison/IntermediateCounts.md) and [LargeDeficits](../comparison/LargeDeficits.md). It controls averages over the exponents. The growth rates used for the long-cycle counting argument are given by [GroupSpeed](../comparison/GroupSpeed.md) and [SpeedEnvelope](../comparison/SpeedEnvelope.md). All the integer scripts linked by these notes test finite identities or examples. They do not certify the large-base conclusions in Lean.
