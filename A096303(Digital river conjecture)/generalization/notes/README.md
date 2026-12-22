# Proof and research index

[Overview](../README.md) · [한국어 연구 지도](../RESEARCH_MAP.ko.md) · [Lean guide](../classification/lean/HANDOFF.md) · [Earlier arguments](../legacy/README.md)

## Reading paths

| Scope | Start here | Destination |
|---|---|---|
| [Shared methods](#shared-methods) | [Four-block reduction](all_bases/common/LeanBlocks.md) | [Signed rows](all_bases/common/LeanClock.md) |
| [Rivers in arbitrary bases](#rivers-in-arbitrary-bases) | [First exits](all_bases/rivers/ExitCertificate.md) · [Fixed-drift density](all_bases/rivers/NeighborThreshold.md) | [Rank density](all_bases/rivers/RankDensity.md) · [Return windows](all_bases/rivers/ReturnWindows.md) |
| [Comparison recurrences](#comparison-recurrences) | [Growth](all_bases/comparison/LinearComparison.md) | [Critical speed](all_bases/comparison/CriticalSpeed.md) |
| [Base six](#base-six) | [Hand proof](base06/SixMeeting.md) | [Lean proof guide](base06/LeanSixComplete.md) |
| [Base seven](#base-seven) | [Hand proof](base07/SevenMeeting.md) | [Lean proof guide](base07/LeanSevenComplete.md) |
| [Base eight](#base-eight) | [Hand proof](base08/EightMeeting.md) | [Lean proof guide](base08/LeanCubic.md) |
| [Base ten](#base-ten) | [Hand proof](base10/DecimalMeeting.md) | [Lean proof guide](base10/LeanDecimalComplete.md) |

The shared methods include conditional reductions used by several bases. The individual Lean notes describe stages of a proof. For the final statements, see [ThroughTen](../classification/lean/Classification/ThroughTen.lean) and the [independent specification](../classification/lean/Audit.lean). For earlier manuscripts and their verification scripts, see [Papers](../papers/README.md).

Run a linked Python check from its own folder with assertions enabled. For the longer octal terminal check use `python -B verify_eight_terminal.py --direct`. The Python examples test finite instances. Each note specifies what the calculation establishes.

## Shared methods

### Block and phase reductions

| Note | Subject | Checks and code |
|---|---|---|
| [LeanBlocks](all_bases/common/LeanBlocks.md) | From four local passages to one meeting class | — |
| [LeanClock](all_bases/common/LeanClock.md) | Signed rows and the reverse estimate | — |
| [PhaseSymmetry](all_bases/common/PhaseSymmetry.md) | Which phases can a sequence of row repetitions distinguish? | — |
| [TerminalOffsets](all_bases/common/TerminalOffsets.md) | Localizing all terminal offsets without a signed starting calculation | — |
| [MovableClock](all_bases/common/MovableClock.md) | A movable carry in place of a signed starting case | — |
| [TwoDescents](all_bases/common/TwoDescents.md) | Two descents and one choice of drift in bases six and ten | — |
| [DirectEnding](all_bases/common/DirectEnding.md) | Ending the comparison at the first large carry | — |

### Sufficient hypotheses and finite tests

| Note | Subject | Checks and code |
|---|---|---|
| [FiniteExit](all_bases/common/FiniteExit.md) | Crossing all higher powers from one finite clock interval | — |
| [FiniteBounds](all_bases/common/FiniteBounds.md) | Finite bounds for the increasing clock | — |
| [FiniteSigned](all_bases/common/FiniteSigned.md) | Descending to a finite set of signed outputs | — |
| [FiniteReduction](all_bases/common/FiniteReduction.md) | From finite local tests to a uniform bound on meeting classes | — |
| [FinitePairs](all_bases/common/FinitePairs.md) | Pairing phases by changing the row width | — |
| [FiniteAlternation](all_bases/common/FiniteAlternation.md) | Alternating phases on one ordinary clock | — |

## Rivers in arbitrary bases

### First exits and persistent classes

| Note | Subject | Checks and code |
|---|---|---|
| [ExitCertificate](all_bases/rivers/ExitCertificate.md) | A finite exit certificate and its range | [exit_oracle](all_bases/rivers/exit_oracle.py) · [verify_exit_ranks](all_bases/rivers/verify_exit_ranks.py) |
| [CommonPair](all_bases/rivers/CommonPair.md) | A common pair for many drifts if the conjecture fails | — |
| [CommonTransversals](all_bases/rivers/CommonTransversals.md) | Common transversals at different drifts | [verify_transversals](all_bases/rivers/verify_transversals.py) |
| [TowerPartitions](all_bases/rivers/TowerPartitions.md) | One partition across a tower of exit scales | [verify_tower](all_bases/rivers/verify_tower.py) |
| [NaturalRanks](all_bases/rivers/NaturalRanks.md) | How a finite exit rank propagates to smaller drifts | [verify_natural_ranks](all_bases/rivers/verify_natural_ranks.py) |
| [RisingEdges](all_bases/rivers/RisingEdges.md) | A witness with an increasing first step | [verify_rising_edges](all_bases/rivers/verify_rising_edges.py) |
| [RankDensity](all_bases/rivers/RankDensity.md) | Most exit sets persist under changes of drift | — |
| [CutColors](all_bases/rivers/CutColors.md) | A one-step interval representing every earlier class | [verify_cut_colors](all_bases/rivers/verify_cut_colors.py) |

### Selecting a neighboring pair as the drift varies

| Note | Subject | Checks and code |
|---|---|---|
| [AffineWindows](all_bases/rivers/AffineWindows.md) | Moving pairs, neighborhoods of their orbits and the exit test | [verify_affine_windows](all_bases/rivers/verify_affine_windows.py) |
| [AffineCarries](all_bases/rivers/AffineCarries.md) | Separating carry locations with signed slopes | [verify_affine_carries](all_bases/rivers/verify_affine_carries.py) · [verify_affine_roots](all_bases/rivers/verify_affine_roots.py) |
| [AffineMixing](all_bases/rivers/AffineMixing.md) | Low residues when the start and drift move together | [verify_affine_mixing](all_bases/rivers/verify_affine_mixing.py) |
| [DigitRules](all_bases/rivers/DigitRules.md) | Quantitative bounds for digit-sum formulas under a noncancellation condition | — |
| [DigitSpace](all_bases/rivers/DigitSpace.md) | Removing cancellation for fixed formulas and counting local descriptions | [verify_digit_space](all_bases/rivers/verify_digit_space.py) |
| [CarryAction](all_bases/rivers/CarryAction.md) | Translating orbit digits and identifying invariant probability laws | [verify_carry_action](all_bases/rivers/verify_carry_action.py) |
| [RealLines](all_bases/rivers/RealLines.md) | Uniformity over bounded real slopes and curves with small slope variation | — |
| [WitnessIncrements](all_bases/rivers/WitnessIncrements.md) | Information about a witness position contained in its increments | — |
| [FiniteSelectors](all_bases/rivers/FiniteSelectors.md) | Why a bounded-state digit selector misses almost all persistent witnesses | — |
| [BlockVariation](all_bases/rivers/BlockVariation.md) | The two substitutions used in the finite automaton argument | [verify_block_rectangle](all_bases/rivers/verify_block_rectangle.py) |

### Counting and local coalescence

| Note | Subject | Checks and code |
|---|---|---|
| [SparseBoundary](all_bases/rivers/SparseBoundary.md) | A sublinear bound in the iterated logarithm for every base | — |
| [ExplicitCeilings](all_bases/rivers/ExplicitCeilings.md) | Explicit comparison constants for sparse clocks | — |
| [SparseClocks](all_bases/rivers/SparseClocks.md) | A polylogarithmic bound in the iterated logarithm | [verify_sparse_clocks](all_bases/rivers/verify_sparse_clocks.py) |
| [LowDigits](all_bases/rivers/LowDigits.md) | Low digits along a digital river | — |
| [CarryProcess](all_bases/rivers/CarryProcess.md) | Coalescence for a random carry process | — |
| [LocalMeeting](all_bases/rivers/LocalMeeting.md) | Equal-time coalescence for almost every translate in every base | — |
| [UniformWindows](all_bases/rivers/UniformWindows.md) | Uniform local coalescence in every interval | [verify_uniform_windows](all_bases/rivers/verify_uniform_windows.py) |
| [NeighborThreshold](all_bases/rivers/NeighborThreshold.md) | A density threshold for nonmeeting neighbors | — |
| [ReturnWindows](all_bases/rivers/ReturnWindows.md) | Counting changes between successive returns to a phase | [verify_return_windows](all_bases/rivers/verify_return_windows.py) |
| [InvariantMatrix](all_bases/rivers/InvariantMatrix.md) | The matrix rank required of an invariant separating two classes within one label | [verify_invariant_matrix](all_bases/rivers/verify_invariant_matrix.py) |
| [TwoLocalDrifts](all_bases/rivers/TwoLocalDrifts.md) | Steering within two consecutive blocks and distinguishing prefix partitions | [verify_two_drifts](all_bases/rivers/verify_two_drifts.py) |
| [SparseControl](all_bases/rivers/SparseControl.md) | Phase alignment with changes only at sparse rows and a polynomial list of witness locations | [verify_sparse_control](all_bases/rivers/verify_sparse_control.py) |
| [SingleTarget](all_bases/rivers/SingleTarget.md) | One pair per surviving candidate, the obstruction at equal times and the gcd of meeting lags | [verify_single_target](all_bases/rivers/verify_single_target.py) |
| [LinearWindows](all_bases/rivers/LinearWindows.md) | Coalescence on intervals of linear width at selected rows, and a limit on the width to the left | [verify_linear_windows](all_bases/rivers/verify_linear_windows.py) |

### Choosing the drift

| Note | Subject | Checks and code |
|---|---|---|
| [TriangularDigits](all_bases/rivers/TriangularDigits.md) | Uniform low digits in a triangular system | — |
| [RandomDrift](all_bases/rivers/RandomDrift.md) | A common drift for specified starts | — |
| [MultipleSums](all_bases/rivers/MultipleSums.md) | Prescribing digit sums of successive multiples | — |
| [ChosenDrift](all_bases/rivers/ChosenDrift.md) | A constructive choice of drift for a whole interval | — |
| [WindowChange](all_bases/rivers/WindowChange.md) | A controlled change in digit sum on a time interval | — |
| [PowerDrift](all_bases/rivers/PowerDrift.md) | One drift for a power-sized interval in every base | — |
| [ShiftedWindows](all_bases/rivers/ShiftedWindows.md) | Local coalescence in shifted drift windows | [verify_shifted_windows](all_bases/rivers/verify_shifted_windows.py) |
| [DigitSteering](all_bases/rivers/DigitSteering.md) | Steering a finite sequence of low digits with one drift | [verify_steering](all_bases/rivers/verify_steering.py) |
| [ClusterSwitches](all_bases/rivers/ClusterSwitches.md) | A digit switch at several starting positions | [verify_cluster_switches](all_bases/rivers/verify_cluster_switches.py) · [verify_unit_switches](all_bases/rivers/verify_unit_switches.py) |
| [SimultaneousIntervals](all_bases/rivers/SimultaneousIntervals.md) | One drift for several intervals at arbitrary locations | [verify_group_folds](all_bases/rivers/verify_group_folds.py) · [verify_simultaneous](all_bases/rivers/verify_simultaneous.py) |
| [FrequentIntervals](all_bases/rivers/FrequentIntervals.md) | Frequent translated intervals at a fixed drift | — |

### Meeting times and lags

| Note | Subject | Checks and code |
|---|---|---|
| [PrescribedLag](all_bases/rivers/PrescribedLag.md) | Prescribing a time difference at one carry in every base | — |
| [FastMeetings](all_bases/rivers/FastMeetings.md) | A sharp exponent for meetings with a prescribed positive lag | — |
| [ExitTimeScale](all_bases/rivers/ExitTimeScale.md) | The time needed to collapse a full set of entries | [verify_exit_estimates](all_bases/rivers/verify_exit_estimates.py) |
| [FastScale](all_bases/rivers/FastScale.md) | A necessary arithmetic condition for fast meetings | — |

## Comparison recurrences

### Growth and return

| Note | Subject | Checks and code |
|---|---|---|
| [GrowthGap](all_bases/comparison/GrowthGap.md) | A gap between linear and exponential comparison growth | — |
| [WiderIntervals](all_bases/comparison/WiderIntervals.md) | Shorter return lengths and wider intervals of exponents | — |
| [OrderedDigits](all_bases/comparison/OrderedDigits.md) | Ordered digit sums and shorter return times | — |
| [DigitReversal](all_bases/comparison/DigitReversal.md) | Reversing digit order with sublinear overhead | — |
| [BalancedPrefixes](all_bases/comparison/BalancedPrefixes.md) | Reversing digit order with control at intermediate prefixes | — |
| [NearLinear](all_bases/comparison/NearLinear.md) | Near-linear return and a stronger growth dichotomy | — |
| [SquareRootReturn](all_bases/comparison/SquareRootReturn.md) | A square-root scale for the extra digits in a return | — |
| [ClockRates](all_bases/comparison/ClockRates.md) | Growth of a surviving comparison at powers of the base | — |
| [RowSpeed](all_bases/comparison/RowSpeed.md) | A speed bound in every base and a count of row repetitions | — |
| [LinearComparison](all_bases/comparison/LinearComparison.md) | A linear bound for digit-sum comparisons | — |
| [AnyStride](all_bases/comparison/AnyStride.md) | Reverse estimates at every positive integer stride | — |
| [BoundedRepetitions](all_bases/comparison/BoundedRepetitions.md) | A bounded number of repeated rows in every base | — |
| [AllTimeLag](all_bases/comparison/AllTimeLag.md) | Finite clocks, sparse entries and the largest lag over all time | — |

### Limits and passage times

| Note | Subject | Checks and code |
|---|---|---|
| [LimitPaths](all_bases/comparison/LimitPaths.md) | Slopes and intercepts of limiting comparisons | — |
| [CriticalSpeed](all_bases/comparison/CriticalSpeed.md) | Last passage times and a critical coefficient | — |
| [DepartureTimes](all_bases/comparison/DepartureTimes.md) | Sparse departure times for an actual digital river | — |
| [CrossingCost](all_bases/comparison/CrossingCost.md) | Computing critical speeds by a weighted crossing cost | — |
| [LogarithmicError](all_bases/comparison/LogarithmicError.md) | From a limiting speed to a logarithmic error at finite times | — |
| [DigitDelay](all_bases/comparison/DigitDelay.md) | A delay forced by the digits of the last passage time | — |

### Cycles and thresholds

| Note | Subject | Checks and code |
|---|---|---|
| [Returns](all_bases/comparison/Returns.md) | Single-digit crossings in nonzero doubling cycles | — |
| [CycleThreshold](all_bases/comparison/CycleThreshold.md) | A digit-sum threshold for an arbitrary doubling cycle | — |
| [CriticalWindow](all_bases/comparison/CriticalWindow.md) | Exact phase test in the transition interval | — |
| [ThresholdBand](all_bases/comparison/ThresholdBand.md) | A positive-width interval of bounded growth below the two-digit threshold | — |
| [ThresholdReturn](all_bases/comparison/ThresholdReturn.md) | A return after the first high digit | — |
| [OrderTwoThreshold](all_bases/comparison/OrderTwoThreshold.md) | The exact two-digit transition for the cycle of length two | — |
| [OrderTwoReturn](all_bases/comparison/OrderTwoReturn.md) | Return for an entire family of nonzero cycles | — |
| [OrderTwoCoefficients](all_bases/comparison/OrderTwoCoefficients.md) | How far the two-residue comparison persists when the coefficient changes | — |
| [OrderThreeThreshold](all_bases/comparison/OrderThreeThreshold.md) | A period-three phase separation in infinitely many radices | — |
| [FourCycleFamilies](all_bases/comparison/FourCycleFamilies.md) | Return through every power for four nonzero doubling cycles | — |
| [ShortCycles](all_bases/comparison/ShortCycles.md) | Return through every power for all periods up to six | — |
| [TypicalCycles](all_bases/comparison/TypicalCycles.md) | A density-one theorem for the comparison on nonzero phases | — |
| [TypicalBound](all_bases/comparison/TypicalBound.md) | The bounded side for almost all phases | — |
| [SparseCycles](all_bases/comparison/SparseCycles.md) | Two cycles with the same period and denominator can require different arguments | — |

## Base six

### Hand proof and signed recurrence

| Note | Subject | Checks and code |
|---|---|---|
| [SixMeeting](base06/SixMeeting.md) | The two nonzero representatives meet in base six | — |
| [SixReduction](base06/SixReduction.md) | Four nonzero residues on two clocks in base six | — |
| [SixForward](base06/SixForward.md) | The two kinds of forward comparison in base six | — |
| [SixExit](base06/SixExit.md) | Base six: two upper exits from one comparison | — |
| [SixFirstExit](base06/SixFirstExit.md) | Exact first exit at coefficient four in base six | — |
| [SixDoubleExit](base06/SixDoubleExit.md) | Coefficient three in the other two comparison phases | — |
| [SixShiftExit](base06/SixShiftExit.md) | A second coefficient-two exit in base six | — |
| [SixTwoThirds](base06/SixTwoThirds.md) | Crossing from two thirds of a block in base six | — |
| [SixWindows](base06/SixWindows.md) | Three exclusions from a single base-six calculation | [verify_six_windows](base06/verify_six_windows.py) |
| [SixFast](base06/SixFast.md) | A speed-six lower estimate in base six | — |
| [SixCarry](base06/SixCarry.md) | A movable carry for the two remaining rivers in base six | — |
| [SixIntervals](base06/SixIntervals.md) | Intervals of exponents with identical signed outputs in base six | — |
| [SixLaunch](base06/SixLaunch.md) | Prescribing the two next trajectories in base six | — |
| [SixHalf](base06/SixHalf.md) | A coefficient-three lower bound from two simultaneous inductions | — |
| [SixLevels](base06/SixLevels.md) | Retaining levels between the base-six comparisons | — |
| [SixTail](base06/SixTail.md) | Iterating the last signed descent in base six | — |
| [SixGap](base06/SixGap.md) | A fixed upper bound for a long lag in base six | — |
| [SixSigned](base06/SixSigned.md) | At most two nonzero classes in base six | — |

### Base six in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanSixExit](base06/LeanSixExit.md) | A common aligned exit theorem in base six | [verify_six_aligned](base06/verify_six_aligned.py) |
| [LeanSixReduction](base06/LeanSixReduction.md) | Reducing the nonzero base-six cycle to two residues | [verify_six_forward](base06/verify_six_forward.py) |
| [LeanSixLaunch](base06/LeanSixLaunch.md) | The first base-six crossing and the launch of two trajectories | [verify_six_fast](base06/verify_six_fast.py) |
| [LeanSixCells](base06/LeanSixCells.md) | Finite clock budgets for two base-six phases | [verify_six_cells](base06/verify_six_cells.py) |
| [LeanSixOne](base06/LeanSixOne.md) | The coefficient-three window for phase one | [verify_six_one](base06/verify_six_one.py) |
| [LeanSixGrid](base06/LeanSixGrid.md) | The third base-six window in eight steps | [verify_six_grid](base06/verify_six_grid.py) |
| [LeanSixHalf](base06/LeanSixHalf.md) | Second passage on the base-six branch from 9 | [verify_six_half](base06/verify_six_half.py) |
| [LeanSixRows](base06/LeanSixRows.md) | From the two base-six branches to one signed recurrence | [verify_six_rows](base06/verify_six_rows.py) |
| [LeanSixComplete](base06/LeanSixComplete.md) | The base-six digital rivers | [verify_six_signed](base06/verify_six_signed.py) |

## Base seven

### Hand proof and independent routes

| Note | Subject | Checks and code |
|---|---|---|
| [SevenMeeting](base07/SevenMeeting.md) | A four-block meeting argument in base seven | — |
| [SevenHand](base07/SevenHand.md) | A hand proof of the three-class bound in base seven | — |
| [SevenEarly](base07/SevenEarly.md) | Early passage from the larger inputs in base seven | — |
| [SevenWindow](base07/SevenWindow.md) | A delayed passage at coefficient three in base seven | [verify_seven_window](base07/verify_seven_window.py) |
| [SevenTerminal](base07/SevenTerminal.md) | A single large carry joins both phases on a growing interval in base seven | — |
| [SevenCheckpoints](base07/SevenCheckpoints.md) | Two lower estimates for the clock in base seven | — |
| [SevenExit](base07/SevenExit.md) | Exact first passage at coefficient one in base seven | — |
| [SevenLate](base07/SevenLate.md) | Entry by one forty-ninth of the clock at coefficient two | — |
| [SevenPenultimate](base07/SevenPenultimate.md) | Feeding the terminal carry from the preceding block in base seven | — |
| [SevenDelay](base07/SevenDelay.md) | A delayed comparison in base seven | — |
| [SevenCost](base07/SevenCost.md) | Alternating crossing weights in base seven | — |
| [SevenSpeed](base07/SevenSpeed.md) | A unit speed bound one coefficient above the threshold in base seven | — |
| [SevenSeparation](base07/SevenSeparation.md) | Linear separation from a gap of two in base seven | — |
| [SevenFirstMeeting](base07/SevenFirstMeeting.md) | A prescribed first meeting of two phases in base seven | — |
| [SevenLaunch](base07/SevenLaunch.md) | A delayed row repetition from small positive offsets in base seven | — |

### Base seven in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanSevenExit](base07/LeanSevenExit.md) | First passage in the base-seven comparison | [verify_seven_cells](base07/verify_seven_cells.py) · [verify_seven_exit](base07/verify_seven_exit.py) |
| [LeanSevenWindow](base07/LeanSevenWindow.md) | Delayed passage at coefficient three in base seven | [verify_seven_grid](base07/verify_seven_grid.py) |
| [LeanSevenTerminal](base07/LeanSevenTerminal.md) | The terminal carry in base seven | [verify_seven_transfers](base07/verify_seven_transfers.py) |
| [LeanSevenComplete](base07/LeanSevenComplete.md) | The two base-seven rivers | — |

## Base eight

### Hand proof for the two nonzero cycles

| Note | Subject | Checks and code |
|---|---|---|
| [EightMeeting](base08/EightMeeting.md) | Meeting classes in base eight | — |
| [EightTerminal](base08/EightTerminal.md) | Joining three phases at a single carry in base eight | [verify_eight_terminal](base08/verify_eight_terminal.py) |
| [EightExit](base08/EightExit.md) | First passage and growing intervals in base eight | [verify_eight_exit](base08/verify_eight_exit.py) |
| [EightGate](base08/EightGate.md) | One more block for both octal cycles | [verify_eight_gate](base08/verify_eight_gate.py) |
| [EightCycle](base08/EightCycle.md) | The octal cycle 3, 6, 5 | — |
| [EightEarly](base08/EightEarly.md) | Early passage on the octal comparison cycle 1, 2, 4 | [verify_eight_early](base08/verify_eight_early.py) |
| [EightWindow](base08/EightWindow.md) | The octal delay window for coefficients two and three | [verify_eight_window](base08/verify_eight_window.py) |
| [EightFourth](base08/EightFourth.md) | The coefficient-four block for the physical octal label 1, 2, 4 | [verify_eight_fourth](base08/verify_eight_fourth.py) |
| [EightFifth](base08/EightFifth.md) | Two sufficient ranges at clock 2Q in the fifth octal block | [verify_eight_fifth](base08/verify_eight_fifth.py) |
| [EightTiming](base08/EightTiming.md) | Two necessary repetition times in the remaining octal band | — |
| [EightLag](base08/EightLag.md) | A finite lag bound for the octal speed-eight comparison | [verify_eight_lag](base08/verify_eight_lag.py) |

### Passage and delay in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanOctal](base08/LeanOctal.md) | Lean proof of the two octal terminal mergers | — |
| [LeanWindow](base08/LeanWindow.md) | The final 8192 rows in base eight | [verify_octal_window](base08/verify_octal_window.py) |
| [LeanAscent](base08/LeanAscent.md) | Aligned exits in base eight with a 64-step local test | — |
| [LeanWait](base08/LeanWait.md) | The nine-step wait and retention in base eight | [verify_octal_upper_pilot](base08/verify_octal_upper_pilot.py) |
| [LeanUpper](base08/LeanUpper.md) | Upper bounds from a single delay inequality | — |
| [LeanDelay](base08/LeanDelay.md) | An integer potential for the octal delay | [verify_octal_cost_seed](base08/verify_octal_cost_seed.py) |
| [LeanGate](base08/LeanGate.md) | Late repeats and the octal penultimate block | — |
| [LeanSpeed](base08/LeanSpeed.md) | The speed-eight comparison and the first early repeat | — |
| [LeanRestart](base08/LeanRestart.md) | A restart from the first sixty-fourth of an octal word | [verify_octal_restart](base08/verify_octal_restart.py) |
| [LeanCell](base08/LeanCell.md) | The octal gate delay by a finite cell calculation | [verify_octal_gate_cell](base08/verify_octal_gate_cell.py) |
| [LeanQuiet](base08/LeanQuiet.md) | A common interval of forbidden repeats in the second octal block | — |
| [LeanGrid](base08/LeanGrid.md) | Finite time bounds for the second octal block | [verify_octal_grid](base08/verify_octal_grid.py) |
| [LeanFourth](base08/LeanFourth.md) | A sufficient repeat before the middle window | — |
| [LeanSides](base08/LeanSides.md) | Two local conditions on each octal label | — |

### Completing the two cycles in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanQuartic](base08/LeanQuartic.md) | The coefficient-four delay and the small input at coefficient five | [verify_octal_quartic](base08/verify_octal_quartic.py) |
| [LeanHigh](base08/LeanHigh.md) | The large fifth-block input in base eight | — |
| [LeanTiming](base08/LeanTiming.md) | From the gap at twice the first eighth to a single lag estimate | — |
| [LeanLag](base08/LeanLag.md) | The octal cycle (1,2,4) is a single meeting class | [verify_lag_base](base08/verify_lag_base.py) · [verify_lag_routes](base08/verify_lag_routes.py) |
| [LeanSplit](base08/LeanSplit.md) | The octal split at the first eighth | [verify_third_base](base08/verify_third_base.py) |
| [LeanCubic](base08/LeanCubic.md) | Meeting classes in base eight | [verify_cubic](base08/verify_cubic.py) |

## Base ten

### Hand proof for all three cycles

| Note | Subject | Checks and code |
|---|---|---|
| [DecimalMeeting](base10/DecimalMeeting.md) | The three decimal digital rivers | — |
| [DecimalThree](base10/DecimalThree.md) | One decimal river for the residues 3 and 6 | — |
| [DecimalReduction](base10/DecimalReduction.md) | Putting the decimal residues 3 and 6 on the same clock | — |
| [DecimalDiagonal](base10/DecimalDiagonal.md) | Decimal return with coefficient one | — |
| [DecimalForward](base10/DecimalForward.md) | A forward bound for the decimal phase of 3 | — |
| [DecimalExit](base10/DecimalExit.md) | A decimal exit theorem in the cycle of 3 and 6 | — |
| [DecimalLag](base10/DecimalLag.md) | How much lag is forced at a power of ten? | — |
| [DecimalGap](base10/DecimalGap.md) | A larger fixed pivot on the decimal lagging clock | — |
| [DecimalSeed](base10/DecimalSeed.md) | Two starting scales for the decimal cycle of 3 and 6 | — |
| [DecimalTerminal](base10/DecimalTerminal.md) | Aligning all six decimal unit phases at a carry | [verify_decimal_terminal](base10/verify_decimal_terminal.py) |
| [DecimalPassage](base10/DecimalPassage.md) | Exact first passage for the decimal unit cycle | [verify_decimal_passage](base10/verify_decimal_passage.py) |
| [DecimalEarly](base10/DecimalEarly.md) | Early passage at coefficient five in decimal | [verify_decimal_early](base10/verify_decimal_early.py) |
| [DecimalSpeed](base10/DecimalSpeed.md) | A unit upper speed and a delay at coefficient five in decimal | [verify_decimal_speed](base10/verify_decimal_speed.py) |
| [DecimalWindow](base10/DecimalWindow.md) | Two upper speeds for the decimal unit comparison | [verify_decimal_window](base10/verify_decimal_window.py) |
| [DecimalGate](base10/DecimalGate.md) | Feeding the six decimal first passages | [verify_decimal_gate](base10/verify_decimal_gate.py) |

### Unit and stride estimates

| Note | Subject | Checks and code |
|---|---|---|
| [UnitForward](base10/UnitForward.md) | Increasing decimal clocks for the six units modulo 9 | — |
| [UnitExit](base10/UnitExit.md) | Decimal units at coefficient two | — |
| [StrideForward](base10/StrideForward.md) | Bounds for the even decimal clock | — |
| [StrideExit](base10/StrideExit.md) | A decimal clock advancing by two | — |
| [StrideThree](base10/StrideThree.md) | The preceding decimal interval on the even clock | — |

### Base ten in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanDecimalTerminal](base10/LeanDecimalTerminal.md) | A direct terminal merger for all six decimal units | [verify_decimal_borrows](base10/verify_decimal_borrows.py) |
| [LeanDecimalAscent](base10/LeanDecimalAscent.md) | An aligned lower bound for decimal unit paths | [verify_decimal_ascent](base10/verify_decimal_ascent.py) |
| [LeanDecimalBands](base10/LeanDecimalBands.md) | Arbitrarily long intervals of decimal unit starts with a common visit | [verify_decimal_cells](base10/verify_decimal_cells.py) |
| [LeanDecimalGate](base10/LeanDecimalGate.md) | A decimal interval bound from the last two blocks | [verify_decimal_restart](base10/verify_decimal_restart.py) |
| [LeanDecimalFour](base10/LeanDecimalFour.md) | Three decimal transfers and an eleven-step comparison | [verify_decimal_four](base10/verify_decimal_four.py) |
| [LeanDecimalFive](base10/LeanDecimalFive.md) | A finite-scale delay for decimal coefficient five | [verify_decimal_words](base10/verify_decimal_words.py) |
| [LeanDecimalUnits](base10/LeanDecimalUnits.md) | Global meeting of the six decimal unit residues | [verify_decimal_units](base10/verify_decimal_units.py) |
| [LeanDecimalPairExit](base10/LeanDecimalPairExit.md) | One aligned exit theorem for decimal phases 3 and 6 | [verify_decimal_pair_exit](base10/verify_decimal_pair_exit.py) |
| [LeanDecimalPairUpper](base10/LeanDecimalPairUpper.md) | A forbidden interval in the first decimal sorting block | [verify_decimal_pair_upper](base10/verify_decimal_pair_upper.py) |
| [LeanDecimalPairSort](base10/LeanDecimalPairSort.md) | Aligning the decimal residues 3 and 6 in physical coordinates | — |
| [LeanDecimalFirstSeed](base10/LeanDecimalFirstSeed.md) | The first signed decimal seed and two reverse estimates | [verify_decimal_first_seed](base10/verify_decimal_first_seed.py) |
| [LeanDecimalComplete](base10/LeanDecimalComplete.md) | The decimal digital river theorem | [verify_decimal_fixed_gap](base10/verify_decimal_fixed_gap.py) |
