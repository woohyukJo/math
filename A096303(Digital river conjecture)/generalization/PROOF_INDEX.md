# Proof and research index

[Overview](README.md) · [한국어 연구 지도](RESEARCH_MAP.ko.md) · [Lean guide](all_bases/lean/HANDOFF.md) · [Earlier arguments](legacy/README.md)

## Reading paths

Start with [the all-base article](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.pdf) or its [source](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.tex). Appendix D links the exact versions of the supporting proofs. See also the [reader's guide](all_bases/papers/MeetingInEveryBase/README.md), [article checks](all_bases/papers/MeetingInEveryBase/verify_article.py) and [companion builder](all_bases/papers/MeetingInEveryBase/build_companion.py).

| Scope | Start here | Destination |
|---|---|---|
| **[All integer bases](all_bases/notes/rivers/AllBases.md)** | [One entrance theorem](all_bases/notes/rivers/EntranceChain.md) · [11 through 256](all_bases/notes/rivers/FiniteEntrance.md) · [From 128](all_bases/notes/rivers/From128.md) | [Arithmetic and class counts](all_bases/notes/rivers/AllBases.md#4-consequences) |
| [Shared methods](#shared-methods) | [Four-block reduction](all_bases/notes/common/LeanBlocks.md) | [Signed rows](all_bases/notes/common/LeanClock.md) |
| [Rivers in arbitrary bases](#rivers-in-arbitrary-bases) | [First exits](all_bases/notes/rivers/ExitCertificate.md) · [Fixed-drift density](all_bases/notes/rivers/NeighborThreshold.md) | [Rank density](all_bases/notes/rivers/RankDensity.md) · [Return windows](all_bases/notes/rivers/ReturnWindows.md) |
| [Comparison recurrences](#comparison-recurrences) | [Growth](all_bases/notes/comparison/LinearComparison.md) | [Critical speed](all_bases/notes/comparison/CriticalSpeed.md) |
| [Base six](#base-six) | [Hand proof](base06/notes/SixMeeting.md) | [Lean proof guide](base06/notes/LeanSixComplete.md) |
| [Base seven](#base-seven) | [Hand proof](base07/notes/SevenMeeting.md) | [Lean proof guide](base07/notes/LeanSevenComplete.md) |
| [Base eight](#base-eight) | [Hand proof](base08/notes/EightMeeting.md) | [Lean proof guide](base08/notes/LeanCubic.md) |
| [Base ten](#base-ten) | [Hand proof](base10/notes/DecimalMeeting.md) | [Lean proof guide](base10/notes/LeanDecimalComplete.md) |

The shared methods include conditional reductions used by several bases. The individual Lean notes describe stages of a proof. For the Lean statements, see [ThroughTen](all_bases/lean/Classification/ThroughTen.lean) and the [independent specification](all_bases/lean/Audit.lean). For earlier manuscripts and their verification scripts, see [Papers](all_bases/papers/README.md).

Run a linked Python check from its own folder with assertions enabled. For the longer octal terminal check use `python -B verify_eight_terminal.py --direct`. The Python examples test finite instances. Each note specifies what the calculation establishes.

## Shared methods

### Block and phase reductions

| Note | Subject | Checks and code |
|---|---|---|
| [LeanBlocks](all_bases/notes/common/LeanBlocks.md) | From four local passages to one meeting class | — |
| [LeanClock](all_bases/notes/common/LeanClock.md) | Signed rows and the reverse estimate | — |
| [PhaseSymmetry](all_bases/notes/common/PhaseSymmetry.md) | Which phases can a sequence of row repetitions distinguish? | — |
| [TerminalOffsets](all_bases/notes/common/TerminalOffsets.md) | Localizing all terminal offsets without a signed starting calculation | — |
| [MovableClock](all_bases/notes/common/MovableClock.md) | A movable carry in place of a signed starting case | — |
| [TwoDescents](all_bases/notes/common/TwoDescents.md) | Two descents and one choice of drift in bases six and ten | — |
| [DirectEnding](all_bases/notes/common/DirectEnding.md) | Ending the comparison at the first large carry | — |

### Sufficient hypotheses and finite tests

| Note | Subject | Checks and code |
|---|---|---|
| [FiniteExit](all_bases/notes/common/FiniteExit.md) | Crossing all higher powers from one finite clock interval | — |
| [FiniteBounds](all_bases/notes/common/FiniteBounds.md) | Finite bounds for the increasing clock | — |
| [FiniteSigned](all_bases/notes/common/FiniteSigned.md) | Descending to a finite set of signed outputs | — |
| [SignedChoice](all_bases/notes/common/SignedChoice.md) | Signed descent for many heights without a lag test | [verify_height_choices](all_bases/notes/common/verify_height_choices.py) |
| [FiniteReduction](all_bases/notes/common/FiniteReduction.md) | From finite local tests to a uniform bound on meeting classes | — |
| [HeightChoices](all_bases/notes/common/HeightChoices.md) | A finite class bound assuming exact exit at the computable upper threshold | [verify_height_choices](all_bases/notes/common/verify_height_choices.py) |
| [FinitePairs](all_bases/notes/common/FinitePairs.md) | Pairing phases by changing the row width | — |
| [FiniteAlternation](all_bases/notes/common/FiniteAlternation.md) | Alternating phases on one ordinary clock | — |
| [PhaseChoices](all_bases/notes/common/PhaseChoices.md) | Sorting several critical coefficients by row repetitions without a separate lag test | [verify_phase_choices](all_bases/notes/common/verify_phase_choices.py) |
| [RepeatedPassages](all_bases/notes/common/RepeatedPassages.md) | At most the phases preceding a maximal threshold under the exact early exit hypothesis, without a restriction on threshold order | [verify_repeated_passages](all_bases/notes/common/verify_repeated_passages.py) |
| [LargeBaseReduction](all_bases/notes/common/LargeBaseReduction.md) | Three sufficient routes for a nonzero label and the remaining comparison | — |
| [BaseScales](all_bases/notes/common/BaseScales.md) | Magnitudes of three base-dependent conditions and a sharper split of the per-period and repetition bounds, without a numerical sufficient cutoff | [rational checks](all_bases/notes/common/verify_base_scales.py) |

## Rivers in arbitrary bases

### First exits and persistent classes

| Note | Subject | Checks and code |
|---|---|---|
| [ExitCertificate](all_bases/notes/rivers/ExitCertificate.md) | A finite exit certificate and its range | [exit_oracle](all_bases/notes/rivers/exit_oracle.py) · [verify_exit_ranks](all_bases/notes/rivers/verify_exit_ranks.py) |
| [CommonPair](all_bases/notes/rivers/CommonPair.md) | A common pair for many drifts if the conjecture fails | — |
| [SmallerDrifts](all_bases/notes/rivers/SmallerDrifts.md) | One tuple stays disjoint from a fixed lower drift through almost a power, with an explicit rank cost for the whole progression | [verify_drift_tests](all_bases/notes/rivers/verify_drift_tests.py) |
| [CommonTransversals](all_bases/notes/rivers/CommonTransversals.md) | Common transversals at different drifts | [verify_transversals](all_bases/notes/rivers/verify_transversals.py) |
| [TowerPartitions](all_bases/notes/rivers/TowerPartitions.md) | One partition across a tower of exit scales | [verify_tower](all_bases/notes/rivers/verify_tower.py) |
| [NaturalRanks](all_bases/notes/rivers/NaturalRanks.md) | How a finite exit rank propagates to smaller drifts | [verify_natural_ranks](all_bases/notes/rivers/verify_natural_ranks.py) |
| [RisingEdges](all_bases/notes/rivers/RisingEdges.md) | A witness with an increasing first step | [verify_rising_edges](all_bases/notes/rivers/verify_rising_edges.py) |
| [RankDensity](all_bases/notes/rivers/RankDensity.md) | Most exit sets persist under changes of drift | — |
| [CutColors](all_bases/notes/rivers/CutColors.md) | A one-step interval representing every earlier class | [verify_cut_colors](all_bases/notes/rivers/verify_cut_colors.py) |

### Selecting a neighboring pair as the drift varies

| Note | Subject | Checks and code |
|---|---|---|
| [AffineWindows](all_bases/notes/rivers/AffineWindows.md) | Moving pairs, neighborhoods of their orbits and the exit test | [verify_affine_windows](all_bases/notes/rivers/verify_affine_windows.py) |
| [AffineCarries](all_bases/notes/rivers/AffineCarries.md) | Separating carry locations with signed slopes | [verify_affine_carries](all_bases/notes/rivers/verify_affine_carries.py) · [verify_affine_roots](all_bases/notes/rivers/verify_affine_roots.py) |
| [AffineMixing](all_bases/notes/rivers/AffineMixing.md) | Low residues when the start and drift move together | [verify_affine_mixing](all_bases/notes/rivers/verify_affine_mixing.py) |
| [DigitRules](all_bases/notes/rivers/DigitRules.md) | Quantitative bounds for digit-sum formulas under a noncancellation condition | — |
| [DigitSpace](all_bases/notes/rivers/DigitSpace.md) | Removing cancellation for fixed formulas and counting local descriptions | [verify_digit_space](all_bases/notes/rivers/verify_digit_space.py) |
| [CarryAction](all_bases/notes/rivers/CarryAction.md) | Translating orbit digits and identifying invariant probability laws | [verify_carry_action](all_bases/notes/rivers/verify_carry_action.py) |
| [RealLines](all_bases/notes/rivers/RealLines.md) | Uniformity over bounded real slopes and curves with small slope variation | — |
| [WitnessIncrements](all_bases/notes/rivers/WitnessIncrements.md) | Information about a witness position contained in its increments | — |
| [FiniteSelectors](all_bases/notes/rivers/FiniteSelectors.md) | Why a bounded-state digit selector misses almost all persistent witnesses | — |
| [BlockVariation](all_bases/notes/rivers/BlockVariation.md) | The two substitutions used in the finite automaton argument | [verify_block_rectangle](all_bases/notes/rivers/verify_block_rectangle.py) |

### Counting and local coalescence

| Note | Subject | Checks and code |
|---|---|---|
| [SparseBoundary](all_bases/notes/rivers/SparseBoundary.md) | A sublinear bound in the iterated logarithm for every base | — |
| [CutoffMaximum](all_bases/notes/rivers/CutoffMaximum.md) | Last cutoff with at most $k$ components before that cutoff, on all bases, and the lower envelope on each label | [verify_cutoff_maximum](all_bases/notes/rivers/verify_cutoff_maximum.py) |
| [ConsecutiveTerminals](all_bases/notes/rivers/ConsecutiveTerminals.md) | Exact inverse for the longest run of adjacent last vertices and its suffix | [verify_cutoff_maximum](all_bases/notes/rivers/verify_cutoff_maximum.py) |
| [FirstExitDensity](all_bases/notes/rivers/FirstExitDensity.md) | Sharp leading coefficient in the minimum number of distinct positions just beyond a cutoff, using the density of generated integers | [verify_first_exit_density](all_bases/notes/rivers/verify_first_exit_density.py) |
| [CutoffDelay](all_bases/notes/rivers/CutoffDelay.md) | With starts through $M$, a fixed number of classes requires at least order $(\log_b^* M)^2/\log(2+\log_b^* M)$ extra positions in every base. A quadratic allowance suffices on a sequence for all large bases | [verify_cutoff_delay](all_bases/notes/rivers/verify_cutoff_delay.py) |
| [ExplicitCeilings](all_bases/notes/rivers/ExplicitCeilings.md) | Explicit comparison constants for sparse clocks | — |
| [SparseClocks](all_bases/notes/rivers/SparseClocks.md) | A polylogarithmic bound in the iterated logarithm | [verify_sparse_clocks](all_bases/notes/rivers/verify_sparse_clocks.py) |
| [EarlyFilter](all_bases/notes/rivers/EarlyFilter.md) | Removing the earliest possible crossings before counting active prefixes | [verify_early_filter](all_bases/notes/rivers/verify_early_filter.py) |
| [FirstExcursionCount](all_bases/notes/rivers/FirstExcursionCount.md) | Counting at the exact finite growth threshold. The class exponent for $b\ge11$ drops to $\lceil b/3\rceil+\lceil3b/8\rceil-2$ | [verify_first_excursion_count](all_bases/notes/rivers/verify_first_excursion_count.py) |
| [SmallTerminal](all_bases/notes/rivers/SmallTerminal.md) | A common finite list of small terminal values for arbitrary large resets | [verify_height_choices](all_bases/notes/common/verify_height_choices.py) |
| [SecondaryCompression](all_bases/notes/rivers/SecondaryCompression.md) | A second compression on a smaller scale inside a signed row | [verify_secondary_compression](all_bases/notes/rivers/verify_secondary_compression.py) |
| [SublinearExponent](all_bases/notes/rivers/SublinearExponent.md) | An exponent sublinear in the radix for the number of meeting classes up to a cutoff | [verify_sparse_threshold](all_bases/notes/rivers/verify_sparse_threshold.py) |
| [RowRegions](all_bases/notes/rivers/RowRegions.md) | Groups of rows where a repetition is forced and a tail with at most one repetition | [verify_sparse_threshold](all_bases/notes/rivers/verify_sparse_threshold.py) |
| [CriticalRows](all_bases/notes/rivers/CriticalRows.md) | At most two row repetitions on a long physical block tuned to the upper threshold | [verify_critical_rows](all_bases/notes/rivers/verify_critical_rows.py) |
| [LowDigits](all_bases/notes/rivers/LowDigits.md) | Low digits along a digital river | — |
| [LocalDigits](all_bases/notes/rivers/LocalDigits.md) | A growing number of low digit observations on arbitrary intervals, uniformly even for arbitrary prescribed integer shifts at the different clocks | [verify_local_digits](all_bases/notes/rivers/verify_local_digits.py) |
| [Fixed local digit law](all_bases/notes/rivers/LeanLocalLaw.md) | Joint uniformity at fixed depth and meeting of nearby starts on long intervals, at every radix. | [product law](all_bases/lean/Classification/General/PreLawUniform.lean) · [nearby meeting](all_bases/lean/Classification/General/PreLawMeet.lean) |
| [Image nets](all_bases/notes/rivers/LeanImageNet.md) | Bounded gaps before a finite sequence of digit additions give a metric net outside a sparse set. | [concentration](all_bases/lean/Classification/General/PreNetSpread.lean) · [interval theorem](all_bases/lean/Classification/General/PreNetImage.lean) |
| [Terminal record counts](all_bases/notes/rivers/LeanRecordCounts.md) | Loss of image size at successive orders and the two-height selection argument. | [count bound](all_bases/lean/Classification/General/PreGraphTower.lean) · [selection](all_bases/lean/Classification/General/PreChainSelect.lean) |
| [IndividualWords](all_bases/notes/rivers/IndividualWords.md) | Prescribed low-digit words on every orbit, with polynomial bounds in digit length | [verify_individual_words](all_bases/notes/rivers/verify_individual_words.py) |
| [ModularWords](all_bases/notes/rivers/ModularWords.md) | Exact criterion for any finite modular word on one orbit and single visits at growing moduli | [verify_modular_words](all_bases/notes/rivers/verify_modular_words.py) |
| [OrbitNeighborhoods](all_bases/notes/rivers/OrbitNeighborhoods.md) | Simultaneous perturbation bounds along prescribed orbits and necessary separation | [local check](all_bases/notes/rivers/verify_simultaneous.py) |
| [CommonSpacing](all_bases/notes/rivers/CommonSpacing.md) | Simultaneous lower bounds on same-phase distances for distinct classes at one cut | [verify_common_spacing](all_bases/notes/rivers/verify_common_spacing.py) |
| [RelativeSpacing](all_bases/notes/rivers/RelativeSpacing.md) | Simultaneous approaches and a power saving relative to the local step | [verify_spacing](all_bases/notes/rivers/verify_spacing.py) |
| [MatchedSpacing](all_bases/notes/rivers/MatchedSpacing.md) | Simultaneous relative upper and logarithmic lower bounds at the same visits | [verify_matched_spacing](all_bases/notes/rivers/verify_matched_spacing.py) |
| [LowSpacing](all_bases/notes/rivers/LowSpacing.md) | A common cut combining distance bounds at the iterated-logarithm scale | [verify_spacing](all_bases/notes/rivers/verify_spacing.py) |
| [FeedbackWords](all_bases/notes/rivers/FeedbackWords.md) | Finite-state choices of the step and a stopping criterion | — |
| [Brackets](all_bases/notes/rivers/Brackets.md) | Tracking an interval with like-colored ends under two drift choices | [verify_brackets](all_bases/notes/rivers/verify_brackets.py) |
| [MinimalShift](all_bases/notes/rivers/MinimalShift.md) | Invariance at the smallest phase-preserving drift difference | [verify_individual_words](all_bases/notes/rivers/verify_individual_words.py) |
| [EdgeChoices](all_bases/notes/rivers/EdgeChoices.md) | No bounded look ahead can locate all changes of a separating invariant | [verify_edge_choices](all_bases/notes/rivers/verify_edge_choices.py) |
| [ActiveEdges](all_bases/notes/rivers/ActiveEdges.md) | Predicting the changing child of an active parent including falls | [verify_active_carries](all_bases/notes/rivers/verify_active_carries.py) |
| [HighCarryMeetings](all_bases/notes/rivers/HighCarryMeetings.md) | Simultaneous meetings across selected large carries and separated neighborhoods | [verify_active_carries](all_bases/notes/rivers/verify_active_carries.py) |
| [DoubleFold](all_bases/notes/rivers/DoubleFold.md) | A four-step meeting at any sufficiently high carry in a shorter interval of drifts | [verify_double_fold](all_bases/notes/rivers/verify_double_fold.py) |
| [CausalEdges](all_bases/notes/rivers/CausalEdges.md) | No causal prediction of a changing child even with unrestricted choices at falls | [verify_double_fold](all_bases/notes/rivers/verify_double_fold.py) |
| [FutureEdges](all_bases/notes/rivers/FutureEdges.md) | A growing look ahead with unrestricted choices at all falling edges | [verify_future_edges](all_bases/notes/rivers/verify_future_edges.py) |
| [CarryProcess](all_bases/notes/rivers/CarryProcess.md) | Coalescence for a random carry process | — |
| [LocalMeeting](all_bases/notes/rivers/LocalMeeting.md) | Equal-time coalescence for almost every translate in every base | — |
| [UniformWindows](all_bases/notes/rivers/UniformWindows.md) | Uniform local coalescence in every interval | [verify_uniform_windows](all_bases/notes/rivers/verify_uniform_windows.py) |
| [NeighborThreshold](all_bases/notes/rivers/NeighborThreshold.md) | A density threshold for nonmeeting neighbors | — |
| [ReturnWindows](all_bases/notes/rivers/ReturnWindows.md) | Counting changes between successive returns to a phase | [verify_return_windows](all_bases/notes/rivers/verify_return_windows.py) |
| [InvariantMatrix](all_bases/notes/rivers/InvariantMatrix.md) | The matrix rank required of an invariant separating two classes within one label | [verify_invariant_matrix](all_bases/notes/rivers/verify_invariant_matrix.py) |
| [TwoLocalDrifts](all_bases/notes/rivers/TwoLocalDrifts.md) | Steering within two consecutive blocks and distinguishing prefix partitions | [verify_two_drifts](all_bases/notes/rivers/verify_two_drifts.py) |
| [TwoDriftSeparation](all_bases/notes/rivers/TwoDriftSeparation.md) | All spacings divisible by the radix minus one and linearly many distinct prefix partitions | [verify_brackets](all_bases/notes/rivers/verify_brackets.py) |
| [SparseControl](all_bases/notes/rivers/SparseControl.md) | Phase alignment with changes only at sparse rows and a polynomial list of witness locations | [verify_sparse_control](all_bases/notes/rivers/verify_sparse_control.py) |
| [SingleTarget](all_bases/notes/rivers/SingleTarget.md) | One pair per surviving candidate, the obstruction at equal times and the gcd of meeting lags | [verify_single_target](all_bases/notes/rivers/verify_single_target.py) |
| [LinearWindows](all_bases/notes/rivers/LinearWindows.md) | Coalescence on intervals of linear width at selected rows, and a limit on the width to the left | [verify_linear_windows](all_bases/notes/rivers/verify_linear_windows.py) |
| [BroadRows](all_bases/notes/rivers/BroadRows.md) | Near-full rows on one label, a common fraction for all labels and the actual orbits missing them | [verify_broad_rows](all_bases/notes/rivers/verify_broad_rows.py) |
| [RowMargins](all_bases/notes/rivers/RowMargins.md) | For all $b\ge11$, a common physical merger on a linear right interval and a left interval losing only $(\log_b^*h)/D+O_b(1)$ digits on a density-one set of heights | [verify_row_margins](all_bases/notes/rivers/verify_row_margins.py) |
| [CriticalRowWindows](all_bases/notes/rivers/CriticalRowWindows.md) | Physical entry intervals at the minimum exact finite growth threshold. The first offset lies in a common narrow range, with at most one extra step | [verify_jump_lifetime](all_bases/notes/comparison/verify_jump_lifetime.py) |
| [BandRows](all_bases/notes/rivers/BandRows.md) | Single-drift meeting intervals by corrected phase for every $b\ge128$. The width on the left exceeds $P/150$ for $b\ge256$ | [verify_fast_band](all_bases/notes/comparison/verify_fast_band.py) |
| [PowerActivation](all_bases/notes/rivers/PowerActivation.md) | Selecting an actual carry at sparse power clocks. More classes than the period require growth of the short exit rank at every large order | [verify_power_activation](all_bases/notes/rivers/verify_power_activation.py) |
| [SparseCenters](all_bases/notes/rivers/SparseCenters.md) | All sparse centers at one carry for $b\ge128$. A bounded drift change gives a short natural test of rank $O_b(1+R_h/\sqrt h)$ | [checks](all_bases/notes/rivers/verify_sparse_centers.py) |
| [PowerAfterHold](all_bases/notes/rivers/PowerAfterHold.md) | On a density-one set of heights the power selection works one above the exact threshold. With passage at that coefficient, excess classes require inputs in many separated ranges of magnitude | [checks](all_bases/notes/rivers/verify_power_after_hold.py) |
| [WeightedBridge](all_bases/notes/rivers/WeightedBridge.md) | Conditional four-block merger at a fixed base using one digit weight, the exact peak thresholds and the clock-one start after shortening a shift | [verify_weighted_bridge](all_bases/notes/rivers/verify_weighted_bridge.py) |
| [TerminalGap](all_bases/notes/rivers/TerminalGap.md) | A finite descent eliminates the 1,094 width-one endpoint assumptions in bases 11–127 | [Lean theorem](all_bases/lean/Classification/General/OrdinaryExit.lean) · [row reduction](all_bases/lean/Classification/General/StartCriterion.lean) · [native integration](all_bases/lean/Classification/Native/Post.lean) |
| [WideDelay](all_bases/notes/rivers/WideDelay.md) | Two rational weights bound delayed portions of the 29 wide groups, conditional on exclusion of a unit-slope line at the lower coefficient. | [price tests](all_bases/lean/Classification/General/WidePrice.lean) · [iteration](all_bases/lean/Classification/General/WideDelay.lean) · [endpoint theorem](all_bases/lean/Classification/General/WideExit.lean) |
| [UnitWitness](all_bases/notes/rivers/UnitWitness.md) | Four digits of relative precision force passage in every phase of a marked group at arbitrarily large common orders. | [phase selection](all_bases/lean/Classification/General/UnitTurn.lean) · [exclusion](all_bases/lean/Classification/General/UnitWitness.lean) · [criterion](all_bases/lean/Classification/General/UnitCriterion.lean) |
| [Loss propagation from order seven](all_bases/lean/Classification/General/UnitSeven.lean) | A four-digit window covers orders 7–16. Larger orders reuse the bounded-start peak estimates. [The aggregate](all_bases/lean/Classification/Native/UnitData.lean) leaves one initial loss per marked group. | [checker](all_bases/lean/Classification/General/UnitEval.lean) · [audit](all_bases/lean/check-units.ps1) |
| [Order-seven seeds](all_bases/lean/Classification/General/SeedCover.lean) | One certified initial loss in each of the 29 marked groups. [The coalescence criterion](all_bases/lean/Classification/Native/SeedData.lean) needs only early exits for 11–127. | [front](all_bases/lean/Classification/General/SeedEval.lean) · [long trace](all_bases/lean/Classification/General/LongCell.lean) · [audit](all_bases/lean/check-seeds.ps1) |
| [Final clock cells](all_bases/notes/rivers/ExitTerminal.md) | 5,185 terminal phases support 1,663 signed requests. [The conditional step](all_bases/lean/Classification/Native/ExitData.lean) takes the prefix and centered inputs. | [generator](all_bases/notes/rivers/emit_exit.py) · [exporter](all_bases/notes/rivers/exit_words.c) · [audit](all_bases/lean/check-exits.ps1) |
| [Lean proof through 256](all_bases/notes/rivers/LeanThrough256.md) | Full equivalence for all nonnegative drifts with native arithmetic. | [classification](all_bases/lean/Classification/Native/Through256.lean) · [signed comparison](all_bases/lean/Classification/General/PreExtractLaw.lean) · [window prices](all_bases/notes/rivers/emit_window_prices.py) · [verification](all_bases/lean/check-prehold.ps1) |
| [Arbitrary radices in Lean](all_bases/notes/rivers/LeanArbitraryRadix.md) | Conditional all-base classification, independent of the physical starting points and drift. | [remaining input](all_bases/lean/Classification/General/RadixRemaining.lean) · [assembly](all_bases/lean/Classification/Native/FromLarge.lean) |
| [Tracking at variable order](all_bases/notes/rivers/LeanVariableMesh.md) | Short witnesses and a common row bound for all bases from 128. | [projection](all_bases/lean/Classification/General/RadixProject.lean) · [tracking](all_bases/lean/Classification/General/PreTrack.lean) |
| [Discrete crossing estimates](all_bases/notes/rivers/LeanCrossing.md) | Harmonic delay from integer thresholds and cofinal hits. | [profile](all_bases/lean/Classification/General/RadixCrossRecurrence.lean) · [certificate](all_bases/lean/Classification/General/RadixCrossCertificate.lean) |
| [Lean proof through 127](all_bases/notes/rivers/LeanThrough127.md) | All permitted starts and all nonnegative drifts. [The theorem](all_bases/lean/Classification/Native/Through127.lean) uses native arithmetic. | [classification](all_bases/lean/check-through127.ps1) · [words](all_bases/lean/check-words.ps1) · [centers](all_bases/lean/check-centers.ps1) · [recovery](all_bases/lean/check-recover.ps1) · [reverse graphs](all_bases/lean/check-reverse.ps1) |
| [LaunchRectangles](all_bases/notes/rivers/LaunchRectangles.md) | A necessary rectangular pattern of unsuccessful critical launches, read across physical blocks and at multiple cuts within each block, with only a common early exit | [verify_launch_rectangles](all_bases/notes/rivers/verify_launch_rectangles.py) |
| [UnitWeights](all_bases/notes/comparison/UnitWeights.md) | First supported unit speeds at fixed bases, a late allowance of one plus the coefficient difference, and a necessary rectangle of positive-lead tags | [verify_unit_weights](all_bases/notes/comparison/verify_unit_weights.py) |
| [ZeroLeadRows](all_bases/notes/rivers/ZeroLeadRows.md) | A short sequence of fast cells removes multiplicities caused by hits exactly at the deadline, with an explicit two-record example | [verify_zero_lead_rows](all_bases/notes/rivers/verify_zero_lead_rows.py) |
| [HalfRows](all_bases/notes/rivers/HalfRows.md) | One drift for all nonzero labels in every base from 128, covering more than half a row, with a low-digit path bound for the first fast coefficient | [verify_half_rows](all_bases/notes/rivers/verify_half_rows.py) |
| [OrbitRuns](all_bases/notes/rivers/OrbitRuns.md) | A fixed-base period bound unless one orbit contains two prescribed runs of unsuccessful launches with different step sizes | [verify_orbit_runs](all_bases/notes/rivers/verify_orbit_runs.py) |
| [FastDelay](all_bases/notes/comparison/FastDelay.md) | At first fast speed, a late launch covers at most 30 percent of the full distance when the coefficient gap is at most 0.68 times the base | [verify_fast_delay](all_bases/notes/comparison/verify_fast_delay.py) |
| [BothSpeeds](all_bases/notes/rivers/BothSpeeds.md) | A conditional full meeting criterion from paired unit and fast launch failures on opposite sides of a hold, including the residue coupling | [verify_both_speeds](all_bases/notes/rivers/verify_both_speeds.py) |
| [WideFast](all_bases/notes/comparison/WideFast.md) | A fast launch must exceed seven eighths of a cell. At most (b−1)/2 critical fast records in a minimal orbit, including all zero leads | [verify_wide_fast](all_bases/notes/comparison/verify_wide_fast.py) |
| [FastChains](all_bases/notes/comparison/FastChains.md) | At the coefficient just above the fast line, a shortfall on a long run forces an explicit loss in a partial map of records | [checks](all_bases/notes/comparison/verify_wide_fast.py) |
| [ShortRelease](all_bases/notes/rivers/ShortRelease.md) | Success from a whole neighborhood of a power minus its predecessor forces the held clock into a shorter interval | [verify_short_release](all_bases/notes/rivers/verify_short_release.py) |
| [DenseEntry](all_bases/notes/rivers/DenseEntry.md) | Distinct phases cost distinct components. Positive-density coverage and the lead-graph criterion on an explicit range of unit and fast coefficients from base 128 | [checks](all_bases/notes/rivers/verify_short_release.py) |
| [CellCeiling](all_bases/notes/comparison/CellCeiling.md) | One short interval closes the unrestricted upper estimate at the half-base coefficient plus four, for every base from 128 | [bounded bases](all_bases/notes/comparison/verify_cell_ceiling.c), [unbounded bases](all_bases/notes/comparison/verify_uniform_ceiling.c) |
| [DeepPassage](all_bases/notes/comparison/DeepPassage.md) | A finite descent of weighted clock intervals gives the upper estimate at all orders beyond an explicit threshold | [arithmetic](all_bases/notes/comparison/verify_mesh_passage.py) |
| [MeshPassage](all_bases/notes/comparison/MeshPassage.md) | Sparse spatial shifts cover the remaining orders down to 23. A hit projects to a short witness with the same tag | [checks](all_bases/notes/comparison/verify_mesh_passage.py) |
| [MeshTracking](all_bases/notes/comparison/MeshTracking.md) | One additional unit gives the lower passage after any actual fast hit for every base from 128 | [checks and reverse words](all_bases/notes/comparison/verify_mesh_passage.py) |
| [NextFastTable](all_bases/notes/comparison/NextFastTable.md) | A single fast record per tag one unit above the threshold, under a residue test | [checks](all_bases/notes/rivers/verify_wrap_windows.py) |
| [WrapWindows](all_bases/notes/rivers/WrapWindows.md) | Count the failure cost across spatial digits for one prescribed final phase | [checks](all_bases/notes/rivers/verify_wrap_windows.py) |
| [FixedFastTransfer](all_bases/notes/rivers/FixedFastTransfer.md) | Reverse a failed fast input from base 1024 under explicit hypotheses, giving a meeting criterion without lead restrictions | [checks](all_bases/notes/rivers/verify_wrap_windows.py) |
| [FixedBaseWindows](all_bases/notes/rivers/FixedBaseWindows.md) | Count the next hit to remove multiplicity across digits, and use two inner intervals to lower the conditional transfer to base 128 | [integer certificate](all_bases/notes/rivers/verify_fixed_base_windows.py) |
| [FourUnitSurvival](all_bases/notes/comparison/FourUnitSurvival.md) | Four units above ordered growth suffice for survival and positive lower speed on every rotation orbit from base 128 | [checks](all_bases/notes/comparison/verify_four_unit_survival.py) |
| [FractionalTracking](all_bases/notes/comparison/FractionalTracking.md) | Convert a relative error in a finite witness into bounded deficit at every large order, for speed one or speed b | [checks](all_bases/notes/comparison/verify_fractional_tracking.py) |
| [FastTrialGap](all_bases/notes/comparison/FastTrialGap.md) | Below the first fast coefficient by five units there is a uniform relative gap. The finite bracket has width four at every base from 128 | [checks](all_bases/notes/comparison/verify_fractional_tracking.py) |
| [UnitMesh](all_bases/notes/comparison/UnitMesh.md) | Five candidates for the first unit line under explicit weight inequalities, with a signed passage at the upper endpoint | [checks](all_bases/notes/comparison/verify_fractional_tracking.py) |
| [AdjacentFast](all_bases/notes/comparison/AdjacentFast.md) | A failure forces a string of intervals for the fast coefficients, with drops of at most one | [checks](all_bases/notes/rivers/verify_binary_returns.py) |
| [BinaryReturns](all_bases/notes/rivers/BinaryReturns.md) | Conditional coalescence except for two families of binary periods and 41 further labels, from base 128 | [short range](all_bases/notes/rivers/verify_binary_returns.py), [middle range](all_bases/notes/rivers/verify_binary_returns.c) |
| [IntervalLift](all_bases/notes/comparison/IntervalLift.md) | One successful launch per prefix suffices for a simultaneous lower estimate on a whole interval | [checks](all_bases/notes/rivers/verify_early_release.py) |
| [EarlyRelease](all_bases/notes/rivers/EarlyRelease.md) | Exclude the earlier hold alternative through a three-unit gap in a specified coefficient band | [checks](all_bases/notes/rivers/verify_early_release.py) |
| [LastReset](all_bases/notes/comparison/LastReset.md) | Bound the number of terminal states while varying the reset height at a fixed order | [checks](all_bases/notes/rivers/verify_last_reset.py) |
| **[FastPlacement](all_bases/notes/rivers/FastPlacement.md)** | A positive fraction of a short height interval joins every nonzero label separately, with growing leads, growing overshoots and bounded differences of counts | [Lean for the two transfers](all_bases/lean/Classification/General/FastPlacement.lean) · [coordinate checks](all_bases/notes/rivers/verify_last_reset.py) |
| [VariableHeights](all_bases/notes/rivers/VariableHeights.md) | Exclude a whole range of earlier holds with one preceding fast test and a shared width and length inequality | [checks](all_bases/notes/rivers/verify_last_reset.py) |
| [BackwardPhases](all_bases/notes/rivers/BackwardPhases.md) | Reverse the last input phases and eliminate all label exceptions to BinaryReturns under its coefficient and passage hypotheses | [case generation](all_bases/notes/rivers/verify_backward_phases.py), [finite inverse test](all_bases/notes/rivers/verify_backward_phases.c) |
| [OrderedCharge](all_bases/notes/comparison/OrderedCharge.md) | A finite potential on successive doubling phases and units digits bounds every first fast coefficient | [Lean checker](all_bases/lean/Classification/General/OrderedCheck.lean) · [integer certificates](all_bases/notes/comparison/verify_ordered_charge.c), [summary](all_bases/notes/comparison/verify_ordered_charge.py) |
| [BlockPotentials](all_bases/notes/comparison/BlockPotentials.md) | A finite graph for the forward speed and the reverse deficit, retaining a whole clock row | [graph and certificate checks](all_bases/notes/comparison/block_potentials.c) |
| [DigitWitness](all_bases/notes/comparison/DigitWitness.md) | A short signed comparison gives a common early exit and bounds on the finite-peak thresholds. The [Lean proof](all_bases/lean/Classification/Native/CommonExit.lean) supplies the early exit through base 256. | [search](all_bases/notes/comparison/verify_digit_witness.c) · [checks](all_bases/notes/comparison/verify_digit_witness.py) · [inputs](all_bases/notes/comparison/emit_witness.py) · [Lean test](all_bases/lean/check-witness.ps1) · [combined proof](all_bases/lean/check-early.ps1) |
| [RadixBand](all_bases/notes/rivers/RadixBand.md) | An orbit-dependent entrance allowance and certificates on 730 of 742 nonzero cycles at bases 128 through 256 | [phase test](all_bases/notes/rivers/verify_radix_band.c), [combination](all_bases/notes/rivers/verify_radix_band.py) |
| [FullBand](all_bases/notes/rivers/FullBand.md) | Complete the meeting criterion for all labels and all drifts in every base from 128 through 256 | [joint verifier](all_bases/notes/rivers/verify_full_band.py) |
| [PhaseCover](all_bases/notes/rivers/PhaseCover.md) | Cover the initial phases by two-digit shifts and infer the lower coefficient needed at a trial upper coefficient | [driver](all_bases/notes/rivers/verify_phase_cover.py) · [search](all_bases/notes/rivers/search_phase_cover.c) · [replay](all_bases/notes/rivers/replay_phase_cover.c) |
| [PackedCharge](all_bases/notes/rivers/PackedCharge.md) | Two contiguous updates per possible jump for the ordered potential, with scalar verification | [C implementation](all_bases/notes/rivers/packed_charge.c) · [joint checks](all_bases/notes/rivers/verify_packed_charge.py) |
| [DigitBlocks](all_bases/notes/rivers/DigitBlocks.md) | Reuse within a row and an interval construction for checking a two-digit certificate in $O((1+m)\ell b^{3/2}\log b)$ word operations | [C replay](all_bases/notes/rivers/digit_blocks.c) · [reuse checks](all_bases/notes/rivers/verify_digit_blocks.py) · [interval tests](all_bases/notes/rivers/verify_dyadic_blocks.py) |
| [BinaryWidth](all_bases/notes/comparison/BinaryWidth.md) | The width between the two estimates is bounded below by the smaller of 1/24 and half the reciprocal binary length | [rational checks](all_bases/notes/comparison/verify_binary_width.py) |
| [FastFloor](all_bases/notes/comparison/FastFloor.md) | The ordered potential gives an explicit lower bound with leading constant one on all nonzero labels, without enumeration | [rational checks](all_bases/notes/comparison/verify_binary_width.py) |
| [FastMoment](all_bases/notes/comparison/FastMoment.md) | Three bits in a binary run give a uniform lower bound on the fast coefficient relative to the limiting unit cost | [checks](all_bases/notes/comparison/verify_fast_moment.py) |
| [CircularReturns](all_bases/notes/rivers/CircularReturns.md) | The difference at successive zeros rules out decreasing gaps and bounds equal gaps by the preceding spacing | [endpoint inequalities](all_bases/notes/rivers/verify_spacing_bounds.py) |
| [WiderGap](all_bases/notes/rivers/WiderGap.md) | At $b\ge10000$ the conditional physical test allows $g_i-c\le0.68b$ on every rotation orbit | [checks](all_bases/notes/rivers/verify_wider_gap.py) |
| [OrbitWidth](all_bases/notes/rivers/OrbitWidth.md) | An orbit-dependent entrance bound cancels the first actual unit coefficient in the weight condition | [checks](all_bases/notes/rivers/verify_orbit_width.py) |
| [DelayedWidth](all_bases/notes/rivers/DelayedWidth.md) | Two weights and a delayed-entry induction allow a larger error in the fixed-base criterion | [checks](all_bases/notes/comparison/verify_crossing_times.py) |
| [HarmonicEntrance](all_bases/notes/rivers/HarmonicEntrance.md) | A conditional meeting criterion with an explicit width tending to one in the normalized variables | [checks](all_bases/notes/rivers/verify_harmonic_entrance.py) |
| **[SingleCost](all_bases/notes/rivers/SingleCost.md)** | Second hand proof for sufficiently large bases. A single comparison accuracy suffices over all nonzero labels, with no split by period | [checks](all_bases/notes/rivers/verify_single_cost.py) |
| **[EffectiveTail](all_bases/notes/rivers/EffectiveTail.md)** | Explicit hand proof candidate for every integer radix $b\ge2^{256}$, all permitted starts and all fixed nonnegative drifts | [checks](all_bases/notes/rivers/verify_effective_tail.py) |
| **[EightScales](all_bases/notes/rivers/EightScales.md)** | Hand proof candidate covering every integer radix $b\ge2^{128}$. Two precision choices for arbitrary periods suffice | [checks](all_bases/notes/rivers/verify_eight_scales.py) |
| **[SevenOrEight](all_bases/notes/rivers/SevenOrEight.md)** | Hand proof candidate covering every integer radix $b\ge2^{96}$, using three choices of precision | [checks](all_bases/notes/rivers/verify_seven_or_eight.py) |
| **[PeriodicBarrier](all_bases/notes/rivers/PeriodicBarrier.md)** | Hand proof candidate covering all integer bases $b\ge2^{80}$ by a periodic barrier after six or seven scales | [checks](all_bases/notes/rivers/verify_periodic_barrier.py) |
| **[IntegratedComparison](all_bases/notes/rivers/IntegratedComparison.md)** | Hand proof candidate covering every integer radix $b\ge2^{64}$ with absolute bounds on the period counts and velocity integrals | [checks](all_bases/notes/rivers/verify_integrated_comparison.py) |
| [CentralComparison](all_bases/notes/rivers/CentralComparison.md) | Hand proof candidate covering every integer radix $b\ge2^{56}$ by restricting the final velocity estimate to the central costs | [checks](all_bases/notes/rivers/verify_central_comparison.py) |
| [TransportComparison](all_bases/notes/rivers/TransportComparison.md) | Hand proof candidate for all $b\ge2^{48}$ using exact cost transport and two successive lower gains | [checks](all_bases/notes/rivers/verify_transport_comparison.py) |
| [TaperedComparison](all_bases/notes/rivers/TaperedComparison.md) | All integer bases $b\ge2^{42}$ by the width ratio and the full profile on shorter cycles | [checks](all_bases/notes/rivers/verify_tapered_comparison.py) |
| [VariationComparison](all_bases/notes/rivers/VariationComparison.md) | Every integer radix from $2^{38}$ by averaging on the entire excursion, with separate treatment at $\ell=b/2048$ | [checks](all_bases/notes/rivers/verify_variation_comparison.py) |
| **[CommonDepth](all_bases/notes/rivers/CommonDepth.md)** | All $b\ge2^{27}$ with one clock and height rule for every period and no radix scan | [scalar bounds](all_bases/notes/rivers/verify_common_depth.py) |
| **[MiddleDepth](all_bases/notes/rivers/MiddleDepth.md)** | 17 final speed tests from $2^{21}$ for $\ell\le b/48$, also for $\ell\le b/40$ from $2^{22}$, up to the common analytic range | [return and endpoint bounds](all_bases/notes/rivers/verify_middle_depth.py) |
| [ReturnMoments](all_bases/notes/comparison/ReturnMoments.md) | A mean-square bound gives a maximum deviation, and an integral lower bound for a descending passage gives a common drop of $1/4$ | [geometric estimates](all_bases/notes/rivers/verify_middle_depth.py) |
| **[ReflectionEnergy](all_bases/notes/comparison/ReflectionEnergy.md)** | The maximum deviation satisfies $8d^3\le m/\ell^2$ in both reflection cases | — |
| **[ReturnGrowth](all_bases/notes/comparison/ReturnGrowth.md)** | The first passage takes at most logarithmically many periods in the reciprocal reduction, with factor $1+\delta$ for a field dropping by $\delta$ | [integer counts](all_bases/notes/comparison/verify_return_growth.py) |
| **[LongPeriods](all_bases/notes/comparison/LongPeriods.md)** | The same clock for $\ell>b/40$. For $bf\ge2^{23}$ with $b\ge2^{22}$, two primitives and a projection suffice on 39 intervals of $b/\ell$ | [driver](all_bases/notes/comparison/verify_long_periods.py), [integer tests](all_bases/notes/comparison/long_periods.c), [shared kernels](all_bases/notes/comparison/phase_kernels.h) |
| [TemporalPrimitive](all_bases/notes/comparison/TemporalPrimitive.md) | The mean-zero primitive at the two ends of a moving integral costs $7/(24nP)$ after removing a finite polynomial | [oscillation and multiplier bounds](all_bases/notes/comparison/verify_long_periods.py) |
| [LogarithmicDepth](all_bases/notes/rivers/LogarithmicDepth.md) | One depth rule and one scalar weight for all $b\ge2^{32}$, independent of the factorization of $b-1$ | — |
| [ProfileEntrance](all_bases/notes/rivers/ProfileEntrance.md) | Passage from a moving phase average to integer clocks with a variable number of retained digits | — |
| [OrbitComparison](all_bases/notes/rivers/OrbitComparison.md) | Complete meeting criterion for $b\ge2^{36}$ by matching each entrance to its rotation orbit | [checks](all_bases/notes/rivers/verify_orbit_comparison.py) |
| **[ShiftedComparison](all_bases/notes/rivers/ShiftedComparison.md)** | Every base from $2^{34}$ by shifting the reference clock and accelerating the initial ascent | [checks](all_bases/notes/rivers/verify_shifted_comparison.py) |
| **[LayeredComparison](all_bases/notes/rivers/LayeredComparison.md)** | Every base from $2^{30}$ by a shared centered phase field, binary word counts and a four-digit return profile | [checks](all_bases/notes/rivers/verify_layered_comparison.py) |
| **[ClockComparison](all_bases/notes/rivers/ClockComparison.md)** | Meeting from $2^{28}$ using aligned clocks, a sharper fast bound and consecutive crossing times | [intervals](all_bases/notes/rivers/verify_clock_comparison.py), [phase sums](all_bases/notes/comparison/verify_clock_average.py) |
| **[OneCrossing](all_bases/notes/rivers/OneCrossing.md)** | Meeting in all bases from $2^{27}$ with a lower bound on the end of a return and a single lower-strip crossing | [checks](all_bases/notes/rivers/verify_one_crossing.py) |
| **[SignedEntrance](all_bases/notes/rivers/SignedEntrance.md)** | All bases from $2^{26}$. A signed first launch and a bound of $1/16$ on the first descending loss | [checks](all_bases/notes/rivers/verify_signed_entrance.py) |
| [BlockEntrance](all_bases/notes/rivers/BlockEntrance.md) | Every drift and start on labels with $b/\ell<2$ from $2^{24}$, or $b/\ell\le3.01$ from $2^{25}$ | [checks](all_bases/notes/rivers/verify_block_entrance.py) |
| [AlignedEntrance](all_bases/notes/rivers/AlignedEntrance.md) | All labels with $b/\ell\ge48$ from $2^{25}$ via clock matching and direct profiles | [checks](all_bases/notes/rivers/verify_aligned_entrance.py) |
| **[ThreeDigits](all_bases/notes/rivers/ThreeDigits.md)** | All bases from $2^{25}$. A three-digit profile at order five covers $3\le b/\ell<48$ and joins the two preceding estimates | [checks](all_bases/notes/rivers/verify_three_digits.py) |
| [MatchedRange](all_bases/notes/rivers/MatchedRange.md) | Every doubling period $\ell\le b/48$ at $b\ge 2^{24}$, using clock matching or five fractional parts | [checks](all_bases/notes/rivers/verify_matched_range.py) |
| [UniformEntrance](all_bases/notes/rivers/UniformEntrance.md) | All bases from $2^{24}$. The order-five transfer uses a one-third drop and a smaller final width | [checks](all_bases/notes/rivers/verify_uniform_entrance.py) |
| [CoupledRange](all_bases/notes/rivers/CoupledRange.md) | Every period $\ell\le b/48$ from $2^{23}$ by retaining the gain in the lower cost endpoint at order five | [checks](all_bases/notes/rivers/verify_coupled_range.py) |
| [ReducedDenominators](all_bases/notes/rivers/ReducedDenominators.md) | For $b\ge2^{22}$, all periods on labels of reduced denominator at most $b^2/2^{24}$, including every odd base from $2^{23}$ | [checks](all_bases/notes/rivers/verify_reduced_denominators.py) |
| [OrbitWeights](all_bases/notes/rivers/OrbitWeights.md) | A second harmonic lower bound and a one-cell delayed induction permit $\lambda_0 U\le.973$ in the stated range | [checks](all_bases/notes/rivers/verify_orbit_weights.py) |
| [CompactEntrance](all_bases/notes/rivers/CompactEntrance.md) | A conditional entrance criterion below $2^{18}$ using at most 49 consecutive failed fast tests | [run lengths](all_bases/notes/rivers/orbit_streaks.c), [weights and checker](all_bases/notes/rivers/verify_compact_entrance.py) |
| [ThreeQuarters](all_bases/notes/rivers/ThreeQuarters.md) | All bases from $3\cdot2^{22}$ by combining the moving phase comparison with reflected windows and orbit-dependent weights | [checks](all_bases/notes/rivers/verify_three_quarters.py) |
| [OuterPeriods](all_bases/notes/rivers/OuterPeriods.md) | The two ranges $\ell\le b/40$ and $\ell\ge b/3$ for every $b\ge2^{23}$ | [checks](all_bases/notes/rivers/verify_outer_periods.py) |
| **[LightLaunch](all_bases/notes/rivers/LightLaunch.md)** | Every base from $2^{16}$ for every fixed drift. Separate directional errors and a sharper first gain | [scalar tests](all_bases/notes/rivers/verify_light_launch.py), [integral list](all_bases/notes/rivers/short_fields_16.txt) |
| [StripWord](all_bases/notes/rivers/StripWord.md) | One upper and one lower word for both sides of a cost bracket, with composable one-variable bounds | [C implementation](all_bases/notes/rivers/strip_word.c), [checker](all_bases/notes/rivers/verify_strip_word.py), [earlier parameters for comparison](all_bases/notes/rivers/strip_targets_16.txt) |
| [RowBarriers](all_bases/notes/rivers/RowBarriers.md) | Independent time and deficit allowances, two terminal intervals and a peak bound across carries | [shared maps](all_bases/notes/rivers/strip_segments.h), [word tests and prices](all_bases/notes/rivers/row_tests.h) |
| [WordEntrance](all_bases/notes/rivers/WordEntrance.md) | A fixed-base criterion with word certificates, two estimates for the fast line and a test on failure runs | [first pass](all_bases/notes/rivers/row_scan.c), [driver](all_bases/notes/rivers/verify_row_scan.py) |
| **[MatchedRows](all_bases/notes/rivers/MatchedRows.md)** | All labels and drifts for bases 257 through 65535 with generated parameters | [parameter search and checks](all_bases/notes/rivers/row_replay.c), [combined checker](all_bases/notes/rivers/verify_matched_rows.py), [older price list for comparison](all_bases/notes/rivers/row_prices.txt) |
| **[SuffixEntrance](all_bases/notes/rivers/SuffixEntrance.md)** | A single weight per admissible string for every cycle in 128 through 256 | [verification](all_bases/notes/rivers/verify_suffix_entrance.py), [group floors](all_bases/notes/rivers/group_floors.c) |
| [AutomaticWeight](all_bases/notes/rivers/AutomaticWeight.md) | Elimination of the weight table by minimizing two affine bounds | [integer bounds](all_bases/notes/rivers/entry_fraction.h) |
| **[MovingRows](all_bases/notes/rivers/MovingRows.md)** | One calculation for all periods from 257 through 262143, including a moving phase grid | [phase bounds](all_bases/notes/rivers/moving_rows.h), [combined checker](all_bases/notes/rivers/verify_matched_rows.py) with `--all-periods --grid` |
| **[From128](all_bases/notes/rivers/From128.md)** | Combined theorem for every integer base from 128 | [first interval](all_bases/notes/rivers/verify_suffix_entrance.py), [middle interval](all_bases/notes/rivers/verify_matched_rows.py) |
| **[SmallBases](all_bases/notes/rivers/SmallBases.md)** | The full criterion through base 127 | [current generator](all_bases/notes/rivers/verify_generated_cycles.py), [earlier inventory](all_bases/notes/rivers/verify_small_bases.py) |
| [GeneratedCycles](all_bases/notes/rivers/GeneratedCycles.md) | Three cell comparisons and a terminal test for all 400 cycles from 11 through 127 | [driver](all_bases/notes/rivers/verify_generated_cycles.py), [word generation](all_bases/notes/rivers/three_cells.h), [shared floor tests](all_bases/notes/rivers/floor_cells.h) |
| [SinglePhaseLoss](all_bases/notes/rivers/SinglePhaseLoss.md) | Propagation to arbitrary orders with a phase that changes at each step | [integer test](all_bases/notes/rivers/single_phase.c) |
| **[EntranceChain](all_bases/notes/rivers/EntranceChain.md)** | Backward induction on the last holds for nonzero cycles from base 11 | [direct exit tests](all_bases/notes/rivers/verify_entrance_chain.py), [conditional tests](all_bases/notes/rivers/SuffixEntrance.md) |
| [DelayedWord](all_bases/notes/rivers/DelayedWord.md) | A quadratic waiting time from a single lower coefficient. No precise onset or exceptional-order estimate is needed for the late hold | [Lean bound](all_bases/lean/Classification/General/DelayedWord.lean) · [post-hold application](all_bases/lean/Classification/General/LastMark.lean) |
| **[FiniteEntrance](all_bases/notes/rivers/FiniteEntrance.md)** | One backward recursion and one mass test for all 1,142 nonzero cycles in bases 11 through 256. Nine subdivided bounds require 470 intervals | [combined driver](all_bases/notes/rivers/verify_finite_entrance.py) |
| [Lean pre-hold reduction](all_bases/notes/rivers/LeanPreHold.md) | One lower price per cycle, two observations and a narrow arrival in every later block. The [combined proof](all_bases/lean/Classification/Native/Through256.lean) supplies the final comparison. | [timing data](all_bases/notes/rivers/emit_requests.py) · [delay data](all_bases/notes/comparison/emit_predelay.py) · [inverse check](all_bases/lean/check-preinv.ps1) · [assembly](all_bases/lean/check-prehold.ps1) |
| [Fast hits on a fixed mesh](all_bases/notes/rivers/LeanFastMesh.md) | Ordered potential on the exact clock prefix, descent to order 24 and the signed comparison table one price higher. | [row inequality](all_bases/lean/Classification/General/PreMeshNumeric.lean) · [two-table reduction](all_bases/lean/Classification/General/PreSecond.lean) |
| [Obstruction tables](all_bases/lean/Classification/General/ObstructionData.lean) | Kernel verification of the 1,142 finite obstruction tables and [the conditional entrance theorem](all_bases/lean/Classification/General/Obstruction.lean) | [regeneration](all_bases/notes/rivers/emit_obstructions.py) |
| [Digit mass certificates](all_bases/lean/Classification/General/MassData.lean) | 4,398 distinct tests, the [cumulative digit weights](all_bases/lean/Classification/General/MassGrid.lean) defining their masses and [470 successive bounds](all_bases/lean/Classification/General/MassIntervals.lean) | [regeneration](all_bases/notes/rivers/emit_mass.py) |
| [Time tests by group](all_bases/lean/Classification/General/RequestsData.lean) | Match every required [block and group](all_bases/lean/Classification/General/Requests.lean) with a certified inequality. [Counts](all_bases/lean/Classification/General/RequestsCounts.lean) include tests after pruning | [combined regeneration](all_bases/notes/rivers/emit_requests.py) |
| [Linear peak bounds](all_bases/lean/Classification/General/PeakBatch.lean) | All 1,142 rows and 3,896 groups via [60 native batches](all_bases/lean/Classification/Native/PeakData.lean) | [generate](all_bases/notes/rivers/emit_peaks.py) · [run](all_bases/notes/rivers/run_peaks.py) · [checks](all_bases/lean/handoff/Peaks.ko.md) |
| [Ordered speed certificates](all_bases/lean/Classification/General/OrderedRoster.lean) | 59 kernel rows and [1,038 native rows](all_bases/lean/Classification/Native/OrderedData.lean). The other 45 use the block argument below. | [generate](all_bases/notes/comparison/emit_ordered.py) · [checks](all_bases/lean/handoff/Speed.ko.md) |
| [Block speed certificates](all_bases/lean/Classification/General/BlockCover.lean) | 60 forward graphs cover 45 rows and 122 groups. [Combined speed bounds](all_bases/lean/Classification/Native/BlockData.lean) cover all 1,142 rows. | [generate](all_bases/notes/comparison/emit_blocks.py) · [run](all_bases/notes/comparison/run_blocks.py) · [audit](all_bases/lean/check-blocks.ps1) |
| [Delayed launch](all_bases/lean/Classification/General/DelayReach.lean) | Conditional reach after the cut, including block two, and the [left entrance](all_bases/lean/Classification/General/LeftLaunch.lean) | [assumptions](all_bases/lean/handoff/Launch.ko.md) · [remaining inputs](all_bases/lean/handoff/README.md) |
| [ShortCarry](all_bases/notes/rivers/ShortCarry.md) | Same-coefficient tracking across arbitrarily high carries with recovery in one clock row | [Lean peak checker](all_bases/lean/Classification/General/PeakCheck.lean) · [word tests](all_bases/notes/rivers/short_carry.c) |
| **[FiveSteps](all_bases/notes/rivers/FiveSteps.md)** | Coalescence from a speed gap of five, with 25 nonzero labels in bases 11 through 31 | [joint checker](all_bases/notes/rivers/verify_short_carry.py) |
| **[OrbitWindows](all_bases/notes/rivers/OrbitWindows.md)** | One certified group per window of rotations, with 356 additional labels through base 127 and returns over five digits | [parameters](all_bases/notes/rivers/orbit_windows.txt), [integer tests](all_bases/notes/rivers/orbit_words.c), [verifier](all_bases/notes/rivers/verify_orbit_windows.py) |
| **[NeighborFloors](all_bases/notes/rivers/NeighborFloors.md)** | The groups on both sides of a repeated clock, completing bases 15 and 22 and a further label in base 16 | [integer tests](all_bases/notes/rivers/verify_neighbor_floors.py) |
| **[CenteredCells](all_bases/notes/rivers/CenteredCells.md)** | Inverse intervals around a carry and a final realignment for alternating thresholds, giving 15 more labels | [inverse tests](all_bases/notes/rivers/centered_cells.c), [driver](all_bases/notes/rivers/verify_centered_cells.py) |
| **[MissedCell](all_bases/notes/rivers/MissedCell.md)** | One missed cell at base 127 excludes unit speed at every larger order | [cell program](all_bases/notes/rivers/missed_cell.c), [integer tests](all_bases/notes/rivers/verify_missed_cell.py) |
| **[BandEntrance](all_bases/notes/rivers/BandEntrance.md)** | Two orders of comparison with one weight test throughout $2^{18}\le b<2^{23}$ | [joint calculation](all_bases/notes/comparison/verify_interval_band.py) |
| **[SlowDigits](all_bases/notes/comparison/SlowDigits.md)** | Apply one discounted comparison directly to a four-digit profile by translating the three slow staircases. The extra cost is $380/b$ | [inverse time and discounted norm](all_bases/notes/comparison/verify_slow_digits.py) |
| [ThreeLevels](all_bases/notes/rivers/ThreeLevels.md) | Every base from $2^{18}$ at every drift. A direct comparison retains three fractional parts and controls large carries at order four | [entrance](all_bases/notes/rivers/verify_three_levels.py), [phase calculation](all_bases/notes/comparison/verify_ordered_scan.py) |
| **[SignedClockShifts](all_bases/notes/rivers/SignedClockShifts.md)** | Moving either clock by whole periods leaves 18 refinements in the long-period calculation at $2^{22}\le b<2^{23}$ | [arithmetic](all_bases/notes/comparison/verify_poisson_bound.py), [ordered tests](all_bases/notes/comparison/verify_phase_blocks.py) |
| [AllPeriods22](all_bases/notes/rivers/AllPeriods22.md) | Every base from $2^{22}$ for all fixed drifts. Ordered phases, full means and binary word counts | [21 tests](all_bases/notes/rivers/verify_all_periods_22.py), [phase bounds](all_bases/notes/comparison/verify_phase_blocks.py) |
| [AllPeriods23](all_bases/notes/rivers/AllPeriods23.md) | All bases from $2^{23}$ and every drift. The full-denominator calculation covers $3<b/\ell<40$ | [profile and transfer](all_bases/notes/rivers/verify_all_periods_23.py), [78 rectangles](all_bases/notes/comparison/verify_phase_energy.py) |
| [ShortPeriodBand](all_bases/notes/rivers/ShortPeriodBand.md) | Every drift and start on all doubling cycles of length at most ten for $b\ge2048$, using 224 primitive rational cycles | [checks](all_bases/notes/rivers/verify_short_period_band.py) |
| [ShortProfiles](all_bases/notes/rivers/ShortProfiles.md) | Every label of period at most $b/2^{20}$ from $b=2^{28}$ by a single comparison retaining all higher digits | [checks](all_bases/notes/rivers/verify_short_profiles.py) |
| [NestedCuts](all_bases/notes/rivers/NestedCuts.md) | Exact prefix removal at matched clocks, with a rule for decoding the terminal digits | [verify_nested_cuts](all_bases/notes/rivers/verify_nested_cuts.py) |
| [RowProfile](all_bases/notes/rivers/RowProfile.md) | Two possible first-exit times and the depth profile throughout an uninterrupted crossing | [verify_nested_cuts](all_bases/notes/rivers/verify_nested_cuts.py) |

### Choosing the drift

| Note | Subject | Checks and code |
|---|---|---|
| [TriangularDigits](all_bases/notes/rivers/TriangularDigits.md) | Uniform low digits in a triangular system | — |
| [RandomDrift](all_bases/notes/rivers/RandomDrift.md) | A common drift for specified starts | — |
| [MultipleSums](all_bases/notes/rivers/MultipleSums.md) | Prescribing digit sums of successive multiples | — |
| [ChosenDrift](all_bases/notes/rivers/ChosenDrift.md) | A constructive choice of drift for a whole interval | — |
| [WindowChange](all_bases/notes/rivers/WindowChange.md) | A controlled change in digit sum on a time interval | — |
| [PowerDrift](all_bases/notes/rivers/PowerDrift.md) | One drift for a power-sized interval in every base | — |
| [SingleDrift](all_bases/notes/rivers/SingleDrift.md) | One drift for intervals of near-linear size and several starting clocks | [verify_single_drift](all_bases/notes/rivers/verify_single_drift.py) |
| [DelayedRemainder](all_bases/notes/rivers/DelayedRemainder.md) | A progression of drifts with wider intervals and common translated outputs in every row | [verify_delayed_remainder](all_bases/notes/rivers/verify_delayed_remainder.py) |
| [FirstExcursion](all_bases/notes/rivers/FirstExcursion.md) | The first order with a large upper excursion gives a common nonnegative crossing from both sides of every row, for arbitrary multipliers with $\log_b Z\le r^{1/3}$ | [verify_first_excursion](all_bases/notes/rivers/verify_first_excursion.py) |
| [TwoSidedRows](all_bases/notes/rivers/TwoSidedRows.md) | In every base, exact meetings with the same nearly linear width on both sides, over more than $J$ rows. An actual carry combines tracks at large bases | [checks](all_bases/notes/rivers/verify_first_excursion.py) |
| [SparseRows](all_bases/notes/rivers/SparseRows.md) | Every base and every fixed coefficient admit a common long interval on which every entrance tracks a grid point of small digit sum, with relative error exponentially small in the square root of the height | [verify_sparse_rows](all_bases/notes/rivers/verify_sparse_rows.py) |
| [NestedRows](all_bases/notes/rivers/NestedRows.md) | Successive local clock restrictions force sparse prefixes through depth of order $\sqrt h\log h/\log\log h$ in every base, past the return scale | [verify_nested_rows](all_bases/notes/rivers/verify_nested_rows.py) |
| [LateRows](all_bases/notes/rivers/LateRows.md) | Exact meetings from a fixed fraction of the whole block on each track. On the right side even the last row is allowed | [verify_late_rows](all_bases/notes/rivers/verify_late_rows.py) |
| [AdvancingWraps](all_bases/notes/rivers/AdvancingWraps.md) | With a step at every wrap the phase stays on one rotation orbit. Two slopes still give the early table outside a small density of orders | [verify_inner_rows](all_bases/notes/rivers/verify_inner_rows.py) |
| [InnerRows](all_bases/notes/rivers/InnerRows.md) | A second comparison inside the row. For any fixed subcritical coefficient, a linear right window at almost a full range of row numbers along special exponents | [checks](all_bases/notes/rivers/verify_inner_rows.py) |
| [LongPowerRows](all_bases/notes/rivers/LongPowerRows.md) | At the same subcritical drift, the right width stays linear and the left width loses only $(\log_b^*r)/(b-1)+O_b(1)$ digits. The ratio of row count to row length exceeds every fixed power of $r$ | [verify_long_power_rows](all_bases/notes/rivers/verify_long_power_rows.py) |
| [ShortFastPulse](all_bases/notes/rivers/ShortFastPulse.md) | Observe the first fast comparison before its last short cell, with the same loss bound for near hits | [verify_wide_wraps](all_bases/notes/rivers/verify_wide_wraps.py) |
| [WideWraps](all_bases/notes/rivers/WideWraps.md) | Two signed update rules and negative displacements that are a fixed fraction of the power, with the same density bounds on each rotation orbit | [checks](all_bases/notes/rivers/verify_wide_wraps.py) |
| [ExponentBands](all_bases/notes/rivers/ExponentBands.md) | The row tests now hold on intervals of exponents of positive lower logarithmic density. Subcritical signed endpoints agree by phase, and these intervals admit scheduled targets | [checks](all_bases/notes/rivers/verify_wide_wraps.py) |
| [FastWraps](all_bases/notes/rivers/FastWraps.md) | A threshold at a digit times a power gives one common fast hit per phase. On each long-cycle orbit the upper density of bad inner heights is $O(1/b)$ | [checks](all_bases/notes/rivers/verify_fast_wraps.py) |
| [ShortHorizons](all_bases/notes/rivers/ShortHorizons.md) | A second family of exponent intervals supports both low and high launches at the unit threshold. A high successor before failure requires a small deficit or a fast passage near the clock boundary | [clock checks](all_bases/notes/rivers/verify_fast_wraps.py) |
| [PositiveWraps](all_bases/notes/rivers/PositiveWraps.md) | A positive wrap output gives two usable width ranges, one for agreement and one for transfer to another scale, with a common $O(1/b)$ exception per orbit | [checks](all_bases/notes/rivers/verify_positive_wraps.py) |
| [NestedHolds](all_bases/notes/rivers/NestedHolds.md) | Two nested choices of height exclude the central part of a physical hold interval except at a bounded number of indices, with the orbit correction at the last negative step | [checks](all_bases/notes/rivers/verify_positive_wraps.py) |
| [FastReduction](all_bases/notes/rivers/FastReduction.md) | Nonmeeting on a long label forces many marks at the first fast coefficient and unusually large losses at speed $b$ on prescribed intervals | [checks](all_bases/notes/rivers/verify_positive_wraps.py) |
| [FastPhases](all_bases/notes/rivers/FastPhases.md) | Either fast window forces more than $0.4b$ successive unsuccessful launches. With at most $0.02K$ rotation orbits this forces arbitrarily large failures at every phase, without a prime factor hypothesis | [checks](all_bases/notes/rivers/verify_fast_phases.py) |
| [ThreeCrossings](all_bases/notes/rivers/ThreeCrossings.md) | One or three spatial crossings give control in the last blocks of a signed fast comparison | [checks](all_bases/notes/rivers/verify_three_crossings.py) |
| [FastTransfer](all_bases/notes/rivers/FastTransfer.md) | A tunable translation transfers successful starts to new phases on a positive proportion of a height interval | [checks](all_bases/notes/rivers/verify_three_crossings.py) |
| [FullFastIntervals](all_bases/notes/rivers/FullFastIntervals.md) | Iterating the translation supplies simultaneous fast success at every phase of an eligible orbit and on all but few eligible short orbits | [rotation checks](all_bases/notes/rivers/verify_three_crossings.py) |
| [PersistentFastLoss](all_bases/notes/rivers/PersistentFastLoss.md) | A physical exception forces a fast loss at every order in many intervals. For all sufficiently large bases the criterion follows for $u\le10^{-10}b$ where $u$ is the part of the period coprime to $b$ | [checks](all_bases/notes/rivers/verify_persistent_fast.py) |
| [AdjacentDigits](all_bases/notes/rivers/AdjacentDigits.md) | The full criterion in every sufficiently large odd base. In even bases only the label of 1 can remain, and it must contain both signs of 1 | [checks](all_bases/notes/comparison/verify_fast_barrier.py) |
| [ReverseFastTransfer](all_bases/notes/rivers/ReverseFastTransfer.md) | A failed fast input forces a whole interval of failures. Repeated transfers prescribe the rotation and rule this out on every eligible orbit | [checks](all_bases/notes/rivers/verify_reverse_fast.py) |
| **[AllLargeBases](all_bases/notes/rivers/AllLargeBases.md)** | Hand proof candidate for the full meeting criterion in every sufficiently large base, for all drifts. The base cutoff is unspecified | [checks](all_bases/notes/rivers/verify_reverse_fast.py) |
| [CrossingWindows](all_bases/notes/rivers/CrossingWindows.md) | A single set of intervals reached by almost all comparable drifts, and a fixed-drift exit test | [verify_crossing_windows](all_bases/notes/rivers/verify_crossing_windows.py) |
| [PhysicalSwitch](all_bases/notes/rivers/PhysicalSwitch.md) | Placing one actual carry for prescribed arrivals and a test for changing entrances | [verify_physical_switch](all_bases/notes/rivers/verify_physical_switch.py) |
| [ShiftedWindows](all_bases/notes/rivers/ShiftedWindows.md) | Local coalescence in shifted drift windows | [verify_shifted_windows](all_bases/notes/rivers/verify_shifted_windows.py) |
| [DigitSteering](all_bases/notes/rivers/DigitSteering.md) | Steering a finite sequence of low digits with one drift | [verify_steering](all_bases/notes/rivers/verify_steering.py) |
| [JointDigits](all_bases/notes/rivers/JointDigits.md) | One future word after observing the prefixes of several orbits | [verify_edge_choices](all_bases/notes/rivers/verify_edge_choices.py) |
| [ClusterSwitches](all_bases/notes/rivers/ClusterSwitches.md) | A digit switch at several starting positions | [verify_cluster_switches](all_bases/notes/rivers/verify_cluster_switches.py) · [verify_unit_switches](all_bases/notes/rivers/verify_unit_switches.py) |
| [SimultaneousIntervals](all_bases/notes/rivers/SimultaneousIntervals.md) | One drift for several intervals at arbitrary locations | [verify_group_folds](all_bases/notes/rivers/verify_group_folds.py) · [verify_simultaneous](all_bases/notes/rivers/verify_simultaneous.py) |
| [FrequentIntervals](all_bases/notes/rivers/FrequentIntervals.md) | Frequent translated intervals at a fixed drift | — |

### Meeting times and lags

| Note | Subject | Checks and code |
|---|---|---|
| [PrescribedLag](all_bases/notes/rivers/PrescribedLag.md) | Prescribing a time difference at one carry in every base | — |
| **[FiniteBridge](all_bases/notes/rivers/FiniteBridge.md)** | Joining a finite list by prescribed digit sums and one carry per pair. The step bound is independent of the overshoots | [Lean theorem](all_bases/lean/Classification/General/BridgeCycle.lean) · [bounded window](all_bases/lean/Classification/General/EarlyRectangle.lean) · [digit identities and examples](all_bases/notes/rivers/verify_finite_bridge.py) |
| [PhaseBridge](all_bases/notes/rivers/PhaseBridge.md) | Merging every member of a finite early-passage table with independently corrected step counts | [verify_phase_bridge](all_bases/notes/rivers/verify_phase_bridge.py) |
| [CommonHeight](all_bases/notes/rivers/CommonHeight.md) | Simultaneous programs at many terminal coefficients and fixed height shifts. A necessary count of distinct unlisted offsets at each experiment | [verify_common_height](all_bases/notes/rivers/verify_common_height.py) |
| [ConsecutivePrograms](all_bases/notes/rivers/ConsecutivePrograms.md) | Independent time corrections on adjacent physical boundaries and on arbitrary finite runs of nested boundaries at fixed outer drifts | [verify_consecutive_programs](all_bases/notes/rivers/verify_consecutive_programs.py) |
| [RepeatedTranslations](all_bases/notes/rivers/RepeatedTranslations.md) | Compress an interval of length $\delta N$ with shifts satisfying $T_j=T_{bj}$, using $O_b(N(\log N)^{42})$ digits | [verify_thick_bridges](all_bases/notes/rivers/verify_thick_bridges.py) |
| [ThickBridges](all_bases/notes/rivers/ThickBridges.md) | A single early list merges on arbitrarily long consecutive height intervals. On short cycles any failure forces growth of the exceptional record lists | [verify_thick_bridges](all_bases/notes/rivers/verify_thick_bridges.py) |
| [CarryCost](all_bases/notes/rivers/CarryCost.md) | One carry count on many consecutive indices gives simultaneous placements on intervals of length $\exp((\log\log H)^{1/2-o(1)})$ | [verify_carry_cost](all_bases/notes/rivers/verify_carry_cost.py) |
| [PackedColumns](all_bases/notes/rivers/PackedColumns.md) | Short digit strings realize prescribed differences at small multipliers with a signed mean bound at all larger multipliers | [verify_packed_columns](all_bases/notes/rivers/verify_packed_columns.py) |
| [LongPlacements](all_bases/notes/rivers/LongPlacements.md) | Merge a finite early table on intervals with $\log T\gg_b\log\log H/(\log\log\log H)^{209}$ by repeating a cost without losing its sign | [verify_packed_columns](all_bases/notes/rivers/verify_packed_columns.py) |
| [MeanWindows](all_bases/notes/rivers/MeanWindows.md) | Spread a prescribed signed sum over a short interval and correct its integer dilates using two quotient changes | [verify_mean_windows](all_bases/notes/rivers/verify_mean_windows.py) |
| [CarryMask](all_bases/notes/rivers/CarryMask.md) | Use carries in one addition to dominate a short program at all larger scales, with $O_b(p)$ digits through multiplier $b^p$ | [verify_carry_mask](all_bases/notes/rivers/verify_carry_mask.py) |
| [PowerPlacements](all_bases/notes/rivers/PowerPlacements.md) | Merge every fixed finite early list at each height of intervals of length at least $(\log H)^c$ | [verify_power_placements](all_bases/notes/rivers/verify_power_placements.py) |
| [NestedPlacements](all_bases/notes/rivers/NestedPlacements.md) | At large bases, merge a fixed early table at a prescribed fraction of an interval of length comparable to $(\log H)^2$ | [verify_nested_placements](all_bases/notes/rivers/verify_nested_placements.py) |
| [IntermediateLag](all_bases/notes/rivers/IntermediateLag.md) | Selecting a prescribed intermediate lag at density one with new digits after the drift decision | [verify_intermediate_lag](all_bases/notes/rivers/verify_intermediate_lag.py) |
| [RankIntervals](all_bases/notes/rivers/RankIntervals.md) | A coalescence criterion from positive lower density and spacing of the early leads | [verify_rank_intervals](all_bases/notes/rivers/verify_rank_intervals.py) |
| [HeightDensity](all_bases/notes/rivers/HeightDensity.md) | A density estimate from the last high phases in the one-unit case | [verify_height_density](all_bases/notes/rivers/verify_height_density.py) |
| [TableIntervals](all_bases/notes/rivers/TableIntervals.md) | A common set of heights for several terminal tables and an ordered test for the changes of rank | [verify_table_intervals](all_bases/notes/rivers/verify_table_intervals.py) |
| [LeadGraph](all_bases/notes/rivers/LeadGraph.md) | A simultaneous graph of all positive lag tests up to and including the difference in arrival leads | [verify_drift_tests](all_bases/notes/rivers/verify_drift_tests.py) |
| [HalfCell](all_bases/notes/rivers/HalfCell.md) | A positive density of covered heights from one orbit per long string, with no multiplicative order hypothesis | [verify_half_cell](all_bases/notes/rivers/verify_half_cell.py) |
| [ExitTiles](all_bases/notes/rivers/ExitTiles.md) | Every rotation of the clustered phases has distinct colors in a common coloring, with tiling at equal rank | [verify_exit_tiles](all_bases/notes/rivers/verify_exit_tiles.py) |
| [TileRanks](all_bases/notes/rivers/TileRanks.md) | Under positive lower density of early coverage, a constrained minimum rank divides the length of the phase cycle | [verify_exit_tiles](all_bases/notes/rivers/verify_exit_tiles.py) |
| [NextTables](all_bases/notes/rivers/NextTables.md) | A loss in the constrained minimum rank when the next table has both early hits and misses | [verify_next_tables](all_bases/notes/rivers/verify_next_tables.py) |
| [PhaseBridgeEntry](all_bases/notes/rivers/PhaseBridgeEntry.md) | Sufficient physical entry ranges and exclusion of a hit exactly at the deadline | [verify_phase_bridge](all_bases/notes/rivers/verify_phase_bridge.py) |
| [PhaseBridgeDelay](all_bases/notes/rivers/PhaseBridgeDelay.md) | Reducing a clock delay by successive factors of the base | [verify_phase_bridge_powers](all_bases/notes/rivers/verify_phase_bridge_powers.py) |
| [PhaseBridgeGrid](all_bases/notes/rivers/PhaseBridgeGrid.md) | A unit speed bound for any fixed number of extra units above the threshold | [verify_phase_bridge_powers](all_bases/notes/rivers/verify_phase_bridge_powers.py) |
| [PhaseBridgeBlocks](all_bases/notes/rivers/PhaseBridgeBlocks.md) | Sorting the preceding two blocks and isolating a short interval of critical repetitions | [verify_phase_bridge_powers](all_bases/notes/rivers/verify_phase_bridge_powers.py) |
| [PhaseBridgePowers](all_bases/notes/rivers/PhaseBridgePowers.md) | Excluding sustained lag and proving coalescence at large bases conditional on whole-cycle exit | [verify_phase_bridge_powers](all_bases/notes/rivers/verify_phase_bridge_powers.py) |
| [PhaseBridgeSubdivisions](all_bases/notes/rivers/PhaseBridgeSubdivisions.md) | A unit bound on a growing interval of coefficients above the upper threshold | [verify_phase_bridge_several](all_bases/notes/rivers/verify_phase_bridge_several.py) |
| [PhaseBridgeSeveral](all_bases/notes/rivers/PhaseBridgeSeveral.md) | Reducing cycles with different thresholds to early passages or bounded positive offsets | [verify_phase_bridge_several](all_bases/notes/rivers/verify_phase_bridge_several.py) |
| [RecurringPassages](all_bases/notes/rivers/RecurringPassages.md) | One recurring terminal record per phase below the maximum under the exit hypotheses | [verify_recurring_passages](all_bases/notes/rivers/verify_recurring_passages.py) |
| [BoundedRepresentatives](all_bases/notes/rivers/BoundedRepresentatives.md) | Bounded representatives on a doubly exponential interval under a two-interval exit bound | [verify_target_passage](all_bases/notes/rivers/verify_target_passage.py) |
| [RepresentativeTowers](all_bases/notes/rivers/RepresentativeTowers.md) | A density estimate replaces full coverage. At a family of consecutive drifts all starts through towers of increasing height meet representatives below the odd modulus | [verify_representative_towers](all_bases/notes/rivers/verify_representative_towers.py) |
| [CommonRectangle](all_bases/notes/rivers/CommonRectangle.md) | A common interval of drifts and a tower of exponents where all labels have fixed ranks. Translation into any admissible prefix identifies the partitions up to permutations | [verify_common_rectangle](all_bases/notes/rivers/verify_common_rectangle.py) |
| [TargetPassage](all_bases/notes/rivers/TargetPassage.md) | Joining all early records to one specified offset above the cut | [verify_target_passage](all_bases/notes/rivers/verify_target_passage.py) |
| [LocalTargets](all_bases/notes/rivers/LocalTargets.md) | For any fixed phase pattern, a bounded interval just above $M$ joins independently prescribed earlier starts. Also removes the two-interval hypothesis of TargetPassage in large bases | [verify_local_targets](all_bases/notes/rivers/verify_local_targets.py) |
| [ShortRepresentatives](all_bases/notes/rivers/ShortRepresentatives.md) | The first row alone gives bounded representatives at exponents polynomial in the chosen drift | [verify_growing_targets](all_bases/notes/rivers/verify_growing_targets.py) |
| [GroupedStarts](all_bases/notes/rivers/GroupedStarts.md) | Compress entire intervals near finitely many centers with the same digit sum before assigning phase corrections | [checks](all_bases/notes/rivers/verify_growing_targets.py) |
| [GrowingTargets](all_bases/notes/rivers/GrowingTargets.md) | Prescribe earlier targets by phase on an increasing interval of length $R=(\log_b\log_b X)^{1-o_b(1)}$ with all meetings between $X$ and $X+Xb^{-R}$ | [checks](all_bases/notes/rivers/verify_growing_targets.py) |
| [JointTargets](all_bases/notes/rivers/JointTargets.md) | A common starting integer for arbitrarily prescribed earlier classes at any finite list of distinct drifts, subject to the phase condition at each drift | [verify_joint_targets](all_bases/notes/rivers/verify_joint_targets.py) |
| [PrefixColumns](all_bases/notes/rivers/PrefixColumns.md) | Every column of invariant values on prescribed compatible prefixes of distinct digit sums occurs in bounded width at arbitrarily large digit lengths | [verify_joint_targets](all_bases/notes/rivers/verify_joint_targets.py) |
| [PhaseWords](all_bases/notes/rivers/PhaseWords.md) | Arbitrary words in the classes of a single label on fixed-phase progressions of spacing $O_b(t\log(2+t))$. A lower complexity requirement for any counterexample | [verify_local_targets](all_bases/notes/rivers/verify_local_targets.py) |
| [ParallelWords](all_bases/notes/rivers/ParallelWords.md) | One carry divides many groups. A word of length $t$ on one phase can be prescribed at spacing $O_b(\log^2(2+t))$ | [verify_parallel_words](all_bases/notes/rivers/verify_parallel_words.py) |
| [DenseSites](all_bases/notes/rivers/DenseSites.md) | A random choice of the common translations gives $\gg_b L/\sqrt{\log L\log\log L}$ independently assignable sites on a single phase, fixed before the word | [verify_dense_sites](all_bases/notes/rivers/verify_dense_sites.py) |
| [RaisedCoefficient](all_bases/notes/rivers/RaisedCoefficient.md) | Conditional coalescence at distinct thresholds and an unconditional reduction to one first-repetition interval in large radices | [verify_raised_coefficient](all_bases/notes/rivers/verify_raised_coefficient.py) |
| [RecordRuns](all_bases/notes/rivers/RecordRuns.md) | A forced run of exceptional phases across many preceding blocks and a class bound from selected unit gaps | [verify_record_runs](all_bases/notes/rivers/verify_record_runs.py) |
| [PhaseRectangles](all_bases/notes/rivers/PhaseRectangles.md) | Two phase indices after a hold. Outside explicit arithmetic exclusions one missed tag at any first unit coefficient gives a single meeting class throughout the label | [verify_phase_rectangles](all_bases/notes/rivers/verify_phase_rectangles.py) |
| [ExceptionalOrders](all_bases/notes/rivers/ExceptionalOrders.md) | For this test the arithmetic exclusions have counting function at most $X\exp(-(\log 2-o(1))\log X/\log\log X)$ | [factorizations](all_bases/notes/rivers/verify_phase_rectangles.py) |
| [ExponentialGrid](all_bases/notes/rivers/ExponentialGrid.md) | A simultaneous allowance of order b over log b on long cycles | [verify_exponential_grid](all_bases/notes/rivers/verify_exponential_grid.py) |
| [LogStarBound](all_bases/notes/rivers/LogStarBound.md) | A class count logarithmic in the number of iterated logarithms, without exact exit hypotheses in sufficiently large bases | [verify_two_unit_transfer](all_bases/notes/comparison/verify_two_unit_transfer.py) |
| [FiniteClasses](all_bases/notes/rivers/FiniteClasses.md) | Uniform finiteness of the meeting classes at all nonnegative drifts in every sufficiently large base, by a hand argument | [verify_speed_b_records](all_bases/notes/comparison/verify_speed_b_records.py) |
| [LinearRows](all_bases/notes/rivers/LinearRows.md) | A single drift synchronizes two-sided intervals of linear width on linearly many rows at corrected phases | [verify_linear_rows](all_bases/notes/rivers/verify_linear_rows.py) |
| [WideLinearRows](all_bases/notes/rivers/WideLinearRows.md) | Two repetitions enlarge the interval to at least 18 percent of a row, approaching a full row for long cycles | [verify_linear_rows](all_bases/notes/rivers/verify_linear_rows.py) |
| [SuccessiveRows](all_bases/notes/rivers/SuccessiveRows.md) | Iterated reduction of the remaining cells extends the single-drift result to a wider coefficient range | [verify_successive_rows](all_bases/notes/rivers/verify_successive_rows.py) |
| [PowerRows](all_bases/notes/rivers/PowerRows.md) | On a cycle of length at least $b^{1/2+\delta}$ one ordinary drift covers a fraction $1-b^{-\gamma}$ per row, for any $0<\gamma<\min(\delta,1/4)$ | [verify_power_rows](all_bases/notes/rivers/verify_power_rows.py) |
| [RowTuples](all_bases/notes/rivers/RowTuples.md) | Count ordered tuples that avoid all corrected phase collisions at consecutive row sizes, and constrain an extra point beside a prescribed cluster | [verify_row_tuples](all_bases/notes/rivers/verify_row_tuples.py) |
| [GapRows](all_bases/notes/rivers/GapRows.md) | The ambiguity of one cell cannot persist to the next, giving common times in the central phase gap | [verify_two_states](all_bases/notes/comparison/verify_two_states.py) |
| [PhaseEdgeCount](all_bases/notes/rivers/PhaseEdgeCount.md) | A smaller error using the greatest phase below one half, with an integer bound for some nonuniform cycles | [verify_two_states](all_bases/notes/comparison/verify_two_states.py) |
| [FrontCount](all_bases/notes/rivers/FrontCount.md) | On all labels of bounded period in sufficiently large bases, the full exit rank and the number of permanent classes are at most the period | [verify_rotation_step](all_bases/notes/comparison/verify_rotation_step.py) |
| [RelativeFront](all_bases/notes/rivers/RelativeFront.md) | Relative precision in the starting fraction forced by a repetition, even at a center tending to zero | [verify_relative_front](all_bases/notes/rivers/verify_relative_front.py) |
| [HarmonicRuns](all_bases/notes/rivers/HarmonicRuns.md) | Sharp $2/3$ constant for simultaneous allowances, sharp increment for exceeding unit speed and a piecewise linear profile throughout exceptional blocks | [verify_harmonic_passage](all_bases/notes/comparison/verify_harmonic_passage.py) |
| [HarmonicHolds](all_bases/notes/rivers/HarmonicHolds.md) | Count the actual steps to cross $P^2$ and locate the first exit in each open harmonic interval, away from one separating entrance depth | [verify_harmonic_holds](all_bases/notes/rivers/verify_harmonic_holds.py) |
| [HarmonicSteps](all_bases/notes/rivers/HarmonicSteps.md) | At most one step of discrepancy through consecutive physical blocks, and at most one short cell increment before the first hold, including the separating inputs | [verify_harmonic_steps](all_bases/notes/rivers/verify_harmonic_steps.py) |
| [GridDescent](all_bases/notes/rivers/GridDescent.md) | Remove one digit from a negative input interval and turn a mean bound into a bound at every large order | [verify_grid_descent](all_bases/notes/rivers/verify_grid_descent.py) |
| [SeparatingStates](all_bases/notes/rivers/SeparatingStates.md) | Charge four separated visits to at most three parents per visit, bounding the full physical exit list by $o(K\ell)$ at every large order under a moment hypothesis | Same script |
| [LinearDrifts](all_bases/notes/rivers/LinearDrifts.md) | At $b^k$ allow $d\le k-(b+2)\log_b k$ with at most $\ell+o(\ell/\log b)$ first offsets under a moment hypothesis and obtain permanent representatives on saturation | [verify_linear_drifts](all_bases/notes/rivers/verify_linear_drifts.py) |
| [UniformGrid](all_bases/notes/rivers/UniformGrid.md) | The grid bound with error $O(\ell/(\beta^2\log b))$ and the unaveraged physical list bound $o(K\ell)$ on every nonzero cycle | [verify_uniform_grid](all_bases/notes/rivers/verify_uniform_grid.py) |
| [ExactGrid](all_bases/notes/rivers/ExactGrid.md) | A uniform count of phases with two consecutive intermediate transitions. Every grid image is attained at the two extreme inputs per phase at all sufficiently large orders | [verify_exact_grid](all_bases/notes/rivers/verify_exact_grid.py) |
| [AdjacentVisits](all_bases/notes/rivers/AdjacentVisits.md) | Two consecutive records allow at most two block indices. One failed run forces at least a constant times $\sqrt{K\min(K,t)}$ distinct values at one index | [verify_adjacent_visits](all_bases/notes/rivers/verify_adjacent_visits.py) |
| [GridTransport](all_bases/notes/rivers/GridTransport.md) | Injectivity through neighboring grid coefficients. A counterexample needs many outputs on every narrow central interval throughout a whole band at all large orders | [verify_grid_transport](all_bases/notes/rivers/verify_grid_transport.py) |
| [HarmonicRanks](all_bases/notes/rivers/HarmonicRanks.md) | Output rank $O(u/\beta^2)$ on every compact part of an open harmonic interval by summing along progressions of stride $k$ | [verify_harmonic_ranks](all_bases/notes/rivers/verify_harmonic_ranks.py) |
| [RepeatedVisits](all_bases/notes/rivers/RepeatedVisits.md) | Count intermediate strings at each order by tag. At most a constant number of exceptional endpoints outside fixed neighborhoods of the reciprocal thresholds, and $o(K)$ in total | [verify_repeated_visits](all_bases/notes/rivers/verify_repeated_visits.py) |
| [FiniteGrid](all_bases/notes/rivers/FiniteGrid.md) | Finite three-cell comparison and separate counts from the diameter at each phase with a single exceptional term | [verify_finite_grid](all_bases/notes/rivers/verify_finite_grid.py) |
| [CoefficientSweep](all_bases/notes/rivers/CoefficientSweep.md) | Sum finite output widths over neighboring coefficients. One class for periods up to a constant times $b/\log b$, at most $O((\log b)^2)$ excess classes in total, and the full criterion on a density-one set of bases | [verify_coefficient_sweep](all_bases/notes/rivers/verify_coefficient_sweep.py) |
| [ProgrammedExits](all_bases/notes/rivers/ProgrammedExits.md) | Every large exponent at slowly growing drift. A common visit at $X+o(X)$ on the covered labels, and the sharp leading term for the maximum meeting time | [verify_programmed_exits](all_bases/notes/rivers/verify_programmed_exits.py) |
| [SparseSteps](all_bases/notes/rivers/SparseSteps.md) | Prescribe displacements of order $d$ to accuracy $o(d)$ for a finite list using $O(d)$ digits and $O(d/\log d)$ shared steps | [verify_sparse_steps](all_bases/notes/rivers/verify_sparse_steps.py) |
| [ShortPrograms](all_bases/notes/rivers/ShortPrograms.md) | Remove one exponential in the required height. The excess $O((\log b)^2)$ in first offsets holds through $e\le c_b\log_b^{(3)} k$ | [digit checks](all_bases/notes/rivers/verify_sparse_steps.py) |
| [StationaryCycles](all_bases/notes/rivers/StationaryCycles.md) | At the first subtraction $L=b-r_*$ the unique cycle on a nonzero label is explicit. At $L+1$ all sufficiently large cycles are its translates by powers | [verify_power_stops](all_bases/notes/rivers/verify_power_stops.py) |
| [PowerStops](all_bases/notes/rivers/PowerStops.md) | Assign displacements modulo the period by successively visiting and leaving translated cycles. Only boundedly many translations require a nonzero change | [checks](all_bases/notes/rivers/verify_power_stops.py) |
| [PowerPrograms](all_bases/notes/rivers/PowerPrograms.md) | A polynomial multiplier gives the $O((\log b)^2)$ excess for $e\le(\log_b\log_b k)^{\delta_b}$ at every sufficiently large exponent | [checks](all_bases/notes/rivers/verify_power_stops.py) |
| [LateEscape](all_bases/notes/rivers/LateEscape.md) | Excess over the period forces a long transient at the ordered threshold. On long cycles every tag of one rotation orbit must be early and allow arbitrarily large unsuccessful starts | [verify_late_escape](all_bases/notes/rivers/verify_late_escape.py) |
| [ExceptionalPhases](all_bases/notes/rivers/ExceptionalPhases.md) | Exceeding a period requires $\gg\log b$ phases on orbits where $c_r=d_r\le C-2$ and every tag is early but permits arbitrarily large unsuccessful launches | [verify_exceptional_phases](all_bases/notes/rivers/verify_exceptional_phases.py) |
| [PeriodBound](all_bases/notes/rivers/PeriodBound.md) | In every sufficiently large base, at most $\ell$ permanent classes on each period-$\ell$ label and at most $m$ altogether. The same count holds for the full first offsets when $e\le k^{1/1000}$ | [verify_period_bound](all_bases/notes/rivers/verify_period_bound.py) |
| [DenseTables](all_bases/notes/rivers/DenseTables.md) | Simultaneous regularity of $b^{1-o(1)}$ early tables outside vanishing upper density, divisibility of the constrained rank on every label and an exact period bound on first offsets for $e\le k^{1-o(1)}$ | [verify_dense_tables](all_bases/notes/rivers/verify_dense_tables.py) |
| [TwoSlopes](all_bases/notes/rivers/TwoSlopes.md) | Combining slopes two and three in one exceptional run gives simultaneous early tables through $0.40K$ outside a set of heights of upper density $O(\log b\,\exp(-(\log\log b)^{3/2}))$ per label | [verify_two_slopes](all_bases/notes/rivers/verify_two_slopes.py) |
| [SharedColors](all_bases/notes/rivers/SharedColors.md) | A single tile for simultaneous colorings of several local origins at almost all smaller powers along an unbounded sequence | [verify_shared_colors](all_bases/notes/rivers/verify_shared_colors.py) |
| [SparseColors](all_bases/notes/rivers/SparseColors.md) | Boundedly many skips suffice for a nested chain of simultaneous colorings in every large exponent window $[n,b^n]$ | [verify_sparse_colors](all_bases/notes/rivers/verify_sparse_colors.py) |
| [CyclotomicRanks](all_bases/notes/rivers/CyclotomicRanks.md) | Coven–Meyerowitz on the complementary color classes. One recurring additive order deletes a prime-power level, with further balance conditions on the output | [verify_cyclotomic_ranks](all_bases/notes/rivers/verify_cyclotomic_ranks.py) |
| [PhaseProbes](all_bases/notes/rivers/PhaseProbes.md) | Sharp recovery fractions from modular observations, a transfer test, and the abelian tensor cut formula for phase information | [verify_phase_probes](all_bases/notes/rivers/verify_phase_probes.py) |
| [TableRows](all_bases/notes/rivers/TableRows.md) | A late entry in the preceding block preserves phase differences across the early table. A larger left allowance at the next carry gives a second origin | [verify_table_rows](all_bases/notes/rivers/verify_table_rows.py) |
| [RowChains](all_bases/notes/rivers/RowChains.md) | Consecutive returns to one indexed table, exact corrected counts on the rise, and a conditional monotone formula for all the transitions | [verify_row_chains](all_bases/notes/rivers/verify_row_chains.py) |
| [IntervalReturns](all_bases/notes/rivers/IntervalReturns.md) | One cyclic interval of varying corrections forces triangular runs of equal colors and rules out nontrivial colors at power-of-two periods | [verify_interval_returns](all_bases/notes/rivers/verify_interval_returns.py) |
| [AllLinearDrifts](all_bases/notes/rivers/AllLinearDrifts.md) | On every label, allow $d\le k-(b+1)\log_b k-6b$ with a total of at most $m+o(m/\log b)$ first offsets | [verify_uniform_grid](all_bases/notes/rivers/verify_uniform_grid.py) |
| [TwoExtra](all_bases/notes/rivers/TwoExtra.md) | At near-linear drift, at most $m+\lfloor5m/(2b)\rfloor\le m+2$ first offsets. The same count suffices for short intervals after arbitrary cutoffs | [verify_two_extra](all_bases/notes/rivers/verify_two_extra.py) |
| [EarlyCuts](all_bases/notes/rivers/EarlyCuts.md) | At most $\ell$ first offsets per label and $m$ in total for $0\le e\le k-(b+1)\log_b k-6b$. A common choice of carry on all long labels at each large height | [verify_early_cuts](all_bases/notes/rivers/verify_early_cuts.py) |
| [QuadraticWindows](all_bases/notes/rivers/QuadraticWindows.md) | Visits after $X$ within $O_{b,e}(X^{1-1/b}(\log X)^{1+1/b})$ for all initial segments, and matching squared-logarithm bounds on many intervals | [verify_quadratic_windows](all_bases/notes/rivers/verify_quadratic_windows.py) |
| [RepeatedCells](all_bases/notes/rivers/RepeatedCells.md) | At least $b/3$ iterations of the same cell comparison leave only $O(\ell/\log b)$ exceptional coefficient and endpoint pairs on average | [verify_repeated_cells](all_bases/notes/rivers/verify_repeated_cells.py) |
| [FiniteRepeated](all_bases/notes/rivers/FiniteRepeated.md) | A finite sum for repeated-cell exceptions uniform in the last tested order, omitting at most one order per phase | [verify_finite_repeated](all_bases/notes/rivers/verify_finite_repeated.py) |
| [HarmonicGrid](all_bases/notes/rivers/HarmonicGrid.md) | For ordinary entries away from the separating depth, exits concentrate at two consecutive multiples of $P/b$ and fit a smaller row test | [verify_repeated_cells](all_bases/notes/rivers/verify_repeated_cells.py) |
| [AllRadixCount](all_bases/notes/rivers/AllRadixCount.md) | For all sufficiently large bases, at most $(1+o(1))m$ permanent classes and the same bound on high first-exit ranks | [verify_relative_front](all_bases/notes/rivers/verify_relative_front.py) |
| [LogarithmicCount](all_bases/notes/rivers/LogarithmicCount.md) | The sum of positive excesses over the cycle lengths is $o(m/\log b)$ for all bases, with an integer bound for periods up to a constant times $(\log b)^{1/5}$ | [verify_weighted_boost](all_bases/notes/comparison/verify_weighted_boost.py) |
| [SimultaneousCoverage](all_bases/notes/rivers/SimultaneousCoverage.md) | The early tables cover a common positive density of heights on every bounded period at large bases, without a coefficient-gap hypothesis | [verify_coverage](all_bases/notes/rivers/verify_coverage.py) |
| [ResetWindows](all_bases/notes/rivers/ResetWindows.md) | The second layer must use three small time cells or the first layer already pays the full charge | [verify_coverage](all_bases/notes/rivers/verify_coverage.py) |
| [SaturatedRanks](all_bases/notes/rivers/SaturatedRanks.md) | Attainment of a rank bound forces permanent partitions at every larger drift and reduces the period-two problem to two bounded starts | [verify_saturation](all_bases/notes/rivers/verify_saturation.py) |
| [PhaseRouteCuts](all_bases/notes/rivers/PhaseRouteCuts.md) | Compare several physical carries and smaller row powers on the same finite list, bounding a common natural rank | [verify_phase_route](all_bases/notes/rivers/verify_phase_route.py) |
| [PhaseRouteGap](all_bases/notes/rivers/PhaseRouteGap.md) | Spread of at least three among the first exact coefficients forces a strict reduction at bounded periods | [verify_phase_route](all_bases/notes/rivers/verify_phase_route.py) |
| [MovingDeficits](all_bases/notes/rivers/MovingDeficits.md) | Under regular coverage and activity, full constrained rank requires tied first coefficients or two values differing by exactly two, with no middle value | [verify_moving_deficits](all_bases/notes/rivers/verify_moving_deficits.py) |
| [PowerDeficits](all_bases/notes/rivers/PowerDeficits.md) | Except at a bounded density cost, every high miss at $c_i+1$ is close to a power or smaller than the prescribed final fraction | [verify_power_deficits](all_bases/notes/rivers/verify_power_deficits.py) |
| [MissingMiddle](all_bases/notes/rivers/MissingMiddle.md) | At bounded periods dividing a power of the base, full rank with a missing middle coefficient forces a simultaneous shift by one phase | [verify_power_deficits](all_bases/notes/rivers/verify_power_deficits.py) |
| [PhaseRouteSampling](all_bases/notes/rivers/PhaseRouteSampling.md) | Lift smaller row tests with prescribed changes of drift to all translations of their phase pairs at one large height | [verify_phase_route_sampling](all_bases/notes/rivers/verify_phase_route_sampling.py) |
| [PhaseRouteInverse](all_bases/notes/rivers/PhaseRouteInverse.md) | Missing values of the inverse recurrence constrain tied leads. Period two forces $A+s_b(\tau)-1>11D/6-2$ | [verify_phase_route_inverse](all_bases/notes/rivers/verify_phase_route_inverse.py) |
| [NormalizedRuns](all_bases/notes/rivers/NormalizedRuns.md) | A depth corrected by the block number has multiplicity at most three across all exceptional trajectories | [verify_normalized_runs](all_bases/notes/rivers/verify_normalized_runs.py) |
| [ConstantExcess](all_bases/notes/rivers/ConstantExcess.md) | At most $m+O(1)$ permanent classes and eventual first offsets, with the exact period bound for every length up to a fixed positive fraction of the base | [verify_normalized_runs](all_bases/notes/rivers/verify_normalized_runs.py) |
| [CriticalExits](all_bases/notes/rivers/CriticalExits.md) | At the ordered threshold each trajectory has at most one intermediate exit on a band of powers. An excess over the period needs many distinct sustained comparisons | [verify_critical_exits](all_bases/notes/rivers/verify_critical_exits.py) |
| [DeepBands](all_bases/notes/rivers/DeepBands.md) | Nearly one full $Q$ of surplus is required at every intermediate pivot, with a bound on the exceptional indices | [verify_survivor_recursion](all_bases/notes/comparison/verify_survivor_recursion.py) |
| [OneAboveExits](all_bases/notes/rivers/OneAboveExits.md) | Extend the at-most-once restriction on intermediate exits to $a_0+1$ on a density-one set of heights | [verify_lifetime_windows](all_bases/notes/comparison/verify_lifetime_windows.py) |
| [TwoAboveExits](all_bases/notes/rivers/TwoAboveExits.md) | At coefficient $a_0+2$, consecutive intermediate exits are possible at few indices, uniformly over all starting points at typical heights | [verify_starting_clocks](all_bases/notes/comparison/verify_starting_clocks.py) |
| [FrontRows](all_bases/notes/rivers/FrontRows.md) | Almost full left intervals and almost all drift residues on every nonzero cycle in sufficiently large bases | [verify_signed_front](all_bases/notes/comparison/verify_signed_front.py) |
| [SplitRows](all_bases/notes/rivers/SplitRows.md) | Move the change of meeting time to a chosen fraction of each row with an arbitrarily small excluded interval | [verify_split_rows](all_bases/notes/rivers/verify_split_rows.py) |
| [PulseProfile](all_bases/notes/rivers/PulseProfile.md) | Motion through a cell, the two boundary profiles and separation for unequal step counts over a growing number of cells | [verify_pulse](all_bases/notes/rivers/verify_pulse.py) |
| [ExitDigits](all_bases/notes/rivers/ExitDigits.md) | Bounded ranks for $a\le k^\gamma$, and a power saving for pairs avoiding the tests at all selected digit positions | [verify_linear_rows](all_bases/notes/rivers/verify_linear_rows.py) |
| [ZeroExit](all_bases/notes/rivers/ZeroExit.md) | A common visit before the next power for all zero-label inputs below a power, in sufficiently large bases | [verify_finite_speed_b](all_bases/notes/rivers/verify_finite_speed_b.py) |
| [LinearExits](all_bases/notes/rivers/LinearExits.md) | The full exit image from the preceding power has size $O(m/(1-\gamma))$ when $e\le k^\gamma$ | [verify_exit_stream](all_bases/notes/rivers/verify_exit_stream.py) |
| [ExitStream](all_bases/notes/rivers/ExitStream.md) | Consecutive finite maps, an infinite reset test and the distinction between fixed and uniform decision procedures | [verify_exit_stream](all_bases/notes/rivers/verify_exit_stream.py) |
| [RadixCount](all_bases/notes/rivers/RadixCount.md) | Uniform class bound $O(m(\log b/\log\log b)^{2/3})$ by choosing the number of subcritical blocks | [verify_radix_counts](all_bases/notes/comparison/verify_radix_counts.py) |
| [LinearClasses](all_bases/notes/rivers/LinearClasses.md) | Absolute linear bound in the number of phases, using separate physical and internal cutoffs | [verify_linear_classes](all_bases/notes/rivers/verify_linear_classes.py) |
| [NearPhaseCount](all_bases/notes/rivers/NearPhaseCount.md) | An upper bound close to the length of a label from its angular distribution and rotation orbits | [verify_lower_terminal](all_bases/notes/comparison/verify_lower_terminal.py) |
| [TypicalRadices](all_bases/notes/rivers/TypicalRadices.md) | An upper bound of $(1+o(1))m$ on all meeting classes for a density-one set of bases | [verify_lower_terminal](all_bases/notes/comparison/verify_lower_terminal.py) |
| [LabelCounts](all_bases/notes/rivers/LabelCounts.md) | Artin's density at two gives the frequency of bases with exactly two labels. Normal orders of the number and largest size of the labels give a typical first-exit estimate | [verify_label_counts](all_bases/notes/rivers/verify_label_counts.py) |
| [LongLabels](all_bases/notes/rivers/LongLabels.md) | Count the bases whose maximum period exceeds $c b/(\log b)^\kappa$. A matching secondary term uses the recent Dedekind zeta result for the lower bound | [verify_long_labels](all_bases/notes/rivers/verify_long_labels.py) |
| [FastMeetings](all_bases/notes/rivers/FastMeetings.md) | A sharp exponent for meetings with a prescribed positive lag | — |
| [ExitTimeScale](all_bases/notes/rivers/ExitTimeScale.md) | The time needed to collapse a full set of entries | [verify_exit_estimates](all_bases/notes/rivers/verify_exit_estimates.py) |
| [FastScale](all_bases/notes/rivers/FastScale.md) | A necessary arithmetic condition for fast meetings | — |

## Comparison recurrences

### Growth and return

| Note | Subject | Checks and code |
|---|---|---|
| [GrowthGap](all_bases/notes/comparison/GrowthGap.md) | A gap between linear and exponential comparison growth | — |
| [WiderIntervals](all_bases/notes/comparison/WiderIntervals.md) | Shorter return lengths and wider intervals of exponents | — |
| [OrderedDigits](all_bases/notes/comparison/OrderedDigits.md) | Ordered digit sums and shorter return times | — |
| [DigitReversal](all_bases/notes/comparison/DigitReversal.md) | Reversing digit order with sublinear overhead | — |
| [BalancedPrefixes](all_bases/notes/comparison/BalancedPrefixes.md) | Reversing digit order with control at intermediate prefixes | — |
| [NearLinear](all_bases/notes/comparison/NearLinear.md) | Near-linear return and a stronger growth dichotomy | — |
| [SquareRootReturn](all_bases/notes/comparison/SquareRootReturn.md) | A square-root scale for the extra digits in a return | — |
| [IntervalSplits](all_bases/notes/comparison/IntervalSplits.md) | Split the longer current interval, controlling the weight changes even across opposite digit boundaries | [verify_adaptive_prefixes](all_bases/notes/comparison/verify_adaptive_prefixes.py) |
| [AdaptivePrefixes](all_bases/notes/comparison/AdaptivePrefixes.md) | Reverse the order with intermediate cost $O_b(\sqrt{p\log\log(10+p)})$ and improve the reverse peak and return estimates | [verify_adaptive_prefixes](all_bases/notes/comparison/verify_adaptive_prefixes.py) |
| [ClockRates](all_bases/notes/comparison/ClockRates.md) | Growth of a surviving comparison at powers of the base | — |
| [GrowthEquivalence](all_bases/notes/comparison/GrowthEquivalence.md) | Coincidence and computability of the upper growth thresholds, with a repeatable fastest path | [Verify translated pieces](all_bases/notes/comparison/verify_growth_equivalence.py) |
| [ExactLiftSurvival](all_bases/notes/comparison/ExactLiftSurvival.md) | Counting exact survivors at the critical coefficient and replacing the early deadline by survival | [verify_exact_lift_survival](all_bases/notes/comparison/verify_exact_lift_survival.py) |
| [SurvivorRecursion](all_bases/notes/comparison/SurvivorRecursion.md) | At the ordered threshold, exact survivors from heights and clocks through $H$ have at most $(\log\log H)^{1/2+o(1)}$ states at the common clock | [verify_survivor_recursion](all_bases/notes/comparison/verify_survivor_recursion.py) |
| [LifetimeWindows](all_bases/notes/comparison/LifetimeWindows.md) | At the ordered threshold, a polynomial or power-sized entry must hit or turn negative at almost every sufficiently high scale, with a short interval for each exceptional lifetime | [verify_lifetime_windows](all_bases/notes/comparison/verify_lifetime_windows.py) |
| [StartingClocks](all_bases/notes/comparison/StartingClocks.md) | Count widely separated deadlines with high terminal values from either early or late entries one unit above the threshold | [verify_starting_clocks](all_bases/notes/comparison/verify_starting_clocks.py) |
| [ExactLiftAlgorithm](all_bases/notes/comparison/ExactLiftAlgorithm.md) | Reusing aligned intervals for exact exits and polynomial time in the height for the critical triples | [verify_exact_lift_algorithm](all_bases/notes/comparison/verify_exact_lift_algorithm.py) |
| [ExactLiftDeadline](all_bases/notes/comparison/ExactLiftDeadline.md) | A finite sufficient condition with a delayed deadline and a necessary phase condition | [verify_exact_lift_deadline](all_bases/notes/comparison/verify_exact_lift_deadline.py) |
| [ExactLiftOneMore](all_bases/notes/comparison/ExactLiftOneMore.md) | When adding one unit lets the exact comparison track an upper witness | [verify_exact_lift_one_more](all_bases/notes/comparison/verify_exact_lift_one_more.py) |
| [ExactLiftMargins](all_bases/notes/comparison/ExactLiftMargins.md) | Sharp one-step margins on the allowed residue progression and conditional recovery | [verify_exact_lift_margins](all_bases/notes/comparison/verify_exact_lift_margins.py) |
| [CertifiedSpeed](all_bases/notes/comparison/CertifiedSpeed.md) | Finite tests determining the fastest critical upper speed | — |
| [RowSpeed](all_bases/notes/comparison/RowSpeed.md) | A speed bound in every base and a count of row repetitions | — |
| [LinearComparison](all_bases/notes/comparison/LinearComparison.md) | A linear bound for digit-sum comparisons | — |
| [SpatialCompression](all_bases/notes/comparison/SpatialCompression.md) | Polynomially many records in the digit length for every fixed coefficient on an increasing clock | [verify_spatial_compression](all_bases/notes/comparison/verify_spatial_compression.py) |
| [EntryExponent](all_bases/notes/comparison/EntryExponent.md) | Counting only active prefixes in the class bound | [verify_spatial_compression](all_bases/notes/comparison/verify_spatial_compression.py) |
| [AnyStride](all_bases/notes/comparison/AnyStride.md) | Reverse estimates at every positive integer stride | — |
| [GrowingStride](all_bases/notes/comparison/GrowingStride.md) | Repeated increasing clocks and reverse bounds with explicit stride dependence | [verify_single_drift](all_bases/notes/rivers/verify_single_drift.py) |
| [FastStride](all_bases/notes/comparison/FastStride.md) | Recovery above the stride with a logarithmic margin | — |
| [ShortMargins](all_bases/notes/comparison/ShortMargins.md) | Explicit upper and lower margins in bases at least eleven | [verify_brackets](all_bases/notes/rivers/verify_brackets.py) |
| [TwoDigitPassage](all_bases/notes/comparison/TwoDigitPassage.md) | At every $b\ge64$, passage by the unit deadline at $\lfloor7b/16\rfloor$ without a phase test, and exclusion of exact zero lead on nonzero labels at every lower coefficient | [verify_two_digit_passage](all_bases/notes/comparison/verify_two_digit_passage.py) |
| [ThirdPassage](all_bases/notes/comparison/ThirdPassage.md) | Unit deadline and exclusion of zero lead at $\lceil b/3\rceil$ for all $b\ge11$. A uniform hand proof above a fixed threshold and an integer certificate for the remaining local inequalities | [verify_third_passage](all_bases/notes/comparison/verify_third_passage.py) |
| [UpperDigit](all_bases/notes/comparison/UpperDigit.md) | Linear peak bound from arbitrary floors for increasing clocks at coefficient $-\lceil3b/8\rceil$, all $b\ge11$ | [verify_upper_digit](all_bases/notes/comparison/verify_upper_digit.py) |
| [FourRowBarrier](all_bases/notes/rivers/FourRowBarrier.md) | One proof of crossing by $S/b+1$ from $b=11$ and order six, with the smaller of the two margins | [Lean proof](all_bases/lean/Classification/General/BarrierSpeed.lean) |
| [SpeedB](all_bases/notes/comparison/SpeedB.md) | A speed-$b$ crossing by $S/b+1$, an exact deadline on the stable nonzero cycles and a uniform class exponent $b+9$ | [verify_speed_b](all_bases/notes/comparison/verify_speed_b.py) |
| [BoundedRepetitions](all_bases/notes/comparison/BoundedRepetitions.md) | A bounded number of repeated rows in every base | — |
| [AllTimeLag](all_bases/notes/comparison/AllTimeLag.md) | Finite clocks, sparse entries and the largest lag over all time | — |

### Limits and passage times

| Note | Subject | Checks and code |
|---|---|---|
| [LimitPaths](all_bases/notes/comparison/LimitPaths.md) | Slopes and intercepts of limiting comparisons | — |
| [GridTimes](all_bases/notes/comparison/GridTimes.md) | One-sided growth at terminating times and simultaneous affine approximations of actual rivers | — |
| [CenteredDigits](all_bases/notes/comparison/CenteredDigits.md) | One integer comparison on both sides of time zero, with digits from $-1$ to $b-2$. Its number of distinct tails is between neighboring grid ranks | [verify_centered_digits](all_bases/notes/comparison/verify_centered_digits.py) |
| [PowerCopies](all_bases/notes/comparison/PowerCopies.md) | Bounded errors at twice the clock on every sparse digit sum, with exact copies of another comparison around the powers | [verify_power_copies](all_bases/notes/comparison/verify_power_copies.py) |
| [CriticalSpeed](all_bases/notes/comparison/CriticalSpeed.md) | Last passage times and a critical coefficient | — |
| **[BernoulliLines](all_bases/notes/comparison/BernoulliLines.md)** | A local optimum in the weighted coordinate is a line price. The bound follows from two terminating levels without differentiation | [exact first passages in Lean](all_bases/lean/Classification/General/BernoulliLines.lean) · [finite extraction](all_bases/lean/Classification/General/CoarseExtremal.lean) · [rigidity](all_bases/lean/Classification/General/Rigidity.lean) · [checks](all_bases/notes/comparison/verify_bernoulli_lines.py) |
| [TwoWeights](all_bases/notes/comparison/TwoWeights.md) | At a strictly supported slope, two digit weights force growth of small deficits and a uniform gap after every late start | [verify_fast_lines](all_bases/notes/comparison/verify_fast_lines.py) |
| [FastLines](all_bases/notes/comparison/FastLines.md) | Hand proof of strict support for the first line of each speed $b^v$, $v\ge1$, at every $b\ge11$ | [high slopes in Lean](all_bases/lean/Classification/General/HighLine.lean) · [verify_fast_lines](all_bases/notes/comparison/verify_fast_lines.py) |
| **[SharpLines](all_bases/notes/comparison/SharpLines.md)** | Without a residue restriction the least coefficient at speed $b^v$ is exactly $b^v-v(b-1)$ for every $b\ge2$ and integer $v\ge1$ | [verify_sharp_lines](all_bases/notes/comparison/verify_sharp_lines.py) |
| [HigherBand](all_bases/notes/comparison/HigherBand.md) | Boundedly many signed exits at speeds $b^v$ for $3\le v\le b/16$ on one coefficient band, allowing zero lead and bounded misses | [checks](all_bases/notes/comparison/verify_higher_band.py) |
| [PhaseCharge](all_bases/notes/comparison/PhaseCharge.md) | A lower bound on the cost of slope $b$ from a string of doubled residues. In particular $g_1\ge6$ for $b\ge100$ on nonzero cycles | [verify_phase_charge](all_bases/notes/comparison/verify_phase_charge.py) |
| [HigherCharge](all_bases/notes/comparison/HigherCharge.md) | Nonzero phases at $v\ge2$ require at least one more unit than zero, with upper margin determined by the last low phase | [verify_phase_charge](all_bases/notes/comparison/verify_phase_charge.py) |
| **[SupportedRecords](all_bases/notes/comparison/SupportedRecords.md)** | Each such line yields infinite exact trajectories in every phase and a finite stable list of hits and near misses, with at most four records per tag at speed $b$ | [verify_fast_lines](all_bases/notes/comparison/verify_fast_lines.py) |
| [FiniteWeights](all_bases/notes/comparison/FiniteWeights.md) | Effective compactness of the cumulative digit bounds via rational nested grids, with computable early and late exclusions | [verify_finite_weights](all_bases/notes/comparison/verify_finite_weights.py) |
| **[PowerTrials](all_bases/notes/comparison/PowerTrials.md)** | A uniform $\Pi^0_1$ test for $g_v\le A$, and a terminating algorithm for its ordered upper counterpart at every $b\ge11$, $v\ge1$ | [verify_finite_weights](all_bases/notes/comparison/verify_finite_weights.py) |
| [FastBand](all_bases/notes/comparison/FastBand.md) | A bounded positive-lead table with one record per tag on a common band of coefficients for every $b\ge128$ | [verify_fast_band](all_bases/notes/comparison/verify_fast_band.py) |
| [BlockCosts](all_bases/notes/comparison/BlockCosts.md) | Weighted minimum cost for a block of $b$ exact clock inputs. Uniform lower bound of three for the speed-$b$ coefficient on stable nonzero cycles in the short range | [verify_block_costs](all_bases/notes/comparison/verify_block_costs.py) |
| **[ShortBand](all_bases/notes/comparison/ShortBand.md)** | A single drift giving linear-width intervals on both sides of each row by corrected phase at every $b\ge11$, on all nonzero labels | [verify_short_band](all_bases/notes/comparison/verify_short_band.py) |
| [DepartureTimes](all_bases/notes/comparison/DepartureTimes.md) | Sparse departure times for an actual digital river | — |
| [CriticalPassages](all_bases/notes/comparison/CriticalPassages.md) | Finite exact first-passage data at the fastest upper speed and one inverse equation per triple | [verify_critical_passages](all_bases/notes/comparison/verify_critical_passages.py) |
| [StableRecords](all_bases/notes/comparison/StableRecords.md) | Exact indefinite continuation after a passage or a polynomial miss at the fastest upper speed | [verify_stable_records](all_bases/notes/comparison/verify_stable_records.py) |
| [FirstUnitCoefficient](all_bases/notes/comparison/FirstUnitCoefficient.md) | The least coefficient with an exact unit-speed path on each stable rotation orbit in sufficiently large bases | [verify_first_unit](all_bases/notes/comparison/verify_first_unit.py) |
| [ExactAttainment](all_bases/notes/comparison/ExactAttainment.md) | The maximal limiting speed at the first exact macroscopic coefficient is realized by an infinite path in each phase. Every infinite path has a quantized limit at powers | [verify_exact_attainment](all_bases/notes/comparison/verify_exact_attainment.py) |
| [ExactFloor](all_bases/notes/comparison/ExactFloor.md) | The first failure of a linear peak bound for exact paths gives near-power passages from heights at most $Dh+a-2$ in every phase, with at most $O(\sqrt{\log N\log\log\log N})$ exceptional orders in $[N,2N]$ | [verify_exact_floor](all_bases/notes/comparison/verify_exact_floor.py) |
| [JumpLifetime](all_bases/notes/comparison/JumpLifetime.md) | At the exact finite growth threshold the jump of a reverse envelope locates a failure's lifetime within $O_b(1+\log_b^* h)$ orders | [verify_jump_lifetime](all_bases/notes/comparison/verify_jump_lifetime.py) |
| [AlignedDeficits](all_bases/notes/comparison/AlignedDeficits.md) | Subdivision from the right bounds both speed errors by $O_b(\log t)$ on the continuing paths at the first exact macroscopic and unit-speed coefficients | [verify_exact_attainment](all_bases/notes/comparison/verify_exact_attainment.py) |
| [CriticalLaunches](all_bases/notes/comparison/CriticalLaunches.md) | At sufficiently large bases almost every start on each fixed phase progression attains the fastest critical speed. The speed may be below one | [verify_exact_attainment](all_bases/notes/comparison/verify_exact_attainment.py) |
| [FiniteMesh](all_bases/notes/comparison/FiniteMesh.md) | A height cutoff for the speed bound and extraction of prescribed-phase finite witnesses | [verify_finite_mesh](all_bases/notes/comparison/verify_finite_mesh.py) |
| [TwoUnitTransfer](all_bases/notes/comparison/TwoUnitTransfer.md) | Uniform signed approach to a deadline with two additional coefficient units | [verify_two_unit_transfer](all_bases/notes/comparison/verify_two_unit_transfer.py) |
| [OneGapTest](all_bases/notes/comparison/OneGapTest.md) | A single-order witness equivalent to a uniform boosted signed deadline bound, and a smaller delayed sufficient test at one extra unit | [verify_one_gap_test](all_bases/notes/comparison/verify_one_gap_test.py) |
| [FiniteUnitBracket](all_bases/notes/comparison/FiniteUnitBracket.md) | A finite ordered test locates the first exact unit coefficient in $\{d_r,d_r+1,d_r+2\}$ and $d_{r-1}\le d_r+1$ | [verify_finite_unit_bracket](all_bases/notes/comparison/verify_finite_unit_bracket.py) |
| [FiniteLayers](all_bases/notes/comparison/FiniteLayers.md) | Sum both losses from the finite lower endpoint, paying separately for late deletions without knowing their last order | [verify_finite_layers](all_bases/notes/comparison/verify_finite_layers.py) |
| [FiniteTracking](all_bases/notes/comparison/FiniteTracking.md) | A near hit on one finite mesh gives a signed deadline bound at two additional units, including inactive orbits | [verify_finite_unit_bracket](all_bases/notes/comparison/verify_finite_unit_bracket.py) |
| [UnitTrials](all_bases/notes/comparison/UnitTrials.md) | A computable lower estimate of $c_r$ with at most two increases, with polynomial work per height at fixed base | [verify_unit_trials](all_bases/notes/comparison/verify_unit_trials.py) |
| [TerminalTables](all_bases/notes/comparison/TerminalTables.md) | A terminating computation of the signed tables above the finite bracket, including an explicit interval of simultaneous early tables | [verify_terminal_tables](all_bases/notes/comparison/verify_terminal_tables.py) |
| [BoostedShift](all_bases/notes/comparison/BoostedShift.md) | Recovering the speed-$b$ line after a one-cell displacement and compressing the terminal signed positions | [verify_boosted_shift](all_bases/notes/comparison/verify_boosted_shift.py) |
| [ImageLoss](all_bases/notes/comparison/ImageLoss.md) | Counting the first image of the records to bound all river classes by a fixed power of $1+\log(1+\log(2+e+\log_b^* X))$ | [verify_boosted_shift](all_bases/notes/comparison/verify_boosted_shift.py) |
| [SpeedBCeiling](all_bases/notes/comparison/SpeedBCeiling.md) | A uniform normalized velocity bound of $1+O(b^{-1/12})$ at speed $b$ for all coefficients of size at most $4b$ | [verify_speed_b_records](all_bases/notes/comparison/verify_speed_b_records.py) |
| [SpeedBRecords](all_bases/notes/comparison/SpeedBRecords.md) | Bounded early arrivals and one exact record per tag at the boosted coefficient $b+c$ | [verify_speed_b_records](all_bases/notes/comparison/verify_speed_b_records.py) |
| [FiniteFastAgreement](all_bases/notes/comparison/FiniteFastAgreement.md) | A fixed tower height suffices for speed-$b$ agreement and the exclusion of two records at one tag | [verify_finite_fast_agreement](all_bases/notes/comparison/verify_finite_fast_agreement.py) |
| [FiniteSpeedB](all_bases/notes/comparison/FiniteSpeedB.md) | Finite-height velocity and lead bounds, and the exact arrival on the zero phase | [verify_finite_speed_b](all_bases/notes/rivers/verify_finite_speed_b.py) |
| [TwoStates](all_bases/notes/comparison/TwoStates.md) | A two-state deadline rule in the central phase gap, including a pair of exact parallel paths | [verify_two_states](all_bases/notes/comparison/verify_two_states.py) |
| [TypicalLaunches](all_bases/notes/comparison/TypicalLaunches.md) | Density-one success at every fixed clock for the first exact unit speed, including short signed changes of speed | [verify_typical_launches](all_bases/notes/comparison/verify_typical_launches.py) |
| [LocalLaunches](all_bases/notes/comparison/LocalLaunches.md) | Density-one success in every interval longer than the logarithmic scale and on the short programmed intervals of PowerPlacements | [verify_local_digits](all_bases/notes/rivers/verify_local_digits.py) |
| [ProjectedRecords](all_bases/notes/comparison/ProjectedRecords.md) | Charge both predecessor chains or a full history in a cyclic component. Same-tag deficits separate after one update up to $b^{\delta n}$ for fixed $\delta<1/2$ | [verify_record_separation](all_bases/notes/comparison/verify_record_separation.py) |
| [PrefixCapture](all_bases/notes/comparison/PrefixCapture.md) | Equal-clock meetings in spatial prefix intervals of mass above one half under two sampling laws on long cycles | [verify_prefix_capture](all_bases/notes/comparison/verify_prefix_capture.py) |
| [LinearDeficits](all_bases/notes/comparison/LinearDeficits.md) | Linear separation of all same-tag records at $c+1$ through $\kappa_b n^2/\log n$, including hits of different leads. Only boundedly many distinct deficits in a linear window | [verify_linear_deficits](all_bases/notes/comparison/verify_linear_deficits.py) |
| [SimultaneousRelease](all_bases/notes/comparison/SimultaneousRelease.md) | Vary a smaller order to release two deficits simultaneously without assuming that the gap is small | [verify_aligned_records](all_bases/notes/comparison/verify_aligned_records.py) |
| [AlignedRecords](all_bases/notes/comparison/AlignedRecords.md) | Any one-unit path within $o((\log t)^2/\log\log t)$ of the line forces a single permanent table on the orbit | [verify_aligned_records](all_bases/notes/comparison/verify_aligned_records.py) |
| [TrackedLaunches](all_bases/notes/comparison/TrackedLaunches.md) | From one sufficiently close path to typical launches and a proper rank drop in the missing-middle case | [verify_aligned_records](all_bases/notes/comparison/verify_aligned_records.py) |
| [QuantitativeImages](all_bases/notes/comparison/QuantitativeImages.md) | Explicit dependence on the base in both mean bounds for intermediate terminal positions | [verify_radix_counts](all_bases/notes/comparison/verify_radix_counts.py) |
| [LowerTerminal](all_bases/notes/comparison/LowerTerminal.md) | A signed terminal table above an active orbit and a bound on successive exact coefficients | [verify_lower_terminal](all_bases/notes/comparison/verify_lower_terminal.py) |
| [WitnessTransport](all_bases/notes/comparison/WitnessTransport.md) | Moving a short witness at the cost of the digit sum of the delay plus two units | [verify_witness_transport](all_bases/notes/comparison/verify_witness_transport.py) |
| [RecordLaunches](all_bases/notes/comparison/RecordLaunches.md) | Complete large-start coverage from a recurring miss and a necessary succession of surpluses in any exception | [verify_record_launches](all_bases/notes/comparison/verify_record_launches.py) |
| [IntermediateCounts](all_bases/notes/comparison/IntermediateCounts.md) | Average count of intermediate endpoints one coefficient above unit speed and a finite class bound at gap one | [verify_intermediate_counts](all_bases/notes/comparison/verify_intermediate_counts.py) |
| [LargeDeficits](all_bases/notes/comparison/LargeDeficits.md) | Uniform successor count after a large deficit and the cost of long nonperiodic chains | [verify_large_deficits](all_bases/notes/comparison/verify_large_deficits.py) |
| [LayerCounts](all_bases/notes/comparison/LayerCounts.md) | A class-count exponent from the first exact unit speeds, with no additional logarithmic factor | [verify_layer_counts](all_bases/notes/comparison/verify_layer_counts.py) |
| [CrossingCost](all_bases/notes/comparison/CrossingCost.md) | Computing critical speeds by a weighted crossing cost | — |
| [UniformSpeedGap](all_bases/notes/comparison/UniformSpeedGap.md) | Excluding speed $b$ for all nonzero labels at coefficient at most one, with a bound on repeated rows | [Exact finite range](all_bases/notes/comparison/verify_speed_gap.py) |
| [PhaseSpeed](all_bases/notes/comparison/PhaseSpeed.md) | A cycle-dependent weighted cost bounds the fastest critical speed by one in every sufficiently large radix | — |
| [GroupSpeed](all_bases/notes/comparison/GroupSpeed.md) | A sharp leading speed-b threshold for cycles of length at least b to the power 3/4 | [verify_group_speed](all_bases/notes/comparison/verify_group_speed.py) |
| [SpeedEnvelope](all_bases/notes/comparison/SpeedEnvelope.md) | A power bound on growth between the upper threshold and the speed-b boundary | [verify_speed_envelope](all_bases/notes/comparison/verify_speed_envelope.py) |
| [LogarithmicError](all_bases/notes/comparison/LogarithmicError.md) | From a limiting speed to a logarithmic error at finite times | — |
| [DigitDelay](all_bases/notes/comparison/DigitDelay.md) | A delay forced by the digits of the last passage time | — |

### Cycles and thresholds

| Note | Subject | Checks and code |
|---|---|---|
| [Returns](all_bases/notes/comparison/Returns.md) | Single-digit crossings in nonzero doubling cycles | — |
| [CycleThreshold](all_bases/notes/comparison/CycleThreshold.md) | A digit-sum threshold for an arbitrary doubling cycle | — |
| [UnitRotation](all_bases/notes/comparison/UnitRotation.md) | A rotation number and a threshold continuous in the distribution of a cycle | — |
| [CubeThreshold](all_bases/notes/comparison/CubeThreshold.md) | Third-digit passage or bounded comparison, uniformly over all cycles at large radices | [verify_cube_threshold](all_bases/notes/comparison/verify_cube_threshold.py) |
| [UniformRotation](all_bases/notes/comparison/UniformRotation.md) | Rational enclosure of the third-digit threshold for uniform phases | [verify_rotation_bound](all_bases/notes/comparison/verify_rotation_bound.py) |
| [RotationIteration](all_bases/notes/comparison/RotationIteration.md) | Nested bounds for a continuous limiting threshold on cycle distributions | — |
| [RotationStep](all_bases/notes/comparison/RotationStep.md) | The rotation velocities converge to a step by extremal exponential weights | [verify_rotation_step](all_bases/notes/comparison/verify_rotation_step.py) |
| [UnitFront](all_bases/notes/comparison/UnitFront.md) | The position of the step is the limit of the finite thresholds at velocity one and depends continuously on the measure | [verify_rotation_step](all_bases/notes/comparison/verify_rotation_step.py) |
| [SpeedFront](all_bases/notes/comparison/SpeedFront.md) | The same normalized coefficient separates speed-$b$ passage from negligible progress on a fixed number of cells | [verify_rotation_step](all_bases/notes/comparison/verify_rotation_step.py) |
| [FastBracket](all_bases/notes/comparison/FastBracket.md) | A finite integer $f_r$ on each nonzero rotation orbit bounds both least speed-$b$ coefficients in $[f_r,f_r+2]$ | [verify_fast_bracket](all_bases/notes/comparison/verify_fast_bracket.py) |
| [FastTracking](all_bases/notes/comparison/FastTracking.md) | A two-unit increase transfers the finite near hit to signed deadlines at speed $b$ in every higher order | [verify_fast_bracket](all_bases/notes/comparison/verify_fast_bracket.py) |
| [FastRecords](all_bases/notes/comparison/FastRecords.md) | The first exact speed-$b$ coefficient has a stable list of at most four records per tag. A miss gives all large launches on that tag | [verify_fast_records](all_bases/notes/comparison/verify_fast_records.py) |
| [FastOneUnit](all_bases/notes/comparison/FastOneUnit.md) | An actual hit on that list makes one extra coefficient unit sufficient for the signed lower passage | [verify_fast_records](all_bases/notes/comparison/verify_fast_records.py) |
| [FastPulse](all_bases/notes/rivers/FastPulse.md) | The last period before a short reset lies in one spatial cell and gives only $O(u/b)$ distinct terminal depths on average | [verify_fast_pulse](all_bases/notes/rivers/verify_fast_pulse.py) |
| [Interpolation](all_bases/notes/comparison/Interpolation.md) | Upper deadlines between unit speed and speed $b$ by completing a partial spatial interval across the next clock carry | [verify_interpolation](all_bases/notes/comparison/verify_interpolation.py) |
| [PassageExponent](all_bases/notes/comparison/PassageExponent.md) | Matching exponent for the passage time and the forced position before every exceptional repetition, including large orbit gaps | [verify_interpolation](all_bases/notes/comparison/verify_interpolation.py) |
| [HarmonicBound](all_bases/notes/comparison/HarmonicBound.md) | Count constant leading clock digits to bound the crossing time from below at coefficient increments of order $b/\log b$ | [verify_harmonic_passage](all_bases/notes/comparison/verify_harmonic_passage.py) |
| [HarmonicPassage](all_bases/notes/comparison/HarmonicPassage.md) | A matching passage law with breakpoints at $H_k$ and scaled times $1/k$ on the fast side | [verify_harmonic_passage](all_bases/notes/comparison/verify_harmonic_passage.py) |
| [LagGain](all_bases/notes/comparison/LagGain.md) | A quantitative one-period comparison for a cycle tending to the point mass at zero | [verify_lag_gain](all_bases/notes/comparison/verify_lag_gain.py) |
| [RotationRate](all_bases/notes/comparison/RotationRate.md) | Explicit uniform precision for the unit level and one-period surplus under all doubling-invariant measures | [verify_rotation_rate](all_bases/notes/comparison/verify_rotation_rate.py) |
| [RelativeSpeedB](all_bases/notes/comparison/RelativeSpeedB.md) | Upper and lower speed-$b$ estimates to relative precision on the width $\Xi+\Lambda$ of every nonzero cycle | [verify_lag_gain](all_bases/notes/comparison/verify_lag_gain.py) |
| [UniformHarmonic](all_bases/notes/comparison/UniformHarmonic.md) | The harmonic passage law and the simultaneous constant $2/3$ for all nonzero cycles, allowing $\Xi+\Lambda\to0$ | [verify_lag_gain](all_bases/notes/comparison/verify_lag_gain.py) |
| [FiniteHarmonic](all_bases/notes/comparison/FiniteHarmonic.md) | Replace limiting last passages by the first cells with a substantial excess. Harmonic bounds hold throughout the explicit range $h\ge b^{b^6}$ | [verify_finite_harmonic](all_bases/notes/comparison/verify_finite_harmonic.py) |
| [LongHarmonic](all_bases/notes/comparison/LongHarmonic.md) | Relative passage times at growing harmonic arguments on long cycles and inversion to an error $o(b/\log b)$ in cell indices | [verify_long_harmonic](all_bases/notes/comparison/verify_long_harmonic.py) |
| [IntegerPeriods](all_bases/notes/comparison/IntegerPeriods.md) | An integer schedule of width $J(\log J+2\gamma-1)+O(\sqrt J\log J)$ and a matching converse from the two ends of the array | [verify_integer_periods](all_bases/notes/comparison/verify_integer_periods.py) |
| [SharpPassage](all_bases/notes/comparison/SharpPassage.md) | Second-order harmonic scale on long cycles with an error smaller than every fixed inverse power of $\log b$ relative to the scale | [verify_sharp_passage](all_bases/notes/comparison/verify_sharp_passage.py) |
| [WeightedBoost](all_bases/notes/comparison/WeightedBoost.md) | Any fixed multiple of speed $b$ from a coefficient of order $b^2/\log b$ without a phase restriction | [verify_weighted_boost](all_bases/notes/comparison/verify_weighted_boost.py) |
| [UpperBoost](all_bases/notes/comparison/UpperBoost.md) | Two relative digit depths give a matched exponential upper bound without prescribing phases | [verify_higher_speed](all_bases/notes/comparison/verify_higher_speed.py) |
| [TightSpeed](all_bases/notes/comparison/TightSpeed.md) | Relative error $O(\log b/b)$ near speed $b$ and the first passage-time correction whenever $a/b\to\infty$ below $b^2$ by a fixed fraction | [verify_tight_speed](all_bases/notes/comparison/verify_tight_speed.py) |
| [HigherSpeed](all_bases/notes/comparison/HigherSpeed.md) | Passage time from fraction $u$ in units of $P/b$ tends to $(1-u)e^{-c}$ when $a\log b/b^2\to c>0$, and has exponent $-\alpha$ when $a/b^2\to\alpha\in(0,1)$ | [verify_higher_speed](all_bases/notes/comparison/verify_higher_speed.py) |
| [ShorterShifts](all_bases/notes/comparison/ShorterShifts.md) | Recover a displacement using carry order $O(b/\log b)$ and shifts with a single nonzero digit | [verify_weighted_boost](all_bases/notes/comparison/verify_weighted_boost.py) |
| [LagThreshold](all_bases/notes/comparison/LagThreshold.md) | The recoverable fraction is $\alpha^b e^{o(b)}$ at fixed interior margin $\alpha$ above the speed-$b$ threshold. Separate scales can survive to the deadline | [verify_lag_threshold](all_bases/notes/comparison/verify_lag_threshold.py) |
| [OneGapSynchronization](all_bases/notes/comparison/OneGapSynchronization.md) | A delayed release in one scale and phase synchronizes at a unique early record by the fifth cut | [verify_one_gap_sync](all_bases/notes/comparison/verify_one_gap_sync.py) |
| [OneGapRecursion](all_bases/notes/comparison/OneGapRecursion.md) | At the next deadline a high state is determined by a first successful power. Neighboring choices are compared by one critical signed transfer | [verify_one_gap_recursion](all_bases/notes/comparison/verify_one_gap_recursion.py) |
| [OneGapSparse](all_bases/notes/comparison/OneGapSparse.md) | Reflection at orders $h=b^L+L+1$, typical success with a moving prefix, and the two consecutive miss test on this subsequence | [verify_one_gap_sparse](all_bases/notes/comparison/verify_one_gap_sparse.py) |
| [PowerLift](all_bases/notes/comparison/PowerLift.md) | A common set of starts for all power prefixes. At one unit above threshold, almost every launch survives with lower ratio at least $1-1/b$ along powers | [verify_power_lift](all_bases/notes/comparison/verify_power_lift.py) |
| [TerminalLaunches](all_bases/notes/comparison/TerminalLaunches.md) | Before a low terminal endpoint the projected chain excludes hits and all linear deficits on typical orders, and a fixed interval about the canonical deficit at every large order | [release checks](all_bases/notes/comparison/verify_power_lift.py) |
| [MiddleLaunches](all_bases/notes/comparison/MiddleLaunches.md) | At the first exact coefficient, entire intervals of starts agree by phase and succeed on the exponent bands. Failure forces a large surplus before the last cell | [pivot checks](all_bases/notes/comparison/verify_middle_launches.py) |
| [FastBarrier](all_bases/notes/comparison/FastBarrier.md) | The count can drop at most two below the fast line outside a carry recovery once the coefficient exceeds the last low representative by three | [checks](all_bases/notes/comparison/verify_fast_barrier.py) |
| [LastLowBit](all_bases/notes/comparison/LastLowBit.md) | For linear periods a Burgess estimate and two ordinary carries preclude fast hits on a positive proportion of tags below or at the first high representative | [checks](all_bases/notes/comparison/verify_fast_barrier.py) |
| [SuccessiveTests](all_bases/notes/comparison/SuccessiveTests.md) | A high cut followed by another before a terminal gap has deficit at most $(1+O(\log b/b))P/b^2$ on typical orders. Large misses have at most two specified high successors per tag | [checks](all_bases/notes/comparison/verify_successive_tests.py) |
| [SignedFront](all_bases/notes/comparison/SignedFront.md) | Bounded arrivals at all coefficients in the open speed interval and a unique missed value below the last low phase | [verify_signed_front](all_bases/notes/comparison/verify_signed_front.py) |
| [GeometricThreshold](all_bases/notes/comparison/GeometricThreshold.md) | A factor of at most one half per scale, or one quarter for uniform phases | — |
| [DigitScales](all_bases/notes/comparison/DigitScales.md) | Transferring integer comparisons to successive fixed scales, including signed starts | [verify_digit_scales](all_bases/notes/comparison/verify_digit_scales.py) |
| [AllDepthThreshold](all_bases/notes/comparison/AllDepthThreshold.md) | One asymptotic passage or boundedness criterion for all heights and all cycles | [verify_digit_scales](all_bases/notes/comparison/verify_digit_scales.py) |
| [RotationMargins](all_bases/notes/comparison/RotationMargins.md) | Signed speed bounds and a finite error estimate for sampling a doubling cycle | — |
| [LinearMargins](all_bases/notes/comparison/LinearMargins.md) | At distance $r$ from the two limiting sign boundaries, the speed is at least $r/(512\cdot 2^j)$ in magnitude at every iterate | [checks](all_bases/notes/comparison/verify_linear_margins.py) |
| [ScaleError](all_bases/notes/comparison/ScaleError.md) | Error propagation through a growing number of comparison scales | — |
| [ShrinkingMargin](all_bases/notes/comparison/ShrinkingMargin.md) | A radix-dependent cost margin with class-count and meeting-window consequences | — |
| [DescentTime](all_bases/notes/comparison/DescentTime.md) | How the time to descend one strip bounds the next threshold interval | [verify_rotation_contraction](all_bases/notes/comparison/verify_rotation_contraction.py) |
| [FasterMargin](all_bases/notes/comparison/FasterMargin.md) | A smaller normalized error at all depths using fewer scales | — |
| [UnitDrop](all_bases/notes/comparison/UnitDrop.md) | A quantitative decrease of the iterated velocity on every parameter interval a little longer than one | [checks](all_bases/notes/comparison/verify_unit_drop.py) |
| [FourPeriods](all_bases/notes/comparison/FourPeriods.md) | An inequality on four complete periods gives a comparison independent of duration | [checks](all_bases/notes/comparison/verify_four_periods.py) |
| **[PowerMargin](all_bases/notes/comparison/PowerMargin.md)** | A normalized cost margin $b^{-\alpha}$ at all orders for any fixed $0<\alpha<1/6$, uniformly over all cycles in sufficiently large bases | [checks](all_bases/notes/comparison/verify_power_margin.py) |
| [MovingArgument](all_bases/notes/comparison/MovingArgument.md) | One-sided sampling along a moving reference, including curved segments and resonances at integer contacts | [checks](all_bases/notes/comparison/verify_moving_argument.py) |
| **[ThirdMargin](all_bases/notes/comparison/ThirdMargin.md)** | Uniform all-order cost error $b^{-\gamma}$ for any fixed $0<\gamma<1/3$, by moving the reference and shortening the final cells | [checks](all_bases/notes/comparison/verify_third_margin.py) |
| [EightRotations](all_bases/notes/comparison/EightRotations.md) | A descending strip uses a counted number of period seams. The limiting cost interval has width at most $2^{-26}$ after eight iterations | [integer certificate](all_bases/notes/comparison/verify_eight_rotations.py) |
| [EffectiveScales](all_bases/notes/comparison/EffectiveScales.md) | Explicit bounds for the number of periods and the cost of changing digit scales at every $b\ge2^{256}$ | [checks](all_bases/notes/comparison/verify_effective_scales.py) |
| [DirectionalDrop](all_bases/notes/comparison/DirectionalDrop.md) | A velocity difference on the entire real line with explicit constants for the first six iterates | [checks](all_bases/notes/comparison/verify_directional_drop.py) |
| [RelativeWidth](all_bases/notes/comparison/RelativeWidth.md) | The width after six rotations is at most $3/2048$ of a lower estimate for the gap between two limiting speeds | [checks](all_bases/notes/comparison/verify_relative_width.py) |
| [VelocityBounds](all_bases/notes/comparison/VelocityBounds.md) | Integer bounds on both signs and on velocity differences from the travel time across a whole strip | [certificate](all_bases/notes/comparison/verify_velocity_bounds.py) |
| [FrequencyWeights](all_bases/notes/comparison/FrequencyWeights.md) | Explicit interval and full-cycle errors for the first digit, using divisor weights | [checks](all_bases/notes/comparison/verify_frequency_weights.py) |
| [PeriodBarrier](all_bases/notes/comparison/PeriodBarrier.md) | A periodic solution gives both floor returns on the preceding digit scale and controls the signed launch after a high carry | [checks](all_bases/notes/rivers/verify_periodic_barrier.py) |
| [TriangularClock](all_bases/notes/comparison/TriangularClock.md) | Unwrap the first clock digit and use a triangular average to pay the two endpoints only once | [checks](all_bases/notes/comparison/verify_triangular_clock.py) |
| [IntegratedDrop](all_bases/notes/comparison/IntegratedDrop.md) | An integral of nearby velocities gains at each time seam, with a single bounded loss at the two ends | [checks](all_bases/notes/comparison/verify_integrated_drop.py) |
| [DescentGrid](all_bases/notes/comparison/DescentGrid.md) | Faster downward motion and stronger quantitative separation through four iterations | [rational checks](all_bases/notes/comparison/verify_descent_grid.py) |
| [FoldedWeights](all_bases/notes/comparison/FoldedWeights.md) | Using the shorter period of a Fourier frequency cancels its common-divisor loss in the time average | [checks](all_bases/notes/comparison/verify_folded_weights.py) |
| [CentralCosts](all_bases/notes/comparison/CentralCosts.md) | Sharper one-period descent and the velocity gap on the restricted cost interval needed at the last scale | [integer bounds](all_bases/notes/comparison/verify_central_costs.py) |
| [MovingFrequency](all_bases/notes/comparison/MovingFrequency.md) | A finite error $9000/\sqrt b$ for a reference with piecewise monotone derivative and a specified one-sided argument allowance | [checks](all_bases/notes/comparison/verify_moving_frequency.py) |
| [TransportCost](all_bases/notes/comparison/TransportCost.md) | Exact change of the effective cost, period bounds without a time cutoff, and integration across a zero interval | [algebra and bounds](all_bases/notes/comparison/verify_transport_cost.py) |
| [SlopeAverage](all_bases/notes/comparison/SlopeAverage.md) | Phase averages on arcs with fixed slope direction and a bound on the first fast coefficient | [checks](all_bases/notes/comparison/verify_slope_average.py) |
| [DigitProfile](all_bases/notes/comparison/DigitProfile.md) | Returns on a finite sum of fractional parts, endpoint minima, and a translation that retains the initial advance | [bounds](all_bases/notes/comparison/verify_digit_profile.py) |
| [ProfileTransfer](all_bases/notes/comparison/ProfileTransfer.md) | Simultaneous integer comparison for all retained digits with only one phase averaging error | [checks](all_bases/notes/comparison/verify_profile_transfer.py) |
| [TaperedAverage](all_bases/notes/comparison/TaperedAverage.md) | Tapering the phase increments and integrating the angular and spatial surpluses separately | [checks](all_bases/notes/comparison/verify_tapered_average.py) |
| [VariationAverage](all_bases/notes/comparison/VariationAverage.md) | One charge for the endpoints of a moving phase sum over an arbitrary number of clock periods | [bounds](all_bases/notes/comparison/verify_variation_average.py) |
| [SlidingAverage](all_bases/notes/comparison/SlidingAverage.md) | Centered full periods for the digit profile and a triangular average over a path in the fast comparison graph | [checks](all_bases/notes/rivers/verify_variation_comparison.py) |
| [ShiftedSeams](all_bases/notes/comparison/ShiftedSeams.md) | A translation in time that recovers a velocity drop near each clock boundary | [checks](all_bases/notes/rivers/verify_shifted_comparison.py) |
| [DoubleAverage](all_bases/notes/comparison/DoubleAverage.md) | Phase estimates with two short averages in the argument and a reciprocal derivative for directed motion | [bounds](all_bases/notes/comparison/verify_double_average.py) |
| [FrequencyGrid](all_bases/notes/comparison/FrequencyGrid.md) | Two uniform kernel bounds from real slope intervals and reduced prime factors | [interval sums](all_bases/notes/comparison/frequency_grid.c), [driver](all_bases/notes/comparison/verify_frequency_grid.py) |
| [CenteredAverage](all_bases/notes/comparison/CenteredAverage.md) | A shared centered reference for both signs, with an average over shifts of the clock | [checks](all_bases/notes/comparison/verify_centered_average.py) |
| [LayeredProfile](all_bases/notes/comparison/LayeredProfile.md) | A single comparison above the first rotation for four higher digits, including protection at launch | [checks](all_bases/notes/comparison/verify_layered_profile.py) |
| [CrossingTimes](all_bases/notes/comparison/CrossingTimes.md) | Last passage times at two resolutions give lower bounds on coefficients needed to cross successive cells | [integer bounds](all_bases/notes/comparison/verify_crossing_times.py) |
| [CrossingPotential](all_bases/notes/comparison/CrossingPotential.md) | A closed harmonic bound on consecutive crossings, including the cost of the initial height | [checks](all_bases/notes/comparison/verify_crossing_potential.py) |
| [ClockMatching](all_bases/notes/comparison/ClockMatching.md) | Align the input phases on two intervals and compare displacements even when the lengths differ | [checks](all_bases/notes/comparison/verify_clock_matching.py) |
| [DriftPenalty](all_bases/notes/comparison/DriftPenalty.md) | The tangent error in the fast graph absorbs large jumps of the moving translate | [checks](all_bases/notes/comparison/verify_drift_penalty.py) |
| [ReturnSeparation](all_bases/notes/comparison/ReturnSeparation.md) | Logarithmic comparisons of the inverse times bound the gap between the first two return costs | [checks](all_bases/notes/comparison/verify_return_separation.py) |
| [SeamVariation](all_bases/notes/comparison/SeamVariation.md) | Charge integer time seams once in the variation and clock-shift estimates | [checks](all_bases/notes/comparison/verify_seam_variation.py) |
| [ClippedFrequencies](all_bases/notes/comparison/ClippedFrequencies.md) | A flat interval in the multiplier removes part of the variation charge for $2^{26}\le b<2^{27}$ | [Python bounds](all_bases/notes/comparison/verify_clipped_frequencies.py) · [C sums](all_bases/notes/comparison/clipped_frequencies.c) |
| [BlockSpectrum](all_bases/notes/comparison/BlockSpectrum.md) | A squared norm on time residues and a second one on multiplicative cosets. The coefficient of $1/\sqrt b$ falls to $36$ at $b/\ell<2$ and $52.2$ at $2\le b/\ell\le3.01$ | [checks](all_bases/notes/comparison/verify_block_spectrum.py) |
| [RewardShift](all_bases/notes/comparison/RewardShift.md) | At speed $b$, subtract the accumulated reward before bounding the motion of the phase. A full period costs at most $J(\ell/(b-1))$ for this motion | [checks](all_bases/notes/comparison/verify_reward_shift.py) |
| [RoundedDescent](all_bases/notes/comparison/RoundedDescent.md) | First visits on a common mesh turn the descent charge $2620/B$ into $150/B$ by summation of the boundary errors | [checks](all_bases/notes/rivers/verify_aligned_entrance.py) |
| [RotationAreas](all_bases/notes/comparison/RotationAreas.md) | A primitive bound and the time to a downward crossing imply $d_2<.0225$ and $q_2-1>.0018$ | [checks](all_bases/notes/rivers/verify_three_digits.py) |
| [SpatialFeedback](all_bases/notes/comparison/SpatialFeedback.md) | An extra gain at integer heights bounds the accumulated error on an unshifted clock | [duration bounds](all_bases/notes/comparison/verify_jump_spectrum.py) |
| [JumpSpectrum](all_bases/notes/comparison/JumpSpectrum.md) | Integrate the time modes continuously and charge unit jumps by their two endpoint values for $3\le b/\ell<48$ | [integer grid](all_bases/notes/comparison/jump_spectrum.c) · [checks](all_bases/notes/comparison/verify_jump_spectrum.py) |
| [CosetEnergy](all_bases/notes/comparison/CosetEnergy.md) | For every fixed character of a multiplicative subgroup of size $\ell$, the first $N$ normalized additive coefficients have total squared modulus at most $Nm/\ell^2$. Includes derivative and angular estimates | [checks](all_bases/notes/comparison/verify_coset_energy.py) |
| [FirstDrop](all_bases/notes/comparison/FirstDrop.md) | The remainder after the first downward departure gives a one-third drop across a unit shift | [checks](all_bases/notes/rivers/verify_uniform_entrance.py) |
| [TwoExponents](all_bases/notes/comparison/TwoExponents.md) | Exponents 1 and $4/5$ in the integer jump estimate turn first width and binary word counts into fast coefficient bounds | [checks](all_bases/notes/rivers/verify_matched_range.py) |
| [CyclicPrefix](all_bases/notes/comparison/CyclicPrefix.md) | Erasing bits outside an upper interval gives an unclipped width bound on the integer jump minimum | [checks](all_bases/notes/comparison/verify_cyclic_prefix.py) |
| **[RunSpacing](all_bases/notes/comparison/RunSpacing.md)** | At $2^{18}\le b<2^{23}$ every cycle with $b/\ell\ge1536$ passes the period test. At $b\ge2^{22}$ the ratio 1500 suffices | [endpoint inequalities](all_bases/notes/comparison/verify_run_spacing.py) |
| [InverseSeams](all_bases/notes/comparison/InverseSeams.md) | The first rotation descends at speed at most $1/2$ through its entire width. Three cells bound the fourth width jointly with the lower endpoint | [checks](all_bases/notes/comparison/verify_inverse_seams.py) |
| [ReflectedWindows](all_bases/notes/comparison/ReflectedWindows.md) | Symmetric windows with exact endpoint multiplicities halve the leading block cost for a moving argument | [checks](all_bases/notes/comparison/verify_reflected_windows.py) |
| [PrimitiveSpectrum](all_bases/notes/comparison/PrimitiveSpectrum.md) | Full-denominator cycles with $1\le b/\ell<40$ using the coherent grid and a smaller mean-square derivative bound | [checks](all_bases/notes/comparison/verify_primitive_spectrum.py) |
| [JoinedWindows](all_bases/notes/comparison/JoinedWindows.md) | Combining the truncated ends of a reward path bounds the loss at speed $b$ by $.0244$ on $[2^{23},3\cdot2^{22})$ | [checks](all_bases/notes/comparison/verify_joined_windows.py) |
| [WeightedBand](all_bases/notes/comparison/WeightedBand.md) | Two one-sided degree-119 polynomials and a weighted Bessel inequality for the longest periods | [checks](all_bases/notes/comparison/verify_weighted_band.py) |
| [PhaseEnergy](all_bases/notes/comparison/PhaseEnergy.md) | One squared norm over signed doubling orbits at each time frequency, with bounds on the full mean and temporal tails | [checks](all_bases/notes/comparison/verify_phase_energy.py) |
| [PhaseGrid](all_bases/notes/comparison/PhaseGrid.md) | Finite coefficient estimates for 995,957 bases using the projected periods and signed orbits | [C calculation](all_bases/notes/comparison/phase_energy.c), [intervals](all_bases/notes/comparison/verify_phase_energy.py) |
| [CyclicBlocks](all_bases/notes/comparison/CyclicBlocks.md) | A periodic partition controls the displacement and the first fast coefficient. Neighboring blocks constrain the location of the extreme errors | [proof checks](all_bases/notes/comparison/verify_phase_blocks.py) |
| [BlockGrid](all_bases/notes/comparison/BlockGrid.md) | Finite calculation for the new interval from $2^{22}$, including a smaller real Fourier bound on symmetric orbits | [orbit identifiers](all_bases/notes/comparison/phase_orbits.h), [blocks](all_bases/notes/comparison/phase_blocks.c), [paths](all_bases/notes/comparison/phase_paths.c), [full means](all_bases/notes/comparison/phase_means.c), [driver](all_bases/notes/comparison/verify_phase_blocks.py) |
| [PathBounds](all_bases/notes/comparison/PathBounds.md) | One Lipschitz estimate controls the velocity comparison and the reward on arbitrary signed jumps | [bounds](all_bases/notes/rivers/verify_three_levels.py) |
| [PrimitiveAverage](all_bases/notes/comparison/PrimitiveAverage.md) | A periodic primitive with root mean square at most $1/\sqrt{12b}$ controls every Lipschitz path | — |
| [PrimitiveReward](all_bases/notes/comparison/PrimitiveReward.md) | The convex jump penalty bounds the cost of moving a translate by the mean square of a primitive derivative | [bounds](all_bases/notes/comparison/verify_discounted_motion.py) |
| [DiscountedMotion](all_bases/notes/comparison/DiscountedMotion.md) | A correction determined by the future phase error and its application without a frequency partition | [bounds](all_bases/notes/comparison/verify_discounted_motion.py) |
| [PoissonEnvelope](all_bases/notes/comparison/PoissonEnvelope.md) | A maximum of sums of Poisson densities is controlled at the largest slope by subharmonicity and scaling | — |
| **[DivisorEnvelope](all_bases/notes/comparison/DivisorEnvelope.md)** | Replacing the denominator by the maximum over all odd divisors requires two fixed rational integrals | [bounds](all_bases/notes/comparison/verify_divisor_envelope.py) |
| **[OrbitAverages](all_bases/notes/comparison/OrbitAverages.md)** | Sharing Fourier energy across doubling orbits replaces 61.62 percent of the first phase visits on long cycles in the interval from $2^{22}$ to $2^{23}$ | [bounds](all_bases/notes/comparison/verify_poisson_bound.py), [integral](all_bases/notes/comparison/poisson_bound.h) |
| [OneMeshAverage](all_bases/notes/comparison/OneMeshAverage.md) | Moving the majorant and minorant one mesh interval gives a uniform estimate on the mean error | — |
| **[BandScan](all_bases/notes/comparison/BandScan.md)** | Combined calculation from $2^{18}$ through $2^{27}-1$. Above the first four intervals only full denominators with $b<2^{23}$ and $b/\ell<40$ need individual comparisons | [driver](all_bases/notes/comparison/verify_interval_band.py), [tests](all_bases/notes/comparison/band_bound.h), [mean](all_bases/notes/comparison/mean_bound.h), [scan](all_bases/notes/comparison/ordered_scan.c) |
| **[JointBand](all_bases/notes/comparison/JointBand.md)** | From $2^{22}$ no phase list is generated. The last 78,395 full denominators use 45 common frequency comparisons | [driver](all_bases/notes/comparison/verify_joint_band.py), [integer kernels on the selected pairs](all_bases/notes/comparison/joint_band.c) |
| [OrderedGrid](all_bases/notes/comparison/OrderedGrid.md) | Least radix per denominator, simultaneous coverage of reflected cycles and repeated periods | [products](all_bases/notes/comparison/orbit_products.h), [primary](all_bases/notes/comparison/ordered_scan.c), [relative](all_bases/notes/comparison/relative_paths.c), [driver](all_bases/notes/comparison/verify_ordered_scan.py) |
| [DirectionalGrid](all_bases/notes/comparison/DirectionalGrid.md) | Separate upper and lower bounds, a moment formula for the remaining words and their coefficient tests | [moving bounds](all_bases/notes/comparison/directed_paths.h), [first scan](all_bases/notes/comparison/shorter_scan.c), [word test](all_bases/notes/rivers/phase_moment.c), [driver](all_bases/notes/comparison/verify_shorter_scan.py) |
| [CoherentSpectrum](all_bases/notes/comparison/CoherentSpectrum.md) | Combine the oscillatory term with the derivative of a complex multiplier before taking absolute values | [grid proof](all_bases/notes/comparison/CoherentGrid.md) · [integer sum](all_bases/notes/comparison/coherent_spectrum.c) · [checks](all_bases/notes/comparison/verify_coherent_spectrum.py) |
| [LatticeJump](all_bases/notes/comparison/LatticeJump.md) | Retain the integer jump at a variable exponential weight to bound the first speed-$b$ coefficient | [checks](all_bases/notes/rivers/verify_short_period_band.py) |
| [DiscreteReturn](all_bases/notes/comparison/DiscreteReturn.md) | A return through $b^2$ individual clocks for each rotation and bounds on its height from ascent and descent | [checks](all_bases/notes/rivers/verify_short_period_band.py) |
| [CriticalWindow](all_bases/notes/comparison/CriticalWindow.md) | Exact phase test in the transition interval | — |
| [ThresholdBand](all_bases/notes/comparison/ThresholdBand.md) | A positive-width interval of bounded growth below the two-digit threshold | — |
| [ThresholdReturn](all_bases/notes/comparison/ThresholdReturn.md) | A return after the first high digit | — |
| [OrderTwoThreshold](all_bases/notes/comparison/OrderTwoThreshold.md) | The exact two-digit transition for the cycle of length two | — |
| [OrderTwoReturn](all_bases/notes/comparison/OrderTwoReturn.md) | Return for an entire family of nonzero cycles | — |
| [OrderTwoCoefficients](all_bases/notes/comparison/OrderTwoCoefficients.md) | How far the two-residue comparison persists when the coefficient changes | — |
| [OrderThreeThreshold](all_bases/notes/comparison/OrderThreeThreshold.md) | A period-three phase separation in infinitely many radices | — |
| [FourCycleFamilies](all_bases/notes/comparison/FourCycleFamilies.md) | Return through every power for four nonzero doubling cycles | — |
| [ShortCycles](all_bases/notes/comparison/ShortCycles.md) | Return through every power for all periods up to six | — |
| [TypicalCycles](all_bases/notes/comparison/TypicalCycles.md) | A density-one theorem for the comparison on nonzero phases | — |
| [TypicalBound](all_bases/notes/comparison/TypicalBound.md) | The bounded side for almost all phases | — |
| [SparseCycles](all_bases/notes/comparison/SparseCycles.md) | Two cycles with the same period and denominator can require different arguments | — |

## Base six

### Hand proof and signed recurrence

| Note | Subject | Checks and code |
|---|---|---|
| [SixMeeting](base06/notes/SixMeeting.md) | The two nonzero representatives meet in base six | — |
| [SixReduction](base06/notes/SixReduction.md) | Four nonzero residues on two clocks in base six | — |
| [SixForward](base06/notes/SixForward.md) | The two kinds of forward comparison in base six | — |
| [SixExit](base06/notes/SixExit.md) | Base six: two upper exits from one comparison | — |
| [SixFirstExit](base06/notes/SixFirstExit.md) | Exact first exit at coefficient four in base six | — |
| [SixDoubleExit](base06/notes/SixDoubleExit.md) | Coefficient three in the other two comparison phases | — |
| [SixShiftExit](base06/notes/SixShiftExit.md) | A second coefficient-two exit in base six | — |
| [SixTwoThirds](base06/notes/SixTwoThirds.md) | Crossing from two thirds of a block in base six | — |
| [SixWindows](base06/notes/SixWindows.md) | Three exclusions from a single base-six calculation | [verify_six_windows](base06/notes/verify_six_windows.py) |
| [SixFast](base06/notes/SixFast.md) | A speed-six lower estimate in base six | — |
| [SixCarry](base06/notes/SixCarry.md) | A movable carry for the two remaining rivers in base six | — |
| [SixIntervals](base06/notes/SixIntervals.md) | Intervals of exponents with identical signed outputs in base six | — |
| [SixLaunch](base06/notes/SixLaunch.md) | Prescribing the two next trajectories in base six | — |
| [SixHalf](base06/notes/SixHalf.md) | A coefficient-three lower bound from two simultaneous inductions | — |
| [SixLevels](base06/notes/SixLevels.md) | Retaining levels between the base-six comparisons | — |
| [SixTail](base06/notes/SixTail.md) | Iterating the last signed descent in base six | — |
| [SixGap](base06/notes/SixGap.md) | A fixed upper bound for a long lag in base six | — |
| [SixSigned](base06/notes/SixSigned.md) | At most two nonzero classes in base six | — |

### Base six in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanSixExit](base06/notes/LeanSixExit.md) | A common aligned exit theorem in base six | [verify_six_aligned](base06/notes/verify_six_aligned.py) |
| [LeanSixReduction](base06/notes/LeanSixReduction.md) | Reducing the nonzero base-six cycle to two residues | [verify_six_forward](base06/notes/verify_six_forward.py) |
| [LeanSixLaunch](base06/notes/LeanSixLaunch.md) | The first base-six crossing and the launch of two trajectories | [verify_six_fast](base06/notes/verify_six_fast.py) |
| [LeanSixCells](base06/notes/LeanSixCells.md) | Finite clock budgets for two base-six phases | [verify_six_cells](base06/notes/verify_six_cells.py) |
| [LeanSixOne](base06/notes/LeanSixOne.md) | The coefficient-three window for phase one | [verify_six_one](base06/notes/verify_six_one.py) |
| [LeanSixGrid](base06/notes/LeanSixGrid.md) | The third base-six window in eight steps | [verify_six_grid](base06/notes/verify_six_grid.py) |
| [LeanSixHalf](base06/notes/LeanSixHalf.md) | Second passage on the base-six branch from 9 | [verify_six_half](base06/notes/verify_six_half.py) |
| [LeanSixRows](base06/notes/LeanSixRows.md) | From the two base-six branches to one signed recurrence | [verify_six_rows](base06/notes/verify_six_rows.py) |
| [LeanSixComplete](base06/notes/LeanSixComplete.md) | The base-six digital rivers | [verify_six_signed](base06/notes/verify_six_signed.py) |

## Base seven

### Hand proof and independent routes

| Note | Subject | Checks and code |
|---|---|---|
| [SevenMeeting](base07/notes/SevenMeeting.md) | A four-block meeting argument in base seven | — |
| [SevenHand](base07/notes/SevenHand.md) | A hand proof of the three-class bound in base seven | — |
| [SevenEarly](base07/notes/SevenEarly.md) | Early passage from the larger inputs in base seven | — |
| [SevenWindow](base07/notes/SevenWindow.md) | A delayed passage at coefficient three in base seven | [verify_seven_window](base07/notes/verify_seven_window.py) |
| [SevenTerminal](base07/notes/SevenTerminal.md) | A single large carry joins both phases on a growing interval in base seven | — |
| [SevenCheckpoints](base07/notes/SevenCheckpoints.md) | Two lower estimates for the clock in base seven | — |
| [SevenExit](base07/notes/SevenExit.md) | Exact first passage at coefficient one in base seven | — |
| [SevenLate](base07/notes/SevenLate.md) | Entry by one forty-ninth of the clock at coefficient two | — |
| [SevenPenultimate](base07/notes/SevenPenultimate.md) | Feeding the terminal carry from the preceding block in base seven | — |
| [SevenDelay](base07/notes/SevenDelay.md) | A delayed comparison in base seven | — |
| [SevenCost](base07/notes/SevenCost.md) | Alternating crossing weights in base seven | — |
| [SevenSpeed](base07/notes/SevenSpeed.md) | A unit speed bound one coefficient above the threshold in base seven | — |
| [SevenSeparation](base07/notes/SevenSeparation.md) | Linear separation from a gap of two in base seven | — |
| [SevenFirstMeeting](base07/notes/SevenFirstMeeting.md) | A prescribed first meeting of two phases in base seven | — |
| [SevenLaunch](base07/notes/SevenLaunch.md) | A delayed row repetition from small positive offsets in base seven | — |

### Base seven in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanSevenExit](base07/notes/LeanSevenExit.md) | First passage in the base-seven comparison | [verify_seven_cells](base07/notes/verify_seven_cells.py) · [verify_seven_exit](base07/notes/verify_seven_exit.py) |
| [LeanSevenWindow](base07/notes/LeanSevenWindow.md) | Delayed passage at coefficient three in base seven | [verify_seven_grid](base07/notes/verify_seven_grid.py) |
| [LeanSevenTerminal](base07/notes/LeanSevenTerminal.md) | The terminal carry in base seven | [verify_seven_transfers](base07/notes/verify_seven_transfers.py) |
| [LeanSevenComplete](base07/notes/LeanSevenComplete.md) | The two base-seven rivers | — |

## Base eight

### Hand proof for the two nonzero cycles

| Note | Subject | Checks and code |
|---|---|---|
| [EightMeeting](base08/notes/EightMeeting.md) | Meeting classes in base eight | — |
| [EightTerminal](base08/notes/EightTerminal.md) | Joining three phases at a single carry in base eight | [verify_eight_terminal](base08/notes/verify_eight_terminal.py) |
| [EightExit](base08/notes/EightExit.md) | First passage and growing intervals in base eight | [verify_eight_exit](base08/notes/verify_eight_exit.py) |
| [EightGate](base08/notes/EightGate.md) | One more block for both octal cycles | [verify_eight_gate](base08/notes/verify_eight_gate.py) |
| [EightCycle](base08/notes/EightCycle.md) | The octal cycle 3, 6, 5 | — |
| [EightEarly](base08/notes/EightEarly.md) | Early passage on the octal comparison cycle 1, 2, 4 | [verify_eight_early](base08/notes/verify_eight_early.py) |
| [EightWindow](base08/notes/EightWindow.md) | The octal delay window for coefficients two and three | [verify_eight_window](base08/notes/verify_eight_window.py) |
| [EightFourth](base08/notes/EightFourth.md) | The coefficient-four block for the physical octal label 1, 2, 4 | [verify_eight_fourth](base08/notes/verify_eight_fourth.py) |
| [EightFifth](base08/notes/EightFifth.md) | Two sufficient ranges at clock 2Q in the fifth octal block | [verify_eight_fifth](base08/notes/verify_eight_fifth.py) |
| [EightTiming](base08/notes/EightTiming.md) | Two necessary repetition times in the remaining octal band | — |
| [EightLag](base08/notes/EightLag.md) | A finite lag bound for the octal speed-eight comparison | [verify_eight_lag](base08/notes/verify_eight_lag.py) |

### Passage and delay in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanOctal](base08/notes/LeanOctal.md) | Lean proof of the two octal terminal mergers | — |
| [LeanWindow](base08/notes/LeanWindow.md) | The final 8192 rows in base eight | [verify_octal_window](base08/notes/verify_octal_window.py) |
| [LeanAscent](base08/notes/LeanAscent.md) | Aligned exits in base eight with a 64-step local test | — |
| [LeanWait](base08/notes/LeanWait.md) | The nine-step wait and retention in base eight | [verify_octal_upper_pilot](base08/notes/verify_octal_upper_pilot.py) |
| [LeanUpper](base08/notes/LeanUpper.md) | Upper bounds from a single delay inequality | — |
| [LeanDelay](base08/notes/LeanDelay.md) | An integer potential for the octal delay | [verify_octal_cost_seed](base08/notes/verify_octal_cost_seed.py) |
| [LeanGate](base08/notes/LeanGate.md) | Late repeats and the octal penultimate block | — |
| [LeanSpeed](base08/notes/LeanSpeed.md) | The speed-eight comparison and the first early repeat | — |
| [LeanRestart](base08/notes/LeanRestart.md) | A restart from the first sixty-fourth of an octal word | [verify_octal_restart](base08/notes/verify_octal_restart.py) |
| [LeanCell](base08/notes/LeanCell.md) | The octal gate delay by a finite cell calculation | [verify_octal_gate_cell](base08/notes/verify_octal_gate_cell.py) |
| [LeanQuiet](base08/notes/LeanQuiet.md) | A common interval of forbidden repeats in the second octal block | — |
| [LeanGrid](base08/notes/LeanGrid.md) | Finite time bounds for the second octal block | [verify_octal_grid](base08/notes/verify_octal_grid.py) |
| [LeanFourth](base08/notes/LeanFourth.md) | A sufficient repeat before the middle window | — |
| [LeanSides](base08/notes/LeanSides.md) | Two local conditions on each octal label | — |

### Completing the two cycles in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanQuartic](base08/notes/LeanQuartic.md) | The coefficient-four delay and the small input at coefficient five | [verify_octal_quartic](base08/notes/verify_octal_quartic.py) |
| [LeanHigh](base08/notes/LeanHigh.md) | The large fifth-block input in base eight | — |
| [LeanTiming](base08/notes/LeanTiming.md) | From the gap at twice the first eighth to a single lag estimate | — |
| [LeanLag](base08/notes/LeanLag.md) | The octal cycle (1,2,4) is a single meeting class | [verify_lag_base](base08/notes/verify_lag_base.py) · [verify_lag_routes](base08/notes/verify_lag_routes.py) |
| [LeanSplit](base08/notes/LeanSplit.md) | The octal split at the first eighth | [verify_third_base](base08/notes/verify_third_base.py) |
| [LeanCubic](base08/notes/LeanCubic.md) | Meeting classes in base eight | [verify_cubic](base08/notes/verify_cubic.py) |

## Bases four, six, seven and eight

Note 04, [DigitalRiversInBasesFourSixSevenEight](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) ([TeX](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex)), writes out the proofs for these four bases in one manuscript ([doi:10.5281/zenodo.25530759](https://doi.org/10.5281/zenodo.25530759)). The common tools (tracks, reverse comparisons, calm words, an aligned lower bound with return data, cell prices and signed rows) are stated once for a general base; the base sections follow the Lean routes. Its Section 8 is the base-four manuscript. [checks/verify.py](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/checks/verify.py) runs the generic checks and every note script it cites.

## Base ten

The manuscript [BaseTen](base10/papers/BaseTen.pdf) ([TeX](base10/papers/BaseTen.tex)) writes out the complete proof along the route of the Lean formalization. All of its finite inputs are recomputed by [verify.py](base10/papers/verify.py).

### Hand proof for all three cycles

| Note | Subject | Checks and code |
|---|---|---|
| [DecimalMeeting](base10/notes/DecimalMeeting.md) | The three decimal digital rivers | — |
| [DecimalThree](base10/notes/DecimalThree.md) | One decimal river for the residues 3 and 6 | — |
| [DecimalReduction](base10/notes/DecimalReduction.md) | Putting the decimal residues 3 and 6 on the same clock | — |
| [DecimalDiagonal](base10/notes/DecimalDiagonal.md) | Decimal return with coefficient one | — |
| [DecimalForward](base10/notes/DecimalForward.md) | A forward bound for the decimal phase of 3 | — |
| [DecimalExit](base10/notes/DecimalExit.md) | A decimal exit theorem in the cycle of 3 and 6 | — |
| [DecimalLag](base10/notes/DecimalLag.md) | How much lag is forced at a power of ten? | — |
| [DecimalGap](base10/notes/DecimalGap.md) | A larger fixed pivot on the decimal lagging clock | — |
| [DecimalSeed](base10/notes/DecimalSeed.md) | Two starting scales for the decimal cycle of 3 and 6 | — |
| [DecimalTerminal](base10/notes/DecimalTerminal.md) | Aligning all six decimal unit phases at a carry | [verify_decimal_terminal](base10/notes/verify_decimal_terminal.py) |
| [DecimalPassage](base10/notes/DecimalPassage.md) | Exact first passage for the decimal unit cycle | [verify_decimal_passage](base10/notes/verify_decimal_passage.py) |
| [DecimalEarly](base10/notes/DecimalEarly.md) | Early passage at coefficient five in decimal | [verify_decimal_early](base10/notes/verify_decimal_early.py) |
| [DecimalSpeed](base10/notes/DecimalSpeed.md) | A unit upper speed and a delay at coefficient five in decimal | [verify_decimal_speed](base10/notes/verify_decimal_speed.py) |
| [DecimalWindow](base10/notes/DecimalWindow.md) | Two upper speeds for the decimal unit comparison | [verify_decimal_window](base10/notes/verify_decimal_window.py) |
| [DecimalGate](base10/notes/DecimalGate.md) | Feeding the six decimal first passages | [verify_decimal_gate](base10/notes/verify_decimal_gate.py) |

### Unit and stride estimates

| Note | Subject | Checks and code |
|---|---|---|
| [UnitForward](base10/notes/UnitForward.md) | Increasing decimal clocks for the six units modulo 9 | — |
| [UnitExit](base10/notes/UnitExit.md) | Decimal units at coefficient two | — |
| [StrideForward](base10/notes/StrideForward.md) | Bounds for the even decimal clock | — |
| [StrideExit](base10/notes/StrideExit.md) | A decimal clock advancing by two | — |
| [StrideThree](base10/notes/StrideThree.md) | The preceding decimal interval on the even clock | — |

### Base ten in Lean

| Note | Subject | Checks and code |
|---|---|---|
| [LeanDecimalTerminal](base10/notes/LeanDecimalTerminal.md) | A direct terminal merger for all six decimal units | [verify_decimal_borrows](base10/notes/verify_decimal_borrows.py) |
| [LeanDecimalAscent](base10/notes/LeanDecimalAscent.md) | An aligned lower bound for decimal unit paths | [verify_decimal_ascent](base10/notes/verify_decimal_ascent.py) |
| [LeanDecimalBands](base10/notes/LeanDecimalBands.md) | Arbitrarily long intervals of decimal unit starts with a common visit | [verify_decimal_cells](base10/notes/verify_decimal_cells.py) |
| [LeanDecimalGate](base10/notes/LeanDecimalGate.md) | A decimal interval bound from the last two blocks | [verify_decimal_restart](base10/notes/verify_decimal_restart.py) |
| [LeanDecimalFour](base10/notes/LeanDecimalFour.md) | Three decimal transfers and an eleven-step comparison | [verify_decimal_four](base10/notes/verify_decimal_four.py) |
| [LeanDecimalFive](base10/notes/LeanDecimalFive.md) | A finite-scale delay for decimal coefficient five | [verify_decimal_words](base10/notes/verify_decimal_words.py) |
| [LeanDecimalUnits](base10/notes/LeanDecimalUnits.md) | Global meeting of the six decimal unit residues | [verify_decimal_units](base10/notes/verify_decimal_units.py) |
| [LeanDecimalPairExit](base10/notes/LeanDecimalPairExit.md) | One aligned exit theorem for decimal phases 3 and 6 | [verify_decimal_pair_exit](base10/notes/verify_decimal_pair_exit.py) |
| [LeanDecimalPairUpper](base10/notes/LeanDecimalPairUpper.md) | A forbidden interval in the first decimal sorting block | [verify_decimal_pair_upper](base10/notes/verify_decimal_pair_upper.py) |
| [LeanDecimalPairSort](base10/notes/LeanDecimalPairSort.md) | Aligning the decimal residues 3 and 6 in physical coordinates | — |
| [LeanDecimalFirstSeed](base10/notes/LeanDecimalFirstSeed.md) | The first signed decimal seed and two reverse estimates | [verify_decimal_first_seed](base10/notes/verify_decimal_first_seed.py) |
| [LeanDecimalComplete](base10/notes/LeanDecimalComplete.md) | The decimal digital river theorem | [verify_decimal_fixed_gap](base10/notes/verify_decimal_fixed_gap.py) |
