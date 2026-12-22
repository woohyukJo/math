# Digital rivers with more than one doubling cycle

Write $s_b$ for the base-$b$ digit sum, $T_e(x)=x+s_b(x)+e$, $e\ge0$, and restrict starts to $x\ge0$, $x+e>0$. Let $R_b(e)$ count meeting classes, with independent iteration counts allowed. Write $b-1=2^\alpha m$, $m$ odd. The **label** of a start is the orbit of $x+e$ under doubling modulo $m$. One label may have several phases, the individual residues of its cycle.

The goal is one meeting class per label. The obstruction follows from $T_e(x)+e\equiv2(x+e)\pmod{b-1}$. The [zero label](../zero_cycle/AlignedZero.md) is settled in every base. This directory studies the other labels.

## Lean proof of the octal classification

The [meeting criterion](base08/LeanCubic.md) and [final Lean statements](../classification/lean/Classification/OctalComplete.lean) cover all permitted starts and every fixed drift. The [project guide](../classification/lean/HANDOFF.md) gives the build and audit commands.

| Part of the proof | Reading order |
|---|---|
| Reduction and terminal mergers | [Four blocks](all_bases/common/LeanBlocks.md) · [Signed clock](all_bases/common/LeanClock.md) · [Terminal positions](base08/LeanOctal.md) · [Final 8192 rows](base08/LeanWindow.md) |
| Reaching the last rows | [Local ascent](base08/LeanAscent.md) · [Waiting at carries](base08/LeanWait.md) · [Upper comparison](base08/LeanUpper.md) · [Integer delay potentials](base08/LeanDelay.md) |
| Three preceding blocks | [Late repeats](base08/LeanGate.md) · [Speed eight](base08/LeanSpeed.md) · [Restart](base08/LeanRestart.md) · [Cell prices](base08/LeanCell.md) · [Forbidden interval](base08/LeanQuiet.md) |
| Shared estimates and the two labels | [Grid bounds](base08/LeanGrid.md) · [Repeat timing](base08/LeanFourth.md) · [Sufficient conditions](base08/LeanSides.md) |
| Physical cycle $(1,2,4)$ | [Coefficient four](base08/LeanQuartic.md) · [Large input](base08/LeanHigh.md) · [Forced repeat](base08/LeanTiming.md) · [Lag and conclusion](base08/LeanLag.md) |
| Physical cycle $(3,6,5)$ | [Split at the first eighth](base08/LeanSplit.md) · [Coefficient three and conclusion](base08/LeanCubic.md) |

The intermediate notes describe the hypotheses at each stage of the reduction. The final theorems discharge them.

## Decimal formalization

[LeanDecimalTerminal](base10/LeanDecimalTerminal.md) proves a common visit for all unit starts in selected intervals of length 370, for every fixed drift. Three borrows give a direct merger of the six terminal signatures.

[LeanDecimalAscent](base10/LeanDecimalAscent.md) proves the aligned lower bound and the deficit estimate at the start of the last 10000 clocks.

[LeanDecimalBands](base10/LeanDecimalBands.md) proves a common visit for all decimal units on selected intervals of arbitrary length. This stage treats the last transfer.

[LeanDecimalGate](base10/LeanDecimalGate.md) proves both final transfers and gives selected intervals of width at least nine tenths of the digit length of their right endpoints. All unit starts in such an interval share a common visit.

[LeanDecimalFour](base10/LeanDecimalFour.md) proves the final three transfers and raises the width bound to 3.6 times the digit length. This reduction uses the coefficient-five repeat exclusion and the separate meeting theorem for residues 3 and 6.

[LeanDecimalFive](base10/LeanDecimalFive.md) proves the coefficient-five delay with three finite grids. A single state of height at most 1.061Q between clocks Q inclusive and 3Q exclusive suffices for the unit argument.

[LeanDecimalUnits](base10/LeanDecimalUnits.md) proves the global meeting criterion for every shifted unit. The formal decimal classification now requires only the meeting theorem for residues 3 and 6.

[LeanDecimalPairExit](base10/LeanDecimalPairExit.md) proves both aligned lower comparisons needed for residues 3 and 6. The comparison targets may be arbitrary positive multiples of 100.

[LeanDecimalPairUpper](base10/LeanDecimalPairUpper.md) proves upper bounds, the lag estimate and a forbidden interval in the first sorting block of the decimal two-cycle.

[LeanDecimalPairSort](base10/LeanDecimalPairSort.md) aligns both phases at the same descending clock. This reduces the decimal criterion to cofinal signed synchronization.

[LeanDecimalFirstSeed](base10/LeanDecimalFirstSeed.md) proves signed synchronization at parameter 9998 and the reverse bounds for the larger scales.

[LeanDecimalComplete](base10/LeanDecimalComplete.md) completes the signed induction and the decimal classification. For every fixed drift, the meeting classes are exactly the three gcd values with nine.

## Base six formalization

[LeanSixExit](base06/LeanSixExit.md) proves a common aligned exit theorem for four comparison modes. It gives a lower bound on the height attained by each target clock.

[LeanSixReduction](base06/LeanSixReduction.md) gives the upper bounds and a common carry reducing all nonzero starts in a bounded range to offsets of shifted residue 1 or 4.

[LeanSixLaunch](base06/LeanSixLaunch.md) proves a speed-six bound and the exact first passage. The remaining condition is the meeting of the two trajectories.

[LeanSixCells](base06/LeanSixCells.md) gives the clock budget for the first passage and finite-horizon upper bounds at coefficients one and two. The [integer reconstruction](base06/verify_six_cells.py) reproduces all three packed tables.

[LeanSixOne](base06/LeanSixOne.md) establishes the second exclusion for exact phase-one paths. The [reconstruction](base06/verify_six_one.py) checks the schedule using forward clock digits.

[LeanSixGrid](base06/LeanSixGrid.md) combines the three exclusions and proves the third one by eight weighted comparisons and digit bounds. Use the [grid verifier](base06/verify_six_grid.py) to reproduce the inequalities.

[LeanSixHalf](base06/LeanSixHalf.md) proves three lower bounds and locates the second reset from 9. The [independent checks](base06/verify_six_half.py) cover base cases, recovery, lagging states and level transitions.

[LeanSixRows](base06/LeanSixRows.md) follows the two orbits into the last row. [Phase-one synchronization](base06/LeanSixComplete.md) completes the proof. [Small examples](base06/verify_six_rows.py) illustrate the clock convention.

[LeanSixComplete](base06/LeanSixComplete.md) proves the base-six theorem. It gives the signed induction, [independent integer checks](base06/verify_six_signed.py) and a guide to the Lean modules.

[LeanSevenExit](base07/LeanSevenExit.md) proves the exact first crossings at coefficient one. The [cell calculation](base07/verify_seven_cells.py) and [local checks](base07/verify_seven_exit.py) can be rerun independently.

[LeanSevenWindow](base07/LeanSevenWindow.md) excludes early passage for small coefficient-three inputs. The [independent check](base07/verify_seven_grid.py) uses integer sums for all 66 comparisons.

[LeanSevenTerminal](base07/LeanSevenTerminal.md) constructs the last carry and proves the early and late passage bounds. [Independent checks](base07/verify_seven_transfers.py) include the endpoint arithmetic.

[LeanSevenComplete](base07/LeanSevenComplete.md) proves all three transfers and the base-seven criterion. [ThroughTen](../classification/lean/Classification/ThroughTen.lean) combines the exact results for bases 2 through 10.

## Arbitrary bases, without local test hypotheses

[ReturnWindows](all_bases/rivers/ReturnWindows.md) strengthens the sufficient density threshold to $4/(b-1)$ by counting changes along a closed list in one phase. [CutColors](all_bases/rivers/CutColors.md) shows that almost every trimmed one-step interval represents every earlier class under the stated location bound. It gives a sufficient test at the single moving drift $d=h$. See the [return](all_bases/rivers/verify_return_windows.py) and [cut](all_bases/rivers/verify_cut_colors.py) examples.

[ExitCertificate](all_bases/rivers/ExitCertificate.md) transfers a finite exit computation to an explicit finite range of starts for every smaller drift. The [bottom-up computation](all_bases/rivers/verify_exit_ranks.py) and [independent recursion](all_bases/rivers/exit_oracle.py) agree on the common finite test across bases 2 through 64 at $d=256$. [ExitTimeScale](all_bases/rivers/ExitTimeScale.md) and [FastScale](all_bases/rivers/FastScale.md) give lower bounds on the time required to merge a full set of entries and necessary arithmetic conditions at the fastest scale. [Integer checks](all_bases/rivers/verify_exit_estimates.py) cover prefix bounds, clock differences and conditional digit grids. No asymptotic success of the test is claimed.

[NeighborThreshold](all_bases/rivers/NeighborThreshold.md) bounds the density of permanently separated neighbors from below in terms of the number of excess classes. [UniformWindows](all_bases/rivers/UniformWindows.md) proves the local coalescence estimate on every interval, uniformly in the drift, and saves a further factor in the class count. [Integer checks](all_bases/rivers/verify_uniform_windows.py) illustrate its two switches.

[FrequentIntervals](all_bases/rivers/FrequentIntervals.md) gives two estimates for simultaneous meetings after perturbations at one fixed drift. Its constructive input is [SimultaneousIntervals](all_bases/rivers/SimultaneousIntervals.md), which selects one drift for several sets at arbitrary locations under a digit-length bound. [ClusterSwitches](all_bases/rivers/ClusterSwitches.md) supplies its adjustable digit sums. The finite examples cover [one pattern](all_bases/rivers/verify_unit_switches.py), [several patterns](all_bases/rivers/verify_cluster_switches.py), [grouped folds](all_bases/rivers/verify_group_folds.py) and [perturbed trajectories](all_bases/rivers/verify_simultaneous.py).

[TowerPartitions](all_bases/rivers/TowerPartitions.md) keeps the same input partitions through a tower of increasing domains and derives a permutation rule for adding digits. [Small models](all_bases/rivers/verify_tower.py) check changes of domain and prefix identities.

[DigitSteering](all_bases/rivers/DigitSteering.md) prescribes finitely many low residues by varying one drift. For every pair of equal phases in a common transversal it gives a logarithmic lower bound on the gap of their first images, regardless of input size. [ShiftedWindows](all_bases/rivers/ShiftedWindows.md) gives a quantitative estimate with a growing time horizon and a size hypothesis. See the [steering examples](all_bases/rivers/verify_steering.py) and [digit switches](all_bases/rivers/verify_shifted_windows.py).

[CommonTransversals](all_bases/rivers/CommonTransversals.md) extracts a whole rectangle of exit maps with common rank. Each output set must meet each compatible input partition exactly once per part. [Finite checks](all_bases/rivers/verify_transversals.py) test the map identities.

[SparseClocks](all_bases/rivers/SparseClocks.md) strengthens the earlier class count. For $H_X=1+\log(2+e+\log_b^*X)$ it gives $R_b(e;X)\ll_b H_X^{57(b-1)}\log(2+H_X)$. [ExplicitCeilings](all_bases/rivers/ExplicitCeilings.md) supplies the constants. [CommonPair](all_bases/rivers/CommonPair.md) shows that a counterexample would supply the same two separated inputs for an entire progression of drifts at each large scale, up to an explicit finite time.

[FastMeetings](all_bases/rivers/FastMeetings.md) counts short meetings with a fixed positive time difference. [PrescribedLag](all_bases/rivers/PrescribedLag.md) constructs intervals on opposite sides of a carry with a prescribed difference in the numbers of steps. [Integer checks](all_bases/rivers/verify_sparse_clocks.py) cover the clock identities and the single-carry arithmetic. These are hand arguments and do not prove coalescence for all prescribed pairs.

[LocalMeeting](all_bases/rivers/LocalMeeting.md) proves equal-time coalescence for almost every translate $x,x+h$ of any fixed positive gap divisible by $m$. Its ingredients are [LowDigits](all_bases/rivers/LowDigits.md), which establishes finite-window independence in the limit, and [CarryProcess](all_bases/rivers/CarryProcess.md), which bounds the probability that two positions have not yet come together. [SparseBoundary](all_bases/rivers/SparseBoundary.md) applies the estimate with varying drifts to obtain $o(\log_b^*X)$ classes represented by starts up to $X$. Neither assertion excludes an exceptional pair of starts.

[RandomDrift](all_bases/rivers/RandomDrift.md) reverses the quantifiers. For a specified pair with $m\mid y-x$, almost every positive integer drift gives equal-time coalescence. Its estimate allows a growing finite list of prescribed pairs and restriction to a residue class of the drift. The proof uses [TriangularDigits](all_bases/rivers/TriangularDigits.md) to handle the dependence between consecutive iterates.

[MultipleSums](all_bases/rivers/MultipleSums.md) constructs digit strings that separately adjust the sums of successive multiples, except where multiplication by the radix forces equality. [ChosenDrift](all_bases/rivers/ChosenDrift.md) uses these strings to merge each residue on a prescribed interval of width comparable to $\log_b\log_b J$ by a single drift $J\le d<2J$ and $O_b(1+\log\log\log J)$ steps, under the stated first-image bound.

[PowerDrift](all_bases/rivers/PowerDrift.md) raises the interval to $[0,J^{1/16384}]$ with a common time at most $2J^{1/4096}$ in every base. The construction uses [WindowChange](all_bases/rivers/WindowChange.md) to prescribe the contribution of a block of digits over a whole interval of multipliers. The drift may be prescribed modulo $b-1$. It is selected separately at each scale.

## Meeting results

| Base | Result for every fixed $e$ | What remains |
|---|---|---|
| 6 | $R_6(e)=2$ | [Lean proof](base06/LeanSixComplete.md) for every fixed drift. The shifted residues are both zero or both nonzero modulo five exactly when the paths meet. |
| 7 | $R_7(e)=2$ | [Complete Lean proof](base07/LeanSevenComplete.md) including the three transfers and terminal carry. |
| 8 | $R_8(e)=3$ for every fixed drift, [proved in Lean](base08/LeanCubic.md). | [Original argument](base08/EightMeeting.md) and [formal statements](../classification/lean/Classification/OctalComplete.lean) |
| 10 | $R_{10}(e)=3$ | [All three cycles](base10/LeanDecimalComplete.md) and the count are formalized. |

The three-class upper bounds for bases six and seven and the earlier five-class upper bound in decimal have hand proofs for review. The exact counts above include computational steps. Their finite comparisons specify the recurrence, initial bounds, allowed residues and intermediate results. The table records the formal status of each case. The earlier [base-seven argument](../legacy/base07/Seven.md) has separate numerical checks in [verify_seven.py](../legacy/base07/verify_seven.py) and [crosscheck_seven.py](../legacy/base07/crosscheck_seven.py). The older [uniform note](../papers/uniform/GDRC_02.tex), especially its unrestricted reverse estimate, is used throughout.

## Routes avoiding the signed starting calculations

[DirectEnding](all_bases/common/DirectEnding.md) needs only the original physical scale. It combines Sections 1–5 of MovableClock with PowerDrift and applies at every sufficiently large exponent. The input estimates for all four applications in bases six, seven and ten are listed there.

[TwoDescents](all_bases/common/TwoDescents.md) gives a second proof of the bounds in bases six and ten. It uses [TerminalOffsets](all_bases/common/TerminalOffsets.md) to localize both leading digits, [MovableClock](all_bases/common/MovableClock.md) to place an adjustable carry, and [RandomDrift](all_bases/rivers/RandomDrift.md) for the choice at that carry. [StrideThree](base10/StrideThree.md) supplies the additional exit for the decimal units. The argument still uses the early comparison estimates. It avoids the signed starting calculations and their intermediate gap calculations.

The constructive variant in [ChosenDrift, Section 5](all_bases/rivers/ChosenDrift.md) uses one localization and no probability argument. It also works for [SevenHand](base07/SevenHand.md).

## Base seven

Start with [SevenMeeting](base07/SevenMeeting.md) for the four-block proof. A split at clock $P/7$ lets [SevenEarly](base07/SevenEarly.md) force an early passage on one side and [SevenWindow](base07/SevenWindow.md) delay passage on the other. The finite inequality uses 97 bins and a 49-step clock. Run `python verify_seven_window.py` in this directory to reproduce the [integer check](base07/verify_seven_window.py). The construction below from SevenDelay to SevenLaunch is independent of the four-block proof.

[SevenHand](base07/SevenHand.md) gives the three-class bound. [SevenDelay](base07/SevenDelay.md) constructs two phases that make opposite decisions at the diagonal at every level of an explicit sequence. The construction gives [linear separation](base07/SevenSeparation.md) for actual rivers in every fixed drift. Two starts a distance 2 apart can be at least $(6/7-o(1))R$ apart at time $R$, although each of the $R$ changes in their signed difference is $O(\log R)$. [SevenFirstMeeting](base07/SevenFirstMeeting.md) places a carry at the end of the interval. The two starts first meet at times $R,R+1$ in either prescribed order, and all nonzero-label starts on a surrounding interval of length 41 visit the same point. [SevenLaunch](base07/SevenLaunch.md) makes just one path repeat a row at coefficient 1 from starting offsets of order the square of the number of digits of the drift. A global reduction to these starts remains open.

[SevenCost](base07/SevenCost.md) uses alternating weights to bound passage times at coefficient 2. [SevenSpeed](base07/SevenSpeed.md) strengthens the digit constraint on these times and proves a unit upper speed with logarithmic error, one coefficient above the threshold.

[SevenExit](base07/SevenExit.md) locates the first passage through $P=7^h$ at $P-228$ and $P-186$ on the two phases of coefficient 1. [SevenTerminal](base07/SevenTerminal.md) uses the 42 extra steps to merge the nonzero label on intervals of growing length, with an explicit next drift. It needs incoming offsets near a row boundary in the indicated ranges.

[SevenCheckpoints](base07/SevenCheckpoints.md) gives two lower estimates. [SevenLate](base07/SevenLate.md) allows an entry by $P/49$ at coefficient 2. Thus the [preceding block](base07/SevenPenultimate.md) feeds the terminal carry from an interval starting at zero of length $P/7+48h$, or from just below or above $P$.

## Base eight

[EightMeeting](base08/EightMeeting.md) states the three-class result, assembles both nonzero cycles and lists the eight finite checks.

[EightCycle](base08/EightCycle.md) gives the global argument on the physical cycle $(3,6,5)$. The comparison uses the opposite residues $(1,2,4)$. [EightEarly](base08/EightEarly.md) and [EightWindow](base08/EightWindow.md) give the two passage bounds. Their [lower tests](base08/verify_eight_early.py) and [cost test](base08/verify_eight_window.py) are computational. [EightFourth](base08/EightFourth.md) covers a fraction $49/64$ of a row for the other physical cycle using its [additional tests](base08/verify_eight_fourth.py). [EightFifth](base08/EightFifth.md) gives two sufficient ranges at clock $2Q$ in the previous block, with [lower checks](base08/verify_eight_fifth.py). [EightTiming](base08/EightTiming.md) shows that any path in the intervening range must repeat at two tightly constrained indices. [EightLag](base08/EightLag.md) excludes the required path with a finite lag induction and [twelve grid inequalities](base08/verify_eight_lag.py).

[EightTerminal](base08/EightTerminal.md) uses a change of digit sum inside the suffix and one change of drift at the next boundary. Each of the two nonzero cycles has its own placement. Run `python verify_eight_terminal.py --direct` to check the six paths and the finite comparison at the end of the block with the [verifier](base08/verify_eight_terminal.py). [EightExit](base08/EightExit.md) extends this to a growing interval of offsets from the start of each prescribed block by proving exact first passages for both coefficients. Its [finite checks](base08/verify_eight_exit.py) use integer and rational arithmetic. The [preceding block](base08/EightGate.md) extends the input interval to $P/8+49h$ using the [entry and delay checks](base08/verify_eight_gate.py).

## Decimal proof guide

[DecimalMeeting](base10/DecimalMeeting.md) gives the full three-class argument. It uses the four successive comparison coefficients 5, 4, 3 and 2. [DecimalEarly](base10/DecimalEarly.md) and [DecimalSpeed](base10/DecimalSpeed.md) separate the two possible passage times on either side of the gap at the first tenth of the clock. See the [lower comparisons](base10/verify_decimal_early.py) and the [two grids](base10/verify_decimal_speed.py).

[DecimalTerminal](base10/DecimalTerminal.md) uses two changes of digit sum to align six unit phases at one carry, with a [finite word check](base10/verify_decimal_terminal.py). This construction uses different starting positions from the three pairs below. [DecimalPassage](base10/DecimalPassage.md) proves all six first passage values and accepts small offsets at the beginning of the block, with [integer checks](base10/verify_decimal_passage.py). [DecimalGate](base10/DecimalGate.md) extends the left interval to $P/10+81h$ using [two lower tests](base10/verify_decimal_gate.py). [DecimalWindow](base10/DecimalWindow.md) gives an upper bound for the two next coefficients, with [digit checks](base10/verify_decimal_window.py). The earlier three-pair route below can be read separately.

* The residues $0$, $\{3,6\}$ and $\{1,2,4,5,7,8\}$ modulo 9 form three disjoint labels. The first is covered by the zero-label theorem. [DecimalThree](base10/DecimalThree.md) gives one class on the second label. Thus for $3\mid x+e$ and $3\mid y+e$, the two starts meet precisely when they agree on divisibility of the shifted starts by 9.
* [DecimalUnits](../legacy/base10/DecimalUnits.md) reduces the third label to six representatives on each of an unbounded sequence of initial ranges. [DecimalPairs](../legacy/base10/DecimalPairs.md) pairs $X+1$ with $X+2$, $X+4$ with $X+8$, and $X+7$ with $X+5$, where $9\mid X+e$. The member on the left takes one extra step. This leaves $X+1,X+4,X+7$. A meeting between distinct remaining residues needs a time difference of 2 or 4 modulo 6.

The comparison clock has the form $v'=v+s_b(v)+c-s_b(i)$. Its even-clock version replaces $s_b(i)$ by $s_b(2i)$. A **checkpoint** is an input high enough for the applicable exit lemma. The complementary coordinate converts an exit into a change of sign or the repetition of a physical row. The signed recurrence then identifies inputs with a fixed phase. This last operation alone cannot identify distinct phases at equal times.

| Argument | Exit and upper bounds | Starting cases and induction | Physical application |
|---|---|---|---|
| $3,6$ | [Short carries](all_bases/comparison/Returns.md), [exit](base10/DecimalExit.md), [other starting clocks](base10/DecimalDiagonal.md), [forward bounds](base10/DecimalForward.md), [lag](base10/DecimalLag.md), [fixed gap](base10/DecimalGap.md) | [Seeds](base10/DecimalSeed.md), [two coefficient-zero words](base10/DecimalThree.md) | [Reduction](base10/DecimalReduction.md), [final clock](base10/DecimalThree.md) |
| Units, ordinary clock | [Exit](base10/UnitExit.md), [forward bounds](base10/UnitForward.md), [fixed gap](../legacy/base10/UnitGap.md) | [Seeds](../legacy/base10/UnitSeed.md), [signed induction](../legacy/base10/UnitSigned.md) | [Six representatives](../legacy/base10/DecimalUnits.md) |
| Units, even clock | [Exit](base10/StrideExit.md), [forward bounds](base10/StrideForward.md), [fixed gap](../legacy/base10/StrideGap.md) | [Seeds](../legacy/base10/StrideSeed.md), [signed induction](../legacy/base10/StrideSigned.md) | [Three pairs](../legacy/base10/DecimalPairs.md) |

For $3,6$ the successful proof keeps the constant $+1$ in the final signed interval. The earlier [two ranges](../legacy/base10/DecimalRanges.md), [acceleration](../legacy/base10/DecimalAcceleration.md) and [conditional induction](../legacy/base10/DecimalDescent.md) concern a separate uncharged route. Its proposed estimate $B(k)$ is not assumed in the meeting proof.

## Base six

Start with [SixMeeting](base06/SixMeeting.md) for the two-class argument. The counts differ by two when the two paths enter the same signed word. [SixTwoThirds](base06/SixTwoThirds.md) and [SixDoubleExit](base06/SixDoubleExit.md) supply the remaining lower bounds. [SixWindows](base06/SixWindows.md) excludes three early passages by a weighted cost argument. [DigitDelay](all_bases/comparison/DigitDelay.md) uses the order of the last passage times to deduce all three exclusions from one finite inequality on 1296 heights. It can be reproduced by running `python verify_six_windows.py` from this directory with the [integer verifier](base06/verify_six_windows.py).

The [exit](base06/SixExit.md), [forward](base06/SixForward.md) and [fixed gap](base06/SixGap.md) estimates feed the [physical reduction](base06/SixReduction.md) and [signed induction](base06/SixSigned.md). For the remaining pair, [SixCarry](base06/SixCarry.md) varies the next drift while keeping both offsets fixed. [SixTail](base06/SixTail.md) strips a common digit string. [SixIntervals](base06/SixIntervals.md) gives whole intervals of exponents with identical outputs and allows digits $2,3,4,5$. All claims about arbitrary depth there fix the depth before taking a sufficiently large scale. [SixFast](base06/SixFast.md) bounds the time of the first row repetition at coefficient 4. This upper time bound does not prescribe the difference of the final repetition counts.

[SixFirstExit](base06/SixFirstExit.md) determines the exact first crossing on the two relevant phases. [SixLaunch](base06/SixLaunch.md) chooses the next exponent to put the two trajectories at comparison values 7 and 9. The former follows an exact periodic displacement at speed six to its next repeat. [SixHalf](base06/SixHalf.md) bounds the time of the next repeat from 9 by a simultaneous induction using [SixLevels](base06/SixLevels.md) and [SixShiftExit](base06/SixShiftExit.md).

## What can be certified in a fixed base?

[FiniteExit](all_bases/common/FiniteExit.md) propagates an exit test on one clock interval to every larger multiple. [FiniteBounds](all_bases/common/FiniteBounds.md) gives a small-floor test for bounded growth and two finite lag checks. [FiniteSigned](all_bases/common/FiniteSigned.md) then bounds the number of signed outputs at a tower of scales by a single finite output count. [FiniteReduction](all_bases/common/FiniteReduction.md) turns those hypotheses into a uniform bound on meeting classes on one label, for every fixed drift.

[FiniteAlternation](all_bases/common/FiniteAlternation.md) treats alternating phase sets on one clock. [FinitePairs](all_bases/common/FinitePairs.md) uses a second step dividing the radix to join selected pairs. These are sufficient conditions. No general existence theorem for successful test data is known here. [PhaseSymmetry](all_bases/common/PhaseSymmetry.md) explains why simply repeating the phase selection used in decimal cannot join the last three representatives.

## Bounds on growth and return

[LinearComparison](all_bases/comparison/LinearComparison.md) proves a uniform $O(H+n)$ peak for each fixed coefficient using digit weights. [BoundedRepetitions](all_bases/comparison/BoundedRepetitions.md) bounds the number of repeated rows in a physical block by a constant. These sharpen the earlier iterated-logarithm estimates in [RowSpeed](all_bases/comparison/RowSpeed.md). For exact increasing comparisons, [LimitPaths](all_bases/comparison/LimitPaths.md) shows that at every point of positive finite derivative, a limiting graph has tangent slope $b^j$ and intercept in $\mathbb Z[1/b]$.

[CriticalSpeed](all_bases/comparison/CriticalSpeed.md) identifies an attained fastest power of $b$ at the first coefficient admitting growth on the scale of the clock. It also proves that the last passage through a level with finitely many digits occurs at a time with finitely many digits. [DepartureTimes](all_bases/comparison/DepartureTimes.md) applies this to actual rivers, with an explicit digit sum budget for each limiting row departure.

[CrossingCost](all_bases/comparison/CrossingCost.md) identifies critical speed 1 in six phase and stride cases in bases six, seven and ten. [LogarithmicError](all_bases/comparison/LogarithmicError.md) gives a finite-time error $O(1+H+\log(2+t))$ at every critical fastest speed, and a speed-six application in base six at coefficient 4.

[AllTimeLag](all_bases/comparison/AllTimeLag.md) proves a finite-time version for the actual river, valid on intervals of arbitrary length. For $P=b^h$, $B=qP$ and $d=B-(b-1)h+O(1)$, the first time $\tau$ with $T_d^\tau(x)-\tau B\ge B$ satisfies $\log_b(q\tau/P)=h^{1/2+o(1)}$ for $x=O(h)$. It also bounds the maximal lag over all time.

[AnyStride](all_bases/comparison/AnyStride.md) gives a reverse estimate with error $O(H b^{-\gamma\sqrt{\log_b H}})$ for $0<\gamma<\sqrt{2/(b-1)}$, a quadratic upper bound on the logarithm of the peak as the coefficient grows, and a large-coefficient crossing lemma. These estimates allow any fixed positive integer stride.

[BalancedPrefixes](all_bases/comparison/BalancedPrefixes.md) reverses the order of all $p$-digit words with an extra $O_b(\sqrt p)$ digits and digit sum. Controlling the lengths also at intermediate prefixes costs $O_b(\sqrt{p\log(2+p)})$. [SquareRootReturn](all_bases/comparison/SquareRootReturn.md) uses this tree to improve the exponent overhead for the forward return and to give $a^2/\log(2+a)\ll\log_b R_a(1)\ll a^2$ as $a\to\infty$ for every fixed positive integer stride.

[GrowthGap](all_bases/comparison/GrowthGap.md) proves a gap between linear and exponential peak growth and gives a fixed-floor compactness argument. [WiderIntervals](all_bases/comparison/WiderIntervals.md) improves the elementary return bound. A stronger route uses [OrderedDigits](all_bases/comparison/OrderedDigits.md), [DigitReversal](all_bases/comparison/DigitReversal.md) and [NearLinear](all_bases/comparison/NearLinear.md), in that order. It gives a sufficient return length $M^{1+o(1)}$ from a ceiling $M$ with the specified restart floors. In the signed reductions the permitted downward change of the parameter then includes $P^\beta$ for every fixed $\beta<1$. [ClockRates](all_bases/comparison/ClockRates.md) treats the growth of a surviving comparison at powers of the base.

## Comparisons for arbitrary radices

These results describe auxiliary recurrences. An exit through every power is only one ingredient of a proof about the original rivers.

* [OrderTwoReturn](all_bases/comparison/OrderTwoReturn.md) treats the cycle of order two for all admissible bases. [OrderTwoCoefficients](all_bases/comparison/OrderTwoCoefficients.md) allows a wider range of coefficients in sufficiently large bases.
* [CycleThreshold](all_bases/comparison/CycleThreshold.md) derives a scalar recurrence and a threshold on two digits. See [CriticalWindow](all_bases/comparison/CriticalWindow.md), [OrderTwoThreshold](all_bases/comparison/OrderTwoThreshold.md), [OrderThreeThreshold](all_bases/comparison/OrderThreeThreshold.md), [ThresholdReturn](all_bases/comparison/ThresholdReturn.md) and [ThresholdBand](all_bases/comparison/ThresholdBand.md) for the boundary and bounded regimes.
* [FourCycleFamilies](all_bases/comparison/FourCycleFamilies.md) and [ShortCycles](all_bases/comparison/ShortCycles.md) prove return through arbitrary powers for every period from 2 through 6 at sufficiently large radix in an explicit coefficient range.
* [TypicalCycles](all_bases/comparison/TypicalCycles.md) and [TypicalBound](all_bases/comparison/TypicalBound.md) give complementary estimates outside an exceptional set of $O(m^{1-\kappa})$ recurrent residues, for some absolute $\kappa>0$ as $m\to\infty$. [SparseCycles](all_bases/comparison/SparseCycles.md) exhibits opposite behavior at the same period and denominator. Density here counts residues, without giving equal weight to cycles.
