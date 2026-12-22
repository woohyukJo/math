# Digital rivers with more than one doubling cycle

Write $s_b$ for the base-$b$ digit sum, $T_e(x)=x+s_b(x)+e$, $e\ge0$, and restrict starts to $x\ge0$, $x+e>0$. Let $R_b(e)$ count meeting classes, with independent iteration counts allowed. Write $b-1=2^\alpha m$, $m$ odd. The **label** of a start is the orbit of $x+e$ under doubling modulo $m$. One label may have several phases, the individual residues of its cycle.

The goal is one meeting class per label. The obstruction follows from $T_e(x)+e\equiv2(x+e)\pmod{b-1}$. The [zero label](../zero_cycle/AlignedZero.md) is settled in every base. This directory studies the other labels.

## Lean proof of the octal classification

The [meeting criterion](LeanCubic.md) and [final Lean statements](../classification/lean/Classification/OctalComplete.lean) cover all permitted starts and every fixed drift. The [project guide](../classification/lean/HANDOFF.md) gives the build and audit commands.

| Part of the proof | Reading order |
|---|---|
| Reduction and terminal mergers | [Four blocks](LeanBlocks.md) · [Signed clock](LeanClock.md) · [Terminal positions](LeanOctal.md) · [Final 8192 rows](LeanWindow.md) |
| Reaching the last rows | [Local ascent](LeanAscent.md) · [Waiting at carries](LeanWait.md) · [Upper comparison](LeanUpper.md) · [Integer delay potentials](LeanDelay.md) |
| Three preceding blocks | [Late repeats](LeanGate.md) · [Speed eight](LeanSpeed.md) · [Restart](LeanRestart.md) · [Cell prices](LeanCell.md) · [Forbidden interval](LeanQuiet.md) |
| Shared estimates and the two labels | [Grid bounds](LeanGrid.md) · [Repeat timing](LeanFourth.md) · [Sufficient conditions](LeanSides.md) |
| Physical cycle $(1,2,4)$ | [Coefficient four](LeanQuartic.md) · [Large input](LeanHigh.md) · [Forced repeat](LeanTiming.md) · [Lag and conclusion](LeanLag.md) |
| Physical cycle $(3,6,5)$ | [Split at the first eighth](LeanSplit.md) · [Coefficient three and conclusion](LeanCubic.md) |

The intermediate notes describe the hypotheses at each stage of the reduction. The final theorems discharge them.

## Decimal formalization

[LeanDecimalTerminal](LeanDecimalTerminal.md) proves a common visit for all unit starts in selected intervals of length 370, for every fixed drift. Three borrows give a direct merger of the six terminal signatures.

[LeanDecimalAscent](LeanDecimalAscent.md) proves the aligned lower bound and the deficit estimate at the start of the last 10000 clocks.

[LeanDecimalBands](LeanDecimalBands.md) proves a common visit for all decimal units on selected intervals of arbitrary length. This stage treats the last transfer.

[LeanDecimalGate](LeanDecimalGate.md) proves both final transfers and gives selected intervals of width at least nine tenths of the digit length of their right endpoints. All unit starts in such an interval share a common visit.

[LeanDecimalFour](LeanDecimalFour.md) proves the final three transfers and raises the width bound to 3.6 times the digit length. This reduction uses the coefficient-five repeat exclusion and the separate meeting theorem for residues 3 and 6.

[LeanDecimalFive](LeanDecimalFive.md) proves the coefficient-five delay with three finite grids. A single state of height at most 1.061Q between clocks Q inclusive and 3Q exclusive suffices for the unit argument.

[LeanDecimalUnits](LeanDecimalUnits.md) proves the global meeting criterion for every shifted unit. The formal decimal classification now requires only the meeting theorem for residues 3 and 6.

[LeanDecimalPairExit](LeanDecimalPairExit.md) proves both aligned lower comparisons needed for residues 3 and 6. The comparison targets may be arbitrary positive multiples of 100.

[LeanDecimalPairUpper](LeanDecimalPairUpper.md) proves upper bounds, the lag estimate and a forbidden interval in the first sorting block of the decimal two-cycle.

[LeanDecimalPairSort](LeanDecimalPairSort.md) aligns both phases at the same descending clock. This reduces the decimal criterion to cofinal signed synchronization.

[LeanDecimalFirstSeed](LeanDecimalFirstSeed.md) proves signed synchronization at parameter 9998 and the reverse bounds for the larger scales.

[LeanDecimalComplete](LeanDecimalComplete.md) completes the signed induction and the decimal classification. For every fixed drift, the meeting classes are exactly the three gcd values with nine.

## Base six formalization

[LeanSixExit](LeanSixExit.md) proves a common aligned exit theorem for four comparison modes. It gives a lower bound on the height attained by each target clock.

[LeanSixReduction](LeanSixReduction.md) gives the upper bounds and a common carry reducing all nonzero starts in a bounded range to offsets of shifted residue 1 or 4.

[LeanSixLaunch](LeanSixLaunch.md) proves a speed-six bound and the exact first passage. The remaining condition is the meeting of the two trajectories.

[LeanSixCells](LeanSixCells.md) gives the clock budget for the first passage and finite-horizon upper bounds at coefficients one and two. The [integer reconstruction](verify_six_cells.py) reproduces all three packed tables.

[LeanSixOne](LeanSixOne.md) establishes the second exclusion for exact phase-one paths. The [reconstruction](verify_six_one.py) checks the schedule using forward clock digits.

[LeanSixGrid](LeanSixGrid.md) combines the three exclusions and proves the third one by eight weighted comparisons and digit bounds. Use the [grid verifier](verify_six_grid.py) to reproduce the inequalities.

[LeanSixHalf](LeanSixHalf.md) proves three lower bounds and locates the second reset from 9. The [independent checks](verify_six_half.py) cover base cases, recovery, lagging states and level transitions.

[LeanSixRows](LeanSixRows.md) follows the two orbits into the last row. [Phase-one synchronization](LeanSixComplete.md) completes the proof. [Small examples](verify_six_rows.py) illustrate the clock convention.

[LeanSixComplete](LeanSixComplete.md) proves the base-six theorem. It gives the signed induction, [independent integer checks](verify_six_signed.py) and a guide to the Lean modules.

[LeanSevenExit](LeanSevenExit.md) proves the exact first crossings at coefficient one. The [cell calculation](verify_seven_cells.py) and [local checks](verify_seven_exit.py) can be rerun independently.

[LeanSevenWindow](LeanSevenWindow.md) excludes early passage for small coefficient-three inputs. The [independent check](verify_seven_grid.py) uses integer sums for all 66 comparisons.

[LeanSevenTerminal](LeanSevenTerminal.md) constructs the last carry and proves the early and late passage bounds. [Independent checks](verify_seven_transfers.py) include the endpoint arithmetic.

[LeanSevenComplete](LeanSevenComplete.md) proves all three transfers and the base-seven criterion. [ThroughTen](../classification/lean/Classification/ThroughTen.lean) combines the exact results for bases 2 through 10.

## Arbitrary bases, without local test hypotheses

[ReturnWindows](ReturnWindows.md) strengthens the sufficient density threshold to $4/(b-1)$ by counting changes along a closed list in one phase. [CutColors](CutColors.md) shows that almost every trimmed one-step interval represents every earlier class under the stated location bound. It gives a sufficient test at the single moving drift $d=h$. See the [return](verify_return_windows.py) and [cut](verify_cut_colors.py) examples.

[ExitCertificate](ExitCertificate.md) transfers a finite exit computation to an explicit finite range of starts for every smaller drift. The [bottom-up computation](verify_exit_ranks.py) and [independent recursion](exit_oracle.py) agree on the common finite test across bases 2 through 64 at $d=256$. [ExitTimeScale](ExitTimeScale.md) and [FastScale](FastScale.md) give lower bounds on the time required to merge a full set of entries and necessary arithmetic conditions at the fastest scale. [Integer checks](verify_exit_estimates.py) cover prefix bounds, clock differences and conditional digit grids. No asymptotic success of the test is claimed.

[NeighborThreshold](NeighborThreshold.md) bounds the density of permanently separated neighbors from below in terms of the number of excess classes. [UniformWindows](UniformWindows.md) proves the local coalescence estimate on every interval, uniformly in the drift, and saves a further factor in the class count. [Integer checks](verify_uniform_windows.py) illustrate its two switches.

[FrequentIntervals](FrequentIntervals.md) gives two estimates for simultaneous meetings after perturbations at one fixed drift. Its constructive input is [SimultaneousIntervals](SimultaneousIntervals.md), which selects one drift for several sets at arbitrary locations under a digit-length bound. [ClusterSwitches](ClusterSwitches.md) supplies its adjustable digit sums. The finite examples cover [one pattern](verify_unit_switches.py), [several patterns](verify_cluster_switches.py), [grouped folds](verify_group_folds.py) and [perturbed trajectories](verify_simultaneous.py).

[TowerPartitions](TowerPartitions.md) keeps the same input partitions through a tower of increasing domains and derives a permutation rule for adding digits. [Small models](verify_tower.py) check changes of domain and prefix identities.

[DigitSteering](DigitSteering.md) prescribes finitely many low residues by varying one drift. For every pair of equal phases in a common transversal it gives a logarithmic lower bound on the gap of their first images, regardless of input size. [ShiftedWindows](ShiftedWindows.md) gives a quantitative estimate with a growing time horizon and a size hypothesis. See the [steering examples](verify_steering.py) and [digit switches](verify_shifted_windows.py).

[CommonTransversals](CommonTransversals.md) extracts a whole rectangle of exit maps with common rank. Each output set must meet each compatible input partition exactly once per part. [Finite checks](verify_transversals.py) test the map identities.

[SparseClocks](SparseClocks.md) strengthens the earlier class count. For $H_X=1+\log(2+e+\log_b^*X)$ it gives $R_b(e;X)\ll_b H_X^{57(b-1)}\log(2+H_X)$. [ExplicitCeilings](ExplicitCeilings.md) supplies the constants. [CommonPair](CommonPair.md) shows that a counterexample would supply the same two separated inputs for an entire progression of drifts at each large scale, up to an explicit finite time.

[FastMeetings](FastMeetings.md) counts short meetings with a fixed positive time difference. [PrescribedLag](PrescribedLag.md) constructs intervals on opposite sides of a carry with a prescribed difference in the numbers of steps. [Integer checks](verify_sparse_clocks.py) cover the clock identities and the single-carry arithmetic. These are hand arguments and do not prove coalescence for all prescribed pairs.

[LocalMeeting](LocalMeeting.md) proves equal-time coalescence for almost every translate $x,x+h$ of any fixed positive gap divisible by $m$. Its ingredients are [LowDigits](LowDigits.md), which establishes finite-window independence in the limit, and [CarryProcess](CarryProcess.md), which bounds the probability that two positions have not yet come together. [SparseBoundary](SparseBoundary.md) applies the estimate with varying drifts to obtain $o(\log_b^*X)$ classes represented by starts up to $X$. Neither assertion excludes an exceptional pair of starts.

[RandomDrift](RandomDrift.md) reverses the quantifiers. For a specified pair with $m\mid y-x$, almost every positive integer drift gives equal-time coalescence. Its estimate allows a growing finite list of prescribed pairs and restriction to a residue class of the drift. The proof uses [TriangularDigits](TriangularDigits.md) to handle the dependence between consecutive iterates.

[MultipleSums](MultipleSums.md) constructs digit strings that separately adjust the sums of successive multiples, except where multiplication by the radix forces equality. [ChosenDrift](ChosenDrift.md) uses these strings to merge each residue on a prescribed interval of width comparable to $\log_b\log_b J$ by a single drift $J\le d<2J$ and $O_b(1+\log\log\log J)$ steps, under the stated first-image bound.

[PowerDrift](PowerDrift.md) raises the interval to $[0,J^{1/16384}]$ with a common time at most $2J^{1/4096}$ in every base. The construction uses [WindowChange](WindowChange.md) to prescribe the contribution of a block of digits over a whole interval of multipliers. The drift may be prescribed modulo $b-1$. It is selected separately at each scale.

## Meeting results

| Base | Result for every fixed $e$ | What remains |
|---|---|---|
| 6 | $R_6(e)=2$ | [Lean proof](LeanSixComplete.md) for every fixed drift. The shifted residues are both zero or both nonzero modulo five exactly when the paths meet. |
| 7 | $R_7(e)=2$ | [Complete Lean proof](LeanSevenComplete.md) including the three transfers and terminal carry. |
| 8 | $R_8(e)=3$ for every fixed drift, [proved in Lean](LeanCubic.md). | [Original argument](EightMeeting.md) and [formal statements](../classification/lean/Classification/OctalComplete.lean) |
| 10 | $R_{10}(e)=3$ | [All three cycles](LeanDecimalComplete.md) and the count are formalized. |

The three-class upper bounds for bases six and seven and the earlier five-class upper bound in decimal have hand proofs for review. The exact counts above include computational steps. Their finite comparisons specify the recurrence, initial bounds, allowed residues and intermediate results. The table records the formal status of each case. The earlier [base-seven argument](Seven.md) has separate numerical checks in [verify_seven.py](verify_seven.py) and [crosscheck_seven.py](crosscheck_seven.py). The older [uniform note](../uniform/GDRC_02.tex), especially its unrestricted reverse estimate, is used throughout.

## Routes avoiding the signed starting calculations

[DirectEnding](DirectEnding.md) needs only the original physical scale. It combines Sections 1–5 of MovableClock with PowerDrift and applies at every sufficiently large exponent. The input estimates for all four applications in bases six, seven and ten are listed there.

[TwoDescents](TwoDescents.md) gives a second proof of the bounds in bases six and ten. It uses [TerminalOffsets](TerminalOffsets.md) to localize both leading digits, [MovableClock](MovableClock.md) to place an adjustable carry, and [RandomDrift](RandomDrift.md) for the choice at that carry. [StrideThree](StrideThree.md) supplies the additional exit for the decimal units. The argument still uses the early comparison estimates. It avoids the signed starting calculations and their intermediate gap calculations.

The constructive variant in [ChosenDrift, Section 5](ChosenDrift.md) uses one localization and no probability argument. It also works for [SevenHand](SevenHand.md).

## Base seven

Start with [SevenMeeting](SevenMeeting.md) for the four-block proof. A split at clock $P/7$ lets [SevenEarly](SevenEarly.md) force an early passage on one side and [SevenWindow](SevenWindow.md) delay passage on the other. The finite inequality uses 97 bins and a 49-step clock. Run `python verify_seven_window.py` in this directory to reproduce the [integer check](verify_seven_window.py). The construction below from SevenDelay to SevenLaunch is independent of the four-block proof.

[SevenHand](SevenHand.md) gives the three-class bound. [SevenDelay](SevenDelay.md) constructs two phases that make opposite decisions at the diagonal at every level of an explicit sequence. The construction gives [linear separation](SevenSeparation.md) for actual rivers in every fixed drift. Two starts a distance 2 apart can be at least $(6/7-o(1))R$ apart at time $R$, although each of the $R$ changes in their signed difference is $O(\log R)$. [SevenFirstMeeting](SevenFirstMeeting.md) places a carry at the end of the interval. The two starts first meet at times $R,R+1$ in either prescribed order, and all nonzero-label starts on a surrounding interval of length 41 visit the same point. [SevenLaunch](SevenLaunch.md) makes just one path repeat a row at coefficient 1 from starting offsets of order the square of the number of digits of the drift. A global reduction to these starts remains open.

[SevenCost](SevenCost.md) uses alternating weights to bound passage times at coefficient 2. [SevenSpeed](SevenSpeed.md) strengthens the digit constraint on these times and proves a unit upper speed with logarithmic error, one coefficient above the threshold.

[SevenExit](SevenExit.md) locates the first passage through $P=7^h$ at $P-228$ and $P-186$ on the two phases of coefficient 1. [SevenTerminal](SevenTerminal.md) uses the 42 extra steps to merge the nonzero label on intervals of growing length, with an explicit next drift. It needs incoming offsets near a row boundary in the indicated ranges.

[SevenCheckpoints](SevenCheckpoints.md) gives two lower estimates. [SevenLate](SevenLate.md) allows an entry by $P/49$ at coefficient 2. Thus the [preceding block](SevenPenultimate.md) feeds the terminal carry from an interval starting at zero of length $P/7+48h$, or from just below or above $P$.

## Base eight

[EightMeeting](EightMeeting.md) states the three-class result, assembles both nonzero cycles and lists the eight finite checks.

[EightCycle](EightCycle.md) gives the global argument on the physical cycle $(3,6,5)$. The comparison uses the opposite residues $(1,2,4)$. [EightEarly](EightEarly.md) and [EightWindow](EightWindow.md) give the two passage bounds. Their [lower tests](verify_eight_early.py) and [cost test](verify_eight_window.py) are computational. [EightFourth](EightFourth.md) covers a fraction $49/64$ of a row for the other physical cycle using its [additional tests](verify_eight_fourth.py). [EightFifth](EightFifth.md) gives two sufficient ranges at clock $2Q$ in the previous block, with [lower checks](verify_eight_fifth.py). [EightTiming](EightTiming.md) shows that any path in the intervening range must repeat at two tightly constrained indices. [EightLag](EightLag.md) excludes the required path with a finite lag induction and [twelve grid inequalities](verify_eight_lag.py).

[EightTerminal](EightTerminal.md) uses a change of digit sum inside the suffix and one change of drift at the next boundary. Each of the two nonzero cycles has its own placement. Run `python verify_eight_terminal.py --direct` to check the six paths and the finite comparison at the end of the block with the [verifier](verify_eight_terminal.py). [EightExit](EightExit.md) extends this to a growing interval of offsets from the start of each prescribed block by proving exact first passages for both coefficients. Its [finite checks](verify_eight_exit.py) use integer and rational arithmetic. The [preceding block](EightGate.md) extends the input interval to $P/8+49h$ using the [entry and delay checks](verify_eight_gate.py).

## Decimal proof guide

[DecimalMeeting](DecimalMeeting.md) gives the full three-class argument. It uses the four successive comparison coefficients 5, 4, 3 and 2. [DecimalEarly](DecimalEarly.md) and [DecimalSpeed](DecimalSpeed.md) separate the two possible passage times on either side of the gap at the first tenth of the clock. See the [lower comparisons](verify_decimal_early.py) and the [two grids](verify_decimal_speed.py).

[DecimalTerminal](DecimalTerminal.md) uses two changes of digit sum to align six unit phases at one carry, with a [finite word check](verify_decimal_terminal.py). This construction uses different starting positions from the three pairs below. [DecimalPassage](DecimalPassage.md) proves all six first passage values and accepts small offsets at the beginning of the block, with [integer checks](verify_decimal_passage.py). [DecimalGate](DecimalGate.md) extends the left interval to $P/10+81h$ using [two lower tests](verify_decimal_gate.py). [DecimalWindow](DecimalWindow.md) gives an upper bound for the two next coefficients, with [digit checks](verify_decimal_window.py). The earlier three-pair route below can be read separately.

* The residues $0$, $\{3,6\}$ and $\{1,2,4,5,7,8\}$ modulo 9 form three disjoint labels. The first is covered by the zero-label theorem. [DecimalThree](DecimalThree.md) gives one class on the second label. Thus for $3\mid x+e$ and $3\mid y+e$, the two starts meet precisely when they agree on divisibility of the shifted starts by 9.
* [DecimalUnits](DecimalUnits.md) reduces the third label to six representatives on each of an unbounded sequence of initial ranges. [DecimalPairs](DecimalPairs.md) pairs $X+1$ with $X+2$, $X+4$ with $X+8$, and $X+7$ with $X+5$, where $9\mid X+e$. The member on the left takes one extra step. This leaves $X+1,X+4,X+7$. A meeting between distinct remaining residues needs a time difference of 2 or 4 modulo 6.

The comparison clock has the form $v'=v+s_b(v)+c-s_b(i)$. Its even-clock version replaces $s_b(i)$ by $s_b(2i)$. A **checkpoint** is an input high enough for the applicable exit lemma. The complementary coordinate converts an exit into a change of sign or the repetition of a physical row. The signed recurrence then identifies inputs with a fixed phase. This last operation alone cannot identify distinct phases at equal times.

| Argument | Exit and upper bounds | Starting cases and induction | Physical application |
|---|---|---|---|
| $3,6$ | [Short carries](Returns.md), [exit](DecimalExit.md), [other starting clocks](DecimalDiagonal.md), [forward bounds](DecimalForward.md), [lag](DecimalLag.md), [fixed gap](DecimalGap.md) | [Seeds](DecimalSeed.md), [two coefficient-zero words](DecimalThree.md) | [Reduction](DecimalReduction.md), [final clock](DecimalThree.md) |
| Units, ordinary clock | [Exit](UnitExit.md), [forward bounds](UnitForward.md), [fixed gap](UnitGap.md) | [Seeds](UnitSeed.md), [signed induction](UnitSigned.md) | [Six representatives](DecimalUnits.md) |
| Units, even clock | [Exit](StrideExit.md), [forward bounds](StrideForward.md), [fixed gap](StrideGap.md) | [Seeds](StrideSeed.md), [signed induction](StrideSigned.md) | [Three pairs](DecimalPairs.md) |

For $3,6$ the successful proof keeps the constant $+1$ in the final signed interval. The earlier [two ranges](DecimalRanges.md), [acceleration](DecimalAcceleration.md) and [conditional induction](DecimalDescent.md) concern a separate uncharged route. Its proposed estimate $B(k)$ is not assumed in the meeting proof.

## Base six

Start with [SixMeeting](SixMeeting.md) for the two-class argument. The counts differ by two when the two paths enter the same signed word. [SixTwoThirds](SixTwoThirds.md) and [SixDoubleExit](SixDoubleExit.md) supply the remaining lower bounds. [SixWindows](SixWindows.md) excludes three early passages by a weighted cost argument. [DigitDelay](DigitDelay.md) uses the order of the last passage times to deduce all three exclusions from one finite inequality on 1296 heights. It can be reproduced by running `python verify_six_windows.py` from this directory with the [integer verifier](verify_six_windows.py).

The [exit](SixExit.md), [forward](SixForward.md) and [fixed gap](SixGap.md) estimates feed the [physical reduction](SixReduction.md) and [signed induction](SixSigned.md). For the remaining pair, [SixCarry](SixCarry.md) varies the next drift while keeping both offsets fixed. [SixTail](SixTail.md) strips a common digit string. [SixIntervals](SixIntervals.md) gives whole intervals of exponents with identical outputs and allows digits $2,3,4,5$. All claims about arbitrary depth there fix the depth before taking a sufficiently large scale. [SixFast](SixFast.md) bounds the time of the first row repetition at coefficient 4. This upper time bound does not prescribe the difference of the final repetition counts.

[SixFirstExit](SixFirstExit.md) determines the exact first crossing on the two relevant phases. [SixLaunch](SixLaunch.md) chooses the next exponent to put the two trajectories at comparison values 7 and 9. The former follows an exact periodic displacement at speed six to its next repeat. [SixHalf](SixHalf.md) bounds the time of the next repeat from 9 by a simultaneous induction using [SixLevels](SixLevels.md) and [SixShiftExit](SixShiftExit.md).

## What can be certified in a fixed base?

[FiniteExit](FiniteExit.md) propagates an exit test on one clock interval to every larger multiple. [FiniteBounds](FiniteBounds.md) gives a small-floor test for bounded growth and two finite lag checks. [FiniteSigned](FiniteSigned.md) then bounds the number of signed outputs at a tower of scales by a single finite output count. [FiniteReduction](FiniteReduction.md) turns those hypotheses into a uniform bound on meeting classes on one label, for every fixed drift.

[FiniteAlternation](FiniteAlternation.md) treats alternating phase sets on one clock. [FinitePairs](FinitePairs.md) uses a second step dividing the radix to join selected pairs. These are sufficient conditions. No general existence theorem for successful test data is known here. [PhaseSymmetry](PhaseSymmetry.md) explains why simply repeating the phase selection used in decimal cannot join the last three representatives.

## Bounds on growth and return

[LinearComparison](LinearComparison.md) proves a uniform $O(H+n)$ peak for each fixed coefficient using digit weights. [BoundedRepetitions](BoundedRepetitions.md) bounds the number of repeated rows in a physical block by a constant. These sharpen the earlier iterated-logarithm estimates in [RowSpeed](RowSpeed.md). For exact increasing comparisons, [LimitPaths](LimitPaths.md) shows that at every point of positive finite derivative, a limiting graph has tangent slope $b^j$ and intercept in $\mathbb Z[1/b]$.

[CriticalSpeed](CriticalSpeed.md) identifies an attained fastest power of $b$ at the first coefficient admitting growth on the scale of the clock. It also proves that the last passage through a level with finitely many digits occurs at a time with finitely many digits. [DepartureTimes](DepartureTimes.md) applies this to actual rivers, with an explicit digit sum budget for each limiting row departure.

[CrossingCost](CrossingCost.md) identifies critical speed 1 in six phase and stride cases in bases six, seven and ten. [LogarithmicError](LogarithmicError.md) gives a finite-time error $O(1+H+\log(2+t))$ at every critical fastest speed, and a speed-six application in base six at coefficient 4.

[AllTimeLag](AllTimeLag.md) proves a finite-time version for the actual river, valid on intervals of arbitrary length. For $P=b^h$, $B=qP$ and $d=B-(b-1)h+O(1)$, the first time $\tau$ with $T_d^\tau(x)-\tau B\ge B$ satisfies $\log_b(q\tau/P)=h^{1/2+o(1)}$ for $x=O(h)$. It also bounds the maximal lag over all time.

[AnyStride](AnyStride.md) gives a reverse estimate with error $O(H b^{-\gamma\sqrt{\log_b H}})$ for $0<\gamma<\sqrt{2/(b-1)}$, a quadratic upper bound on the logarithm of the peak as the coefficient grows, and a large-coefficient crossing lemma. These estimates allow any fixed positive integer stride.

[BalancedPrefixes](BalancedPrefixes.md) reverses the order of all $p$-digit words with an extra $O_b(\sqrt p)$ digits and digit sum. Controlling the lengths also at intermediate prefixes costs $O_b(\sqrt{p\log(2+p)})$. [SquareRootReturn](SquareRootReturn.md) uses this tree to improve the exponent overhead for the forward return and to give $a^2/\log(2+a)\ll\log_b R_a(1)\ll a^2$ as $a\to\infty$ for every fixed positive integer stride.

[GrowthGap](GrowthGap.md) proves a gap between linear and exponential peak growth and gives a fixed-floor compactness argument. [WiderIntervals](WiderIntervals.md) improves the elementary return bound. A stronger route uses [OrderedDigits](OrderedDigits.md), [DigitReversal](DigitReversal.md) and [NearLinear](NearLinear.md), in that order. It gives a sufficient return length $M^{1+o(1)}$ from a ceiling $M$ with the specified restart floors. In the signed reductions the permitted downward change of the parameter then includes $P^\beta$ for every fixed $\beta<1$. [ClockRates](ClockRates.md) treats the growth of a surviving comparison at powers of the base.

## Comparisons for arbitrary radices

These results describe auxiliary recurrences. An exit through every power is only one ingredient of a proof about the original rivers.

* [OrderTwoReturn](OrderTwoReturn.md) treats the cycle of order two for all admissible bases. [OrderTwoCoefficients](OrderTwoCoefficients.md) allows a wider range of coefficients in sufficiently large bases.
* [CycleThreshold](CycleThreshold.md) derives a scalar recurrence and a threshold on two digits. See [CriticalWindow](CriticalWindow.md), [OrderTwoThreshold](OrderTwoThreshold.md), [OrderThreeThreshold](OrderThreeThreshold.md), [ThresholdReturn](ThresholdReturn.md) and [ThresholdBand](ThresholdBand.md) for the boundary and bounded regimes.
* [FourCycleFamilies](FourCycleFamilies.md) and [ShortCycles](ShortCycles.md) prove return through arbitrary powers for every period from 2 through 6 at sufficiently large radix in an explicit coefficient range.
* [TypicalCycles](TypicalCycles.md) and [TypicalBound](TypicalBound.md) give complementary estimates outside an exceptional set of $O(m^{1-\kappa})$ recurrent residues, for some absolute $\kappa>0$ as $m\to\infty$. [SparseCycles](SparseCycles.md) exhibits opposite behavior at the same period and denominator. Density here counts residues, without giving equal weight to cycles.
