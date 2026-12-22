# Generalized digital rivers

For a base $b\ge2$ let $s_b(x)$ be the digit sum and let
$$
 T_e(x)=x+s_b(x)+e,\qquad e\ge0,\quad x\ge0,\quad x+e>0 .
$$
Two starts meet if some forward iterates agree. The iteration counts may differ. Write $b-1=2^\alpha m$ with $m$ odd. The general conjecture asks whether meeting is equivalent to $x+e$ and $y+e$ lying in the same cycle of doubling modulo $m$. The usual river has $e=0$.

**Lean result through base ten.** [The combined theorem](classification/lean/Classification/ThroughTen.lean) establishes the full criterion for every base from 2 through 10, every nonnegative drift and all permitted starts. [The audit](classification/lean/Audit.lean) states it using a separately specified digit recurrence and independent iteration counts. The unrestricted assertion remains open.

## Results for arbitrary bases

**Current quantitative criterion.** Let $p_h$ be the number of permitted pairs $x,x+m$ below $b^h$ that never meet, divided by $b^h$. The [return-window argument](notes/all_bases/rivers/ReturnWindows.md) strengthens the [neighbor threshold](notes/all_bases/rivers/NeighborThreshold.md) and shows that $\liminf h p_h<4/(b-1)$ suffices for the conjecture at the given base and drift. The [uniform interval estimate](notes/all_bases/rivers/UniformWindows.md) gives $p_h\ll_b(\log h)^{-1/14}$, which leaves a gap. It also divides the class count below by $(1+\log(1+\log(1+H_X)))^{1/14}$.

**Finite exit test.** The [one-step interval theorem](notes/all_bases/rivers/CutColors.md) gives a sufficient condition at a moving drift. A [separate finite certificate](notes/all_bases/rivers/ExitCertificate.md) at $d=256$ covers $2\le b\le64$, $0\le e\le255$ and starts up to the explicit bound in its Section 3. It uses two exact integer algorithms. The unrestricted theorem beyond base ten remains open. [Fast meetings](notes/all_bases/rivers/FastScale.md) require a large common block of maximal digits in a bounded multiple of the drift on the stated time scale.

[Frequent intervals](notes/all_bases/rivers/FrequentIntervals.md) gives simultaneous meetings along perturbed trajectories at one fixed drift. The proof combines the uniform estimate with a [separate construction](notes/all_bases/rivers/SimultaneousIntervals.md) that selects a common drift for several sets.

For fixed $g>0$ with $m\mid g$, almost all translates $x,x+g$ meet at equal times. The [density proof](notes/all_bases/rivers/LocalMeeting.md) concerns starting positions. The [new counting bound](notes/all_bases/rivers/SparseClocks.md) controls all permitted starts up to $X$. With $H_X=1+\log(2+e+\log_b^*X)$ it gives $R_b(e;X)\ll_b H_X^{57(b-1)}\log(2+H_X)$. The [common-pair reduction](notes/all_bases/rivers/CommonPair.md) uses this compression to constrain a possible counterexample simultaneously at many drifts. The [rectangle of exit maps](notes/all_bases/rivers/CommonTransversals.md) further couples their input partitions and output sets.

[Partitions across a tower](notes/all_bases/rivers/TowerPartitions.md) shows how the same parts persist through successive increases in input size. [Steering finitely many residues](notes/all_bases/rivers/DigitSteering.md) gives equal-time meetings for a suitable drift in every sufficiently long interval, with a length bound depending only on the base and the first image gap of an equal-phase pair. This forces logarithmic separation within each phase of a common set of representatives. [Shifted windows](notes/all_bases/rivers/ShiftedWindows.md) gives quantitative estimates under a size condition. These hand proofs leave the fixed-drift conjecture open.

The [prescribed-lag construction](notes/all_bases/rivers/PrescribedLag.md) controls both sides of one carry, and the [short-meeting estimate](notes/all_bases/rivers/FastMeetings.md) gives a sharp exponent for the number of translates meeting with a prescribed positive lag. These hand proofs still leave the uniform meeting criterion open.

A [constructive theorem for all bases](notes/all_bases/rivers/PowerDrift.md) allows a single choice of drift $J\le d<2J$ in any residue modulo $b-1$ to merge, simultaneously, all starts in $[0,J^{1/16384}]$ within each residue modulo $m$. This gives a [direct ending](notes/all_bases/common/DirectEnding.md) for the comparison arguments below without descent on the signed parameter.

For the comparison $x'=x+s_b(x)+a-s_b(t)$ with fixed $a$ and fixed integer stride, the [linear estimate](notes/all_bases/comparison/LinearComparison.md) gives a [constant bound on row repetitions](notes/all_bases/comparison/BoundedRepetitions.md). [Limiting graphs](notes/all_bases/comparison/LimitPaths.md) have tangent slopes in $\{b^j:j\in\mathbb Z\}$ wherever their derivatives are positive and finite. These statements concern the comparison used in the proofs.

At the first coefficient admitting growth on the clock scale, the [fastest comparison](notes/all_bases/comparison/CriticalSpeed.md) attains a power of $b$ as its limiting speed. For actual rivers with drift close to $q b^h-(b-1)h$, [AllTimeLag](notes/all_bases/comparison/AllTimeLag.md) bounds lag over all time and locates the first gain of a whole row.

## Results and scope

| Question | Status | Starting point |
|---|---|---|
| When do all permitted starts meet? | Exactly for $m=1$, for every fixed $e$. Formalized in Lean. | [Uniform argument](power_family/GDRC_03.tex) and [integrated statements](classification/lean/HANDOFF.md) |
| Which starts meet the zero label? | Exactly those with $m\mid x+e$. Formalized in Lean. | [Zero-cycle argument](zero_cycle/AlignedZero.md) and [integrated theorem](classification/lean/Classification/Basin.lean) |
| What happens in base four? | Exactly two classes, distinguished by $3\mid x+e$. Formalized in Lean. | [Base-four argument](사진법/stride_two/BaseFour.tex) |
| What happens in base six? | Exactly two classes for every drift, distinguished by divisibility of the shifted start by 5. | [Proof](notes/base06/LeanSixComplete.md) and [Lean theorem](classification/lean/Classification/Six/Complete.lean) |
| How many classes in base seven? | Exactly two, distinguished by divisibility of the shifted start by 3. | [Four-block proof](notes/base07/LeanSevenComplete.md) and [Lean theorem](classification/lean/Classification/Seven/Complete.lean) |
| What happens in base eight? | Exactly three classes at every drift, distinguished by $(0)$, $(1,2,4)$ and $(3,6,5)$ modulo 7. Formalized in Lean. | [Proof guide](notes/base08/LeanCubic.md) and [final statements](classification/lean/Classification/OctalComplete.lean) |
| How many classes in decimal? | Exactly three classes at every drift, distinguished by $\gcd(x+e,9)$. Formalized in Lean. | [Proof guide](notes/base10/LeanDecimalComplete.md) and [final statements](classification/lean/Classification/Decimal/Complete.lean) |

In base seven, [linear separation](notes/base07/SevenSeparation.md) holds on the nonzero cycle at special starting positions. Two starts a distance 2 apart can separate by order $R$ in $R$ steps, for arbitrarily large $R$, even when both step sizes stay within $O(\log R)$ of $7R$. For a [chosen carry](notes/base07/SevenFirstMeeting.md) the lower position then hits the upper position in one step. This gives a family with prescribed first meeting times. A [second construction](notes/base07/SevenLaunch.md) works from smaller starting offsets, with one row repetition on just one of the two paths.

[Exact first passage in base seven](notes/base07/SevenExit.md) gives a [single carry](notes/base07/SevenTerminal.md) that merges all nonzero-label starts in a growing interval. The [preceding block](notes/base07/SevenPenultimate.md) extends the input interval to roughly one seventh of the drift. The [four-block argument](notes/base07/SevenMeeting.md) adds two preceding blocks and covers arbitrary earlier starts.

In decimal a [terminal construction](notes/base10/DecimalTerminal.md) joins all six unit phases on specific intervals by placing two nested powers. The [first passage theorem](notes/base10/DecimalPassage.md) allows intervals of growing length. The [preceding block](notes/base10/DecimalGate.md) permits a left interval of roughly one tenth of the drift. The [global argument](notes/base10/DecimalMeeting.md) connects this interval to arbitrary starts.

The general equivalence remains open. Failure of universal coalescence when $m>1$ follows already from the modular obstruction. The unresolved direction requires proving sufficiency **within** each nonzero label.

[Two descents and one choice of drift](notes/all_bases/common/TwoDescents.md) recovers the base-six and decimal bounds without the signed starting calculations. The proof uses [a density-one theorem for the drift](notes/all_bases/rivers/RandomDrift.md), with the two starts specified beforehand. A [constructive variant](notes/all_bases/rivers/ChosenDrift.md) uses one descent and specifies the digits of a working drift. It also applies in base seven. The remaining comparison estimates depend on the base.

## Reading the project

The [Korean research map after base four](RESEARCH_MAP.ko.md) separates the formalized results, the individual bases, alternate proofs of the same bounds, and the general comparison theory.

* [Note 01](papers/GDRC_01/GDRC_01.tex) develops the drift reduction, automatic invariants and prefix tests. [Note 02](papers/uniform/GDRC_02.tex) contains the reverse comparison and earlier base-four and base-five results.
* The individual projects include [base three](삼진법/README.md), [base four](사진법/README.md), [base five](오진법/lean/HANDOFF.md) and [base nine](구진법/README.md). The [classification project](classification/lean/HANDOFF.md) records the scope of the combined Lean results.
* The [nonzero-cycle research guide](notes/README.md) distinguishes the current meeting proofs from conditional reductions and comparison results in growing bases. It lists the intermediate lemmas needed for each proof.
