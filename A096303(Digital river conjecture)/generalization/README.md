# Generalized digital rivers

**[Proof of the Generalized Digital River Conjecture — Coalescence of Digital Rivers in Arbitrary Bases](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.pdf)** · [LaTeX](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.tex) · [Reading guide and reproduction](all_bases/papers/MeetingInEveryBase/README.md) · [Latest Lean handoff](all_bases/lean/handoff/README.md)

**[A proof candidate covers every integer base](all_bases/notes/rivers/AllBases.md)** and every fixed nonnegative integer drift. Two permitted starts meet exactly when their shifted residues belong to the same doubling cycle modulo the odd part of $b-1$. The proof combines [bases 2 to 127](all_bases/notes/rivers/SmallBases.md) and [every base from 128](all_bases/notes/rivers/From128.md). It uses finite integer and rational certificates. [The classification through base 256](all_bases/lean/Classification/Native/Through256.lean) is proved in Lean. The cases through ten use only kernel proofs. Bases 11 through 256 use `native_decide` for large finite checks. The [terminal merger](all_bases/lean/Classification/General/BridgeCycle.lean) is proved for every $b\ge3$. Above base 256 the [all-base Lean theorem](all_bases/lean/Classification/Native/FromLarge.lean) is conditional on [local comparison estimates](all_bases/lean/Classification/General/RadixRemaining.lean). Those estimates still have to be constructed for arbitrary nonzero cycles.

The [common entrance argument](all_bases/notes/rivers/EntranceChain.md) reads the last blocks of a hypothetical pair of disjoint rivers backwards. Once a clock has repeated, the next group of phases is determined. A bound on early progress forces successive repetitions into consecutive groups. The estimates exclude that string.

For the [last finite list](all_bases/notes/rivers/FiniteBridge.md), the extra step counts depend on the leads and the doubling cycle and can be bounded independently of the overshoots. Two explicit digit constructions place the offsets in one residue class modulo $b-1$ and then join them by successive carries. A [single speed-$b$ cell](all_bases/notes/rivers/FastPlacement.md) gives a positive fraction of usable heights in a short interval. The row index absorbs the incoming lead, so even growing lists admit bounded differences in the final step counts.

In [bases 257 through 262,143](all_bases/notes/rivers/MovingRows.md) the same procedure applies to all 19,550,118 nonzero cycles, including periods two through ten. The phase estimates settle 18,940,120 cycles. Two finite comparison words handle the remaining 609,998. The [checker](all_bases/notes/rivers/verify_matched_rows.py) generates its own comparison parameters. A [formula using two straight lines](all_bases/notes/rivers/AutomaticWeight.md) replaces a table of weight bounds. For [larger bases](all_bases/notes/rivers/BandEntrance.md) the comparison estimates cover intervals of radices.

For $b\ge2^{27}$ the [same depth rule](all_bases/notes/rivers/CommonDepth.md) works for every period. A [maximum over divisors](all_bases/notes/comparison/DivisorEnvelope.md) reduces the phase estimates to two fixed Poisson integrals. The calculation is independent of the radix and the cycle. The earlier [direct proof from $2^{32}$](all_bases/notes/rivers/LogarithmicDepth.md) is also available.

From $2^{22}=4\,194\,304$ the proof needs no ordered phase lists. Every nonzero cycle uses [one rule for the depth](all_bases/notes/rivers/MiddleDepth.md). From $2^{22}$ through $2^{27}-1$ the height is $b^5$ and the clock length is $b^4$. For periods $\ell\le b/40$ the [second moment and return estimates](all_bases/notes/comparison/ReturnMoments.md) reduce the final speed test to 17 endpoint inequalities. The same calculation covers $2^{21}\le b<2^{22}$ at $\ell\le b/48$, using [reflection](all_bases/notes/comparison/ReflectionEnergy.md) and [inverse-time growth](all_bases/notes/comparison/ReturnGrowth.md).

For longer periods the [two primitive estimates](all_bases/notes/comparison/LongPeriods.md) apply whenever $b\ge2^{23}$ or the reduced denominator is a proper divisor of $b-1$. The [remaining calculation](all_bases/notes/comparison/BandScan.md) covers even bases below $2^{23}$ with full denominator and $b/\ell<40$. The [joint spectrum](all_bases/notes/comparison/JointBand.md) handles its last 78,395 cases in 45 comparisons. The same driver checks [smaller bases from $2^{18}$](all_bases/notes/rivers/BandEntrance.md), where some ordered phase lists are still needed.

For [bases 11 through 256](all_bases/notes/rivers/FiniteEntrance.md) one recursion handles 1,142 nonzero cycles and one digit-mass estimate checks their time bounds. The [combined driver](all_bases/notes/rivers/verify_finite_entrance.py) generates the comparison data from both ranges. The [zero label](zero_cycle/notes/AlignedZero.md) has a separate argument valid at every base.

Through base 127 the [input estimates](all_bases/notes/rivers/GeneratedCycles.md) use passage on the group after a clock repetition. From 128 through 256 [the other estimates](all_bases/notes/rivers/SuffixEntrance.md) use passage on the group before the repetition. In both cases the same recursion gives an empty set of obstructions by block ten.

Preprints on Zenodo: [bases $2^\alpha+1$](https://doi.org/10.5281/zenodo.25529970) · [bases 4, 6, 7 and 8](https://doi.org/10.5281/zenodo.25530759) · [base ten](https://doi.org/10.5281/zenodo.25549638) · [base two](https://doi.org/10.5281/zenodo.25450294)

[한국어 연구 지도](RESEARCH_MAP.ko.md) · [Proof and research index](PROOF_INDEX.md) · [Papers](all_bases/papers/README.md) · [Lean build and checks](all_bases/lean/HANDOFF.md)

## The question

In base $b\ge2$, write $s_b(x)$ for the digit sum. Fix an integer $e\ge0$ and iterate

$$
T_e(x)=x+s_b(x)+e,\qquad x\ge0,\quad x+e>0.
$$

Two starts meet if $T_e^i(x)=T_e^j(y)$ for some nonnegative integers $i,j$. The counts may differ. The ordinary digital river has $e=0$.

Factor $b-1=2^\alpha m$ with $m$ odd. Call $x+e\bmod m$ the **phase** of $x$ and its cycle under doubling the **label**. The conjecture says that two starts meet exactly when their labels agree. Necessity follows from $T_e(x)+e\equiv2(x+e)\pmod{b-1}$.

## Hand argument for sufficiently large bases

For short periods the [coefficient sweep](all_bases/notes/rivers/CoefficientSweep.md) gives one class per label. For long periods [two choices of inner height](all_bases/notes/rivers/NestedHolds.md) force a possible exception into one of two narrow time intervals. In each interval a launch at a certain fast coefficient would have to fail. [Reversing the transfer](all_bases/notes/rivers/ReverseFastTransfer.md) turns a single such failure into whole intervals of failures and eventually a contradiction. The [combined argument](all_bases/notes/rivers/AllLargeBases.md) has not been verified in Lean.

A [second argument](all_bases/notes/rivers/SingleCost.md) treats every nonzero cycle by the same inequalities. Both the [unit comparison](all_bases/notes/comparison/ThirdMargin.md) and the [fast comparison](all_bases/notes/comparison/FastMoment.md) are estimated relative to one quantity determined by the cycle. A normalized accuracy of $1/(100\lceil\log_2(b-1)\rceil^2)$ suffices in the conditional reduction. The [explicit bound](all_bases/notes/rivers/EffectiveTail.md) follows by establishing the two required inequalities with absolute constants.

## Reducing the dependence on finite tests

For $R=\max(12,\lceil\log_2(b-1)\rceil)$, the [ordered binary blocks](all_bases/notes/comparison/BinaryWidth.md) give a gap of at least $\min(1/24,1/(2R))$ in the rotation estimates. They yield the [first fast coefficient bound](all_bases/notes/comparison/FastFloor.md) $g_i>b/R-26$ without trial runs over bases or labels. The remaining research goal is to prove the entrance estimates with fewer individual certificates.

## Earlier bounds and quantitative results

The coefficient sweep already gave at most $O((\log b)^2)$ classes in excess of the number of labels, and the criterion for a density-one set of bases by the [normal order of the Carmichael function](https://math.dartmouth.edu/~carlp/PDF/lambda.pdf#page=2). [Waiting on auxiliary cycles](all_bases/notes/rivers/PowerPrograms.md) gives the same upper bound on the excess number of distinct first positions at or above $b^k$ from starts below $b^{k-1}$, for every sufficiently large $k$ and every $0\le e\le(\log_b\log_b k)^{\delta_b}$ with a fixed $\delta_b>0$.

[The period bound](all_bases/notes/rivers/PeriodBound.md) gives a hand proof that a cycle of length $\ell$ has at most $\ell$ meeting classes for every nonnegative drift. Thus the total is at most $m$. [Simultaneous early tables](all_bases/notes/rivers/TwoSlopes.md) give the same bound on first offsets at $b^k$ from all permitted starts below $b^{k-1}$ for $0\le e\le k^{1-\sqrt\epsilon}$, where $\epsilon=\exp(-(\log\log b)^{3/2})$ and $k$ is sufficiently large at the given base. The [constrained rank](all_bases/notes/rivers/TileRanks.md) bounding the number of classes on a nonzero label divides $\ell$. The bounds for first offsets concern finite cuts along the orbits. See the [proof outline](all_bases/notes/common/LargeBaseReduction.md).

[An earlier carry](all_bases/notes/rivers/EarlyCuts.md) removes the last two extra positions in [the earlier bound](all_bases/notes/rivers/TwoExtra.md). For $0\le e\le k-(b+1)\log_b k-6b$ and every sufficiently large $k$, all starts below $b^{k-1}$ give at most $\ell$ distinct first positions at or above $b^k$ on each label of period $\ell$, hence at most $m$ in total. For fixed $e$, [short intervals after an arbitrary initial segment](all_bases/notes/rivers/QuadraticWindows.md) bound the distance to a set of visits of this size.

## When the meeting point must also lie below a cutoff

With zero drift, let $E_b(N)$ count the classes of $1,\ldots,N$ under meeting at or below $N$. [Alekseyev's MathOverflow addendum](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516545#516545) proves divergence in base ten. In every base we obtain the [last cutoff with at most a given count](all_bases/notes/rivers/CutoffMaximum.md) and the [leading term for distinct first positions beyond the cutoff](all_bases/notes/rivers/FirstExitDensity.md). With starts through $M$ and meetings allowed through $M+w$, [a lower bound on the required extra distance](all_bases/notes/rivers/CutoffDelay.md) applies in every base. These counts can tend to infinity on a label whose starts all meet when the deadline is removed.

## What is proved in Lean

| Scope | Conclusion | Source |
|---|---|---|
| All bases | All permitted starts meet exactly when $b=2^\alpha+1$. | [Classification](all_bases/lean/Classification.lean) · [Uniform proof](power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex) · [DOI](https://doi.org/10.5281/zenodo.25529970) |
| All bases | The zero label is a single meeting class, consisting exactly of the starts with $m\mid x+e$. | [Zero basin](all_bases/lean/Classification/Basin.lean) · [Proof](zero_cycle/notes/AlignedZero.md) |
| All bases | For sufficiency it is enough to handle pairs with the same nonzero shifted residue modulo $b-1$. | [Alignment and reduction](all_bases/lean/Classification/Cycles.lean) |
| $2\le b\le10$ | The full equivalence holds. | [ThroughTen](all_bases/lean/Classification/ThroughTen.lean) · [Independent specification](all_bases/lean/Audit.lean) |
| $11\le b\le127$ | The full equivalence holds with native arithmetic. | [Through127](all_bases/lean/Classification/Native/Through127.lean) · [Checks](all_bases/lean/check-through127.ps1) |
| $128\le b\le256$ | The full equivalence holds with native arithmetic. | [Through256](all_bases/lean/Classification/Native/Through256.lean) · [Proof guide](all_bases/notes/rivers/LeanThrough256.md) · [Checks](all_bases/lean/check-prehold.ps1) |
| $b\ge257$ | A conditional reduction for nonzero cycles. The hypothesis is independent of drift and initial values. | [Comparison inputs](all_bases/notes/rivers/LeanArbitraryRadix.md) · [Harmonic delay](all_bases/notes/rivers/LeanCrossing.md) · [Checks](all_bases/lean/check-large.ps1) |

For example, in decimal the labels are $(0)$, $(3,6)$ and $(1,2,4,8,7,5)$ modulo 9. Thus two starts meet exactly when $\gcd(x+e,9)=\gcd(y+e,9)$. In base eight the two nonzero cycles modulo 7 are distinct even though both consist entirely of units.

| Base | Number of classes | How to distinguish them | Proof guide |
|---|---:|---|---|
| 2, 3, 5, 9 | 1 | $m=1$ | [Combined argument](all_bases/lean/HANDOFF.md) |
| 4 | 2 | Divisibility of $x+e$ by 3 | [Base four](base04/papers/BaseFour.tex) · [Note 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) |
| 6 | 2 | Divisibility of $x+e$ by 5 | [Note 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) · [Lean guide](base06/notes/LeanSixComplete.md) |
| 7 | 2 | Divisibility of $x+e$ by 3 | [Note 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) · [Lean guide](base07/notes/LeanSevenComplete.md) |
| 8 | 3 | $(0)$, $(1,2,4)$, $(3,6,5)$ modulo 7 | [Note 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) · [Lean guide](base08/notes/LeanSides.md) |
| 10 | 3 | $\gcd(x+e,9)$ | [Base ten](base10/papers/BaseTen.tex) · [Lean guide](base10/notes/LeanDecimalComplete.md) |

## Folders

Each topic keeps its Lean project, manuscripts and notes together in `lean/`, `papers/` and `notes/`, as far as it has them.

| Folder | Contents |
|---|---|
| [all_bases](all_bases/) | Results for arbitrary bases, and the [combined Lean project](all_bases/lean/HANDOFF.md) that proves the classification. It also contains the Lean proofs for bases 6, 7, 8 and 10. |
| [base03](base03/README.md) · [base04](base04/README.md) · [base05](base05/lean/HANDOFF.md) · [base09](base09/README.md) | A separate Lean project for each base, with its manuscript where there is one |
| [base06](base06/notes/) · [base07](base07/notes/) · [base08](base08/notes/) · [base10](base10/notes/) | Hand proofs, Lean proof guides and checks |
| [power_family](power_family/README.md) | Bases $2^\alpha+1$, where all rivers meet |
| [zero_cycle](zero_cycle/README.md) | The class of the zero label in every base |
| [legacy](legacy/README.md) | Superseded arguments |

## Where to start

- **To check the formalized cases**, read the [statement](all_bases/lean/Classification/Statement.lean), the [combined proof](all_bases/lean/Classification/ThroughTen.lean) and the [audit](all_bases/lean/Audit.lean). For the larger range, see [the proof through 256](all_bases/notes/rivers/LeanThrough256.md) and [its verification script](all_bases/lean/check-prehold.ps1). The [verification guide](all_bases/lean/HANDOFF.md) covers the build and axiom checks.
- **To follow the proofs by base**, use the [proof index](PROOF_INDEX.md). The [Korean research map](RESEARCH_MAP.ko.md) traces the decisive arguments and explains what the earlier bounds established.
- **For an alternative approach via ranks**, start with [NaturalRanks](all_bases/notes/rivers/NaturalRanks.md), [RisingEdges](all_bases/notes/rivers/RisingEdges.md) and [RankDensity, §5](all_bases/notes/rivers/RankDensity.md). These hand proofs reduce one sufficient test to a single selected neighboring pair per drift. [Moving pairs](all_bases/notes/rivers/AffineWindows.md) and [digit-sum formulas](all_bases/notes/rivers/DigitSpace.md) restrict how such a pair could depend on the drift. The required frequency of success is open.
- **For the large-base reduction**, see [the three sufficient routes](all_bases/notes/common/LargeBaseReduction.md). They distinguish the first unit-speed exact path from coverage of arbitrary large inputs and identify the comparison still needed. The new arguments are hand proofs with open hypotheses.
- **To reproduce the finite experiment**, use [ExitCertificate, §3](all_bases/notes/rivers/ExitCertificate.md). At drift 256 two integer algorithms agree on 40,832 inputs across bases 2 through 64. The transfer theorem covers an explicit finite range of starts for $0\le e\le255$.
- **For finite-memory questions**, see [invariants at a fixed drift](all_bases/notes/rivers/InvariantMatrix.md) and [selecting a witness as the drift varies](all_bases/notes/rivers/FiniteSelectors.md). The former shows that any invariant computed by a finite automaton on the digits factors through the doubling cycle.
- **For the original reductions**, see the [papers and their verification scripts](all_bases/papers/README.md). The [archive](legacy/README.md) records which earlier arguments were superseded.
