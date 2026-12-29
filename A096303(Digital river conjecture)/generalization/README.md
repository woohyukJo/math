# Generalized digital rivers

**[A proof candidate covers every integer base](all_bases/notes/rivers/AllBases.md)** and every fixed nonnegative integer drift. Two permitted starts meet exactly when their shifted residues belong to the same doubling cycle modulo the odd part of $b-1$. The proof combines [bases 2 to 127](all_bases/notes/rivers/SmallBases.md) and [every base from 128](all_bases/notes/rivers/From128.md). It uses finite integer and rational certificates. The classification through base ten is formalized in Lean. The general proof has not been formalized.

For [bases from $2^{16}$](all_bases/notes/rivers/LightLaunch.md) the [phase calculation](all_bases/notes/comparison/DirectionalGrid.md) keeps separate upper and lower errors. At the 743 remaining combinations of radix and representative the same grid generates 1,044 oriented word tests. A quadratic moment of the phases and the directional error determine their parameters. The comparisons use the [same row bounds](all_bases/notes/rivers/RowBarriers.md) as the middle interval.

The [middle interval from 257 through 65,535](all_bases/notes/rivers/MatchedRows.md) has 2,810,092 nonzero labels. Of these, 159,192 use [short periods](all_bases/notes/rivers/ShortPeriodBand.md) and 2,650,333 pass the [common test](all_bases/notes/rivers/WordEntrance.md). The [remaining 567 labels](all_bases/notes/rivers/row_prices.txt) have individual certificates. The [word argument](all_bases/notes/rivers/RowBarriers.md) treats arbitrarily large carries.

The [hand proof with finite certificates for bases 128 through 256](all_bases/notes/rivers/FullBand.md) treats all 742 nonzero labels in that interval. Its verification covers finite comparison inequalities, with the passage to unbounded starting values and drifts supplied by the proof. The [zero label](zero_cycle/notes/AlignedZero.md) has a separate argument valid at every base. The interval result is not formalized in Lean.

The [small-base inventory](all_bases/notes/rivers/verify_small_bases.py) checks that the five lists cover all 400 nonzero cycles from 11 to 127 exactly once. [One entrance theorem](all_bases/notes/rivers/EntranceChain.md) uses the five sets of comparison data. [OrbitWindows](all_bases/notes/rivers/OrbitWindows.md) follows the early reachable states for an extra digit when necessary and uses one lower word per group. [CenteredCells](all_bases/notes/rivers/CenteredCells.md) takes inverse images on both sides of an arbitrarily high carry. [MissedCell](all_bases/notes/rivers/MissedCell.md) propagates a deficit at one power to all larger powers.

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

- **To check the formalized cases**, read the [statement](all_bases/lean/Classification/Statement.lean), the [combined proof](all_bases/lean/Classification/ThroughTen.lean) and the [audit](all_bases/lean/Audit.lean). The [verification guide](all_bases/lean/HANDOFF.md) covers the build and axiom checks.
- **To follow the proofs by base**, use the [proof index](PROOF_INDEX.md). The [Korean research map](RESEARCH_MAP.ko.md) traces the decisive arguments and explains what the earlier bounds established.
- **For an alternative approach via ranks**, start with [NaturalRanks](all_bases/notes/rivers/NaturalRanks.md), [RisingEdges](all_bases/notes/rivers/RisingEdges.md) and [RankDensity, §5](all_bases/notes/rivers/RankDensity.md). These hand proofs reduce one sufficient test to a single selected neighboring pair per drift. [Moving pairs](all_bases/notes/rivers/AffineWindows.md) and [digit-sum formulas](all_bases/notes/rivers/DigitSpace.md) restrict how such a pair could depend on the drift. The required frequency of success is open.
- **For the large-base reduction**, see [the three sufficient routes](all_bases/notes/common/LargeBaseReduction.md). They distinguish the first unit-speed exact path from coverage of arbitrary large inputs and identify the comparison still needed. The new arguments are hand proofs with open hypotheses.
- **To reproduce the finite experiment**, use [ExitCertificate, §3](all_bases/notes/rivers/ExitCertificate.md). At drift 256 two integer algorithms agree on 40,832 inputs across bases 2 through 64. The transfer theorem covers an explicit finite range of starts for $0\le e\le255$.
- **For finite-memory questions**, see [invariants at a fixed drift](all_bases/notes/rivers/InvariantMatrix.md) and [selecting a witness as the drift varies](all_bases/notes/rivers/FiniteSelectors.md). The former shows that any invariant computed by a finite automaton on the digits factors through the doubling cycle.
- **For the original reductions**, see the [papers and their verification scripts](all_bases/papers/README.md). The [archive](legacy/README.md) records which earlier arguments were superseded.
