# Generalized digital rivers

**The meeting criterion is proved in Lean for bases 2 through 10, for every nonnegative drift and every permitted pair of starts.** The criterion for arbitrary bases remains open.

[한국어 연구 지도](RESEARCH_MAP.ko.md) · [Proof and research index](notes/README.md) · [Papers](papers/README.md) · [Lean build and checks](classification/lean/HANDOFF.md)

## The question

In base $b\ge2$, write $s_b(x)$ for the digit sum. Fix an integer $e\ge0$ and iterate

$$
T_e(x)=x+s_b(x)+e,\qquad x\ge0,\quad x+e>0.
$$

Two starts meet if $T_e^i(x)=T_e^j(y)$ for some nonnegative integers $i,j$. The counts may differ. The ordinary digital river has $e=0$.

Factor $b-1=2^\alpha m$ with $m$ odd. Call $x+e\bmod m$ the **phase** of $x$ and its cycle under doubling the **label**. The conjecture says that two starts meet exactly when their labels agree. Necessity follows from $T_e(x)+e\equiv2(x+e)\pmod{b-1}$.

## What is proved in Lean

| Scope | Conclusion | Source |
|---|---|---|
| All bases | All permitted starts meet exactly when $b=2^\alpha+1$. | [Classification](classification/lean/Classification.lean) · [Uniform proof](power_family/GDRC_03.tex) |
| All bases | The zero label is a single meeting class, consisting exactly of the starts with $m\mid x+e$. | [Zero basin](classification/lean/Classification/Basin.lean) · [Proof](zero_cycle/AlignedZero.md) |
| All bases | For sufficiency it is enough to handle pairs with the same nonzero shifted residue modulo $b-1$. | [Alignment and reduction](classification/lean/Classification/Cycles.lean) |
| $2\le b\le10$ | The full equivalence holds. | [ThroughTen](classification/lean/Classification/ThroughTen.lean) · [Independent specification](classification/lean/Audit.lean) |

For example, in decimal the labels are $(0)$, $(3,6)$ and $(1,2,4,8,7,5)$ modulo 9. Thus two starts meet exactly when $\gcd(x+e,9)=\gcd(y+e,9)$. In base eight the two nonzero cycles modulo 7 are distinct even though both consist entirely of units.

| Base | Number of classes | How to distinguish them | Proof guide |
|---|---:|---|---|
| 2, 3, 5, 9 | 1 | $m=1$ | [Combined argument](classification/lean/HANDOFF.md) |
| 4 | 2 | Divisibility of $x+e$ by 3 | [Base four](사진법/stride_two/BaseFour.tex) |
| 6 | 2 | Divisibility of $x+e$ by 5 | [Base six](notes/base06/LeanSixComplete.md) |
| 7 | 2 | Divisibility of $x+e$ by 3 | [Base seven](notes/base07/LeanSevenComplete.md) |
| 8 | 3 | $(0)$, $(1,2,4)$, $(3,6,5)$ modulo 7 | [Base eight](notes/base08/LeanCubic.md) |
| 10 | 3 | $\gcd(x+e,9)$ | [Decimal](notes/base10/LeanDecimalComplete.md) |

## Where to start

- **To check the theorem**, read the [statement](classification/lean/Classification/Statement.lean), the [combined proof](classification/lean/Classification/ThroughTen.lean) and the [audit](classification/lean/Audit.lean). The [verification guide](classification/lean/HANDOFF.md) covers the build and axiom checks.
- **To follow the proofs by base**, use the [proof index](notes/README.md). The [Korean research map](RESEARCH_MAP.ko.md) traces the decisive arguments and explains what the earlier bounds established.
- **To work on arbitrary bases**, start with [NaturalRanks](notes/all_bases/rivers/NaturalRanks.md), [RisingEdges](notes/all_bases/rivers/RisingEdges.md) and [RankDensity, §5](notes/all_bases/rivers/RankDensity.md). These hand proofs reduce one sufficient test to a single selected neighboring pair per drift. [Moving pairs](notes/all_bases/rivers/AffineWindows.md) and [digit-sum formulas](notes/all_bases/rivers/DigitSpace.md) restrict how such a pair could depend on the drift. The required frequency of success is open.
- **To reproduce the finite experiment**, use [ExitCertificate, §3](notes/all_bases/rivers/ExitCertificate.md). At drift 256 two integer algorithms agree on 40,832 inputs across bases 2 through 64. The transfer theorem covers an explicit finite range of starts for $0\le e\le255$.
- **For finite-memory questions**, see [invariants at a fixed drift](notes/all_bases/rivers/InvariantMatrix.md) and [selecting a witness as the drift varies](notes/all_bases/rivers/FiniteSelectors.md). The former shows that any invariant computed by a finite automaton on the digits factors through the doubling cycle.
- **For the original reductions**, see the [papers and their verification scripts](papers/README.md). The [archive](legacy/README.md) records which earlier arguments were superseded.
