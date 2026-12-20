# Generalized digital rivers

For a base $b\ge2$ let $s_b(x)$ be the digit sum and let
$$
 T_e(x)=x+s_b(x)+e,\qquad e\ge0,\quad x\ge0,\quad x+e>0 .
$$
Two starts meet if some forward iterates agree. The iteration counts may differ. Write $b-1=2^\alpha m$ with $m$ odd. The general conjecture asks whether meeting is equivalent to $x+e$ and $y+e$ lying in the same cycle of doubling modulo $m$. The usual river has $e=0$.

## Results and scope

| Question | Status | Starting point |
|---|---|---|
| When do all permitted starts meet? | Exactly for $m=1$, for every fixed $e$. Formalized in Lean. | [Uniform argument](power_family/GDRC_03.tex) and [integrated statements](classification/lean/HANDOFF.md) |
| Which starts meet the zero label? | Exactly those with $m\mid x+e$. Formalized in Lean. | [Zero-cycle argument](zero_cycle/AlignedZero.md) and [integrated theorem](classification/lean/Classification/Basin.lean) |
| What happens in base four? | Exactly two classes, distinguished by $3\mid x+e$. Formalized in Lean. | [Base-four argument](사진법/stride_two/BaseFour.tex) |
| How many classes in bases six and seven? | Between two and three in each. The two arguments have different verification status. | [Base six](phase_cycles/SixSigned.md) and [base seven](phase_cycles/Seven.md) |
| How many classes in decimal? | Between three and five. The shifted residues 3 and 6 modulo 9 form one class. The six units have at most three classes. Hand proofs for review. | [Residues 3 and 6](phase_cycles/DecimalThree.md) and [unit pairs](phase_cycles/DecimalPairs.md) |

The general equivalence remains open. Failure of universal coalescence when $m>1$ follows already from the modular obstruction. The unresolved direction requires proving sufficiency **within** each nonzero label.

## Reading the project

* [Note 01](GDRC_01.tex) develops the drift reduction, automatic invariants and prefix tests. [Note 02](uniform/GDRC_02.tex) contains the reverse comparison and earlier base-four and base-five results.
* The individual projects include [base three](삼진법/README.md), [base four](사진법/README.md), [base five](오진법/lean/HANDOFF.md) and [base nine](구진법/README.md). The [classification project](classification/lean/HANDOFF.md) records the scope of the combined Lean results.
* The [nonzero-cycle research guide](phase_cycles/README.md) distinguishes the current meeting proofs from conditional reductions and comparison results in growing bases. It lists the intermediate lemmas needed for each proof.
