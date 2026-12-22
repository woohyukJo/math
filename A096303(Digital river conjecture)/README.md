# Digital rivers

This project studies iteration of a number plus its digit sum. Meeting allows the two starting points to take different numbers of steps.

## Reading the results

| Subject | Manuscript and notes | Lean 4 |
|---|---|---|
| A096303 in base two | [One-page summary](original(astra)/improvement_attempts/paper/zenodo/OnePage.pdf) · [Paper](original(astra)/improvement_attempts/paper/zenodo/BinaryDigitalRivers.pdf) · [DOI](https://doi.org/10.5281/zenodo.25450294) | [Statement](lean/Statement.lean) · [Proof](lean/Main.lean) · [Checks](lean/HANDOFF.md) |
| Generalized conjecture | [English overview](generalization/README.md) · [한국어 연구 지도](generalization/RESEARCH_MAP.ko.md) | [Integrated project](generalization/classification/lean/HANDOFF.md) · [Axiom reports](generalization/classification/lean/axioms.txt) |
| Base eight, all fixed drifts | [Proof of the three-class criterion](generalization/phase_cycles/LeanCubic.md) | [Final theorems](generalization/classification/lean/Classification/OctalComplete.lean) · [Independent formulation](generalization/classification/lean/Audit.lean) |
| Several meeting classes | [Proof index](generalization/phase_cycles/README.md) · [Octal argument](generalization/phase_cycles/EightMeeting.md) · [Decimal argument](generalization/phase_cycles/DecimalMeeting.md) | [Statements and remaining hypotheses](generalization/classification/lean/HANDOFF.md#여러-순환의-합류-판정) |

The integrated project uses relative dependencies on the individual radix projects. Build it from `generalization/classification/lean` with `./check.ps1`. A successful audit includes conditional theorems. Check their hypotheses in the source before using a result as an unconditional classification.

## Citation

The base-two paper is published on Zenodo with its LaTeX source and Lean companion.

> Woohyuk Cho, *Coalescence of binary digital rivers*, version 1, Zenodo, 2026. [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294)

## Workspace

- `original(astra)/` preserves the binary draft. Subsequent revisions are in `improvement_attempts/`.
- `generalization/` contains the active generalized research and formalizations. Each published calculation in the notes links to its own verifier where available.
- `handoff/` and `legacy/` preserve earlier work. The active proofs use the projects in the table.
- Local scratch C programs are under `generalization/phase_cycles/tmp/`. Their compiled executables belong in its `bin/` subdirectory. Build caches, scratch executables and original attachments are separate from the proof sources.
