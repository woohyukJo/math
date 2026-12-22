# Digital rivers

This project studies iteration of a number plus its digit sum. Meeting allows the two starting points to take different numbers of steps.

## Reading the results

| Subject | Manuscript and notes | Lean 4 |
|---|---|---|
| A096303 in base two | [One-page summary](original(astra)/improvement_attempts/paper/zenodo/OnePage.pdf) · [Paper](original(astra)/improvement_attempts/paper/zenodo/BinaryDigitalRivers.pdf) · [DOI](https://doi.org/10.5281/zenodo.25450294) | [Statement](lean/Statement.lean) · [Proof](lean/Main.lean) · [Checks](lean/HANDOFF.md) |
| Generalized conjecture | [English overview](generalization/README.md) · [한국어 연구 지도](generalization/RESEARCH_MAP.ko.md) | [Integrated project](generalization/all_bases/lean/HANDOFF.md) · [Axiom reports](generalization/all_bases/lean/axioms.txt) |
| Base eight, all fixed drifts | [Proof of the three-class criterion](generalization/base08/notes/LeanCubic.md) | [Final theorems](generalization/all_bases/lean/Classification/OctalComplete.lean) · [Independent formulation](generalization/all_bases/lean/Audit.lean) |
| Several meeting classes | [Proof index](generalization/PROOF_INDEX.md) · [Octal argument](generalization/base08/notes/EightMeeting.md) · [Decimal argument](generalization/base10/notes/DecimalMeeting.md) | [Theorems and proof dependencies](generalization/all_bases/lean/HANDOFF.md#여러-순환의-합류-판정) |

See the [integrated Lean guide](generalization/all_bases/lean/HANDOFF.md) for the final theorems, intermediate hypotheses and verification commands.

## Citation

The base-two paper is published on Zenodo with its LaTeX source and Lean companion.

> Woohyuk Cho, *Coalescence of binary digital rivers*, version 1, Zenodo, 2026. [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294)

## Workspace

- `original(astra)/` preserves the binary draft. Subsequent revisions are in `improvement_attempts/`.
- `generalization/` contains the active generalized research and formalizations. See the [paper collection](generalization/all_bases/papers/README.md) and the [earlier proof routes](generalization/legacy/README.md).
- `handoff/` and `legacy/` preserve earlier work. The active proofs use the projects in the table.
- Local scratch C programs are under `generalization/tmp/`. Their compiled executables belong in its `bin/` subdirectory. Build caches, scratch executables and original attachments are separate from the proof sources.
