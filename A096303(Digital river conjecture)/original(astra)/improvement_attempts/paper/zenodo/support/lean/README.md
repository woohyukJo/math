# Coalescence of binary digital rivers — companion Lean proof

Woohyuk Cho, Yonsei University. [ORCID 0009-0006-4112-4458](https://orcid.org/0009-0006-4112-4458).

Copyright © 2026 Woohyuk Cho. The code and accompanying project files are
distributed under the [MIT License](LICENSE). The paper and its LaTeX source
are separately licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

The Lean formalization was developed with OpenAI Codex, Anthropic's Claude,
and Google's Gemini. The preprint gives the full disclosure of AI assistance.

The main theorem is `A096303.statement` in `Main.lean`. Read `Statement.lean`
first for the definitions and quantifiers. The proof targets Lean 4.19.0
core. No Mathlib or generated numerical input is required.

## Reproduction

With the indicated Lean toolchain and Lake on the command line, run the following
commands in this directory.

```sh
lake build
lake env lean Check.lean
lake env lean CheckCand.lean
lake env lean Audit.lean
```

Alternatively, `python verify.py` runs these commands using only the Python
standard library and checks that the reported dependencies are among
`propext`, `Classical.choice` and `Quot.sound`. Use Python 3.10 or later.
The Python script is a convenience. Lean checks the proof itself.

`axioms.txt` contains the 83 axiom reports from the source package.
The file `SHA256SUMS` lists file digests so that the archived sources can
be checked for accidental changes after extraction.

## Provenance and scope

The proof modules imported by `Main.lean`, that file itself, and
`CheckCand.lean` are from revision
[9522e7d](https://github.com/woohyukJo/math/commit/9522e7dc1d4ef6551233f483af526b32796328d7)
in the project's `A096303(Digital river conjecture)/lean/` directory.
The archive omits four separate exploratory modules. Its Lake configuration
only builds the dependency closure of the main proof. The new `Check.lean`
prints the public definitions and checks the final theorem.
Some preserved module comments refer to the development repository.
In particular, its optional precompilation setting is unnecessary here.

`Audit.lean` is an additional interface for this edition. It defines a binary
digit sum by its equations at zero, even and odd arguments, and an orbit by
forward recursion. It verifies that a digit sum exists, proves uniqueness,
and derives both common tails and existence of the first joining time.
The independent visit counts may be different. The estimates on the location of
a common point and on joining time are proved in the paper only.
