# Generalized digital rivers

Each topic has its own folder: one per base (`base03/` … `base10/`), `power_family/`
(bases $2^\alpha+1$), `zero_cycle/` (the river of zero in every base) and `all_bases/`
(results for arbitrary bases and the combined classification). Inside a topic:

- `lean/`: a Lake project, Lean 4.19.0 core only. `all_bases/lean` combines the others through relative paths.
  Bases six, seven, eight and ten have no project of their own. Their modules are in `all_bases/lean/Classification/`.
- `papers/`: manuscripts with their PDFs and verification scripts.
- `notes/`: English mathematical notes with small reproducible examples or tests.

`legacy/` holds superseded arguments and `tmp/` is local scratch, ignored by git.
List new notes in `PROOF_INDEX.md`.

Separate numerical pilots, rigorously checked finite hypotheses and arguments over
unbounded radices. Keep the individual radix projects independent.
A full build of `all_bases/lean` needs `LEAN_NUM_THREADS` of 3 or less on a 32 GB machine.
