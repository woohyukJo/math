# Digital rivers — companion archive

Lean 4 proofs and Python checks for the preprints

- *Digital rivers one above a power of two* (bases 2^α+1), with the companion manuscripts on
  bases three and nine;
- *Digital rivers in bases four, six, seven and eight*.

Woohyuk Cho, 2026. The sources are taken unchanged from revision
`7be21bab46d28418ab0d526df5b6eb7d6670b43f` of <https://github.com/woohyukJo/math>,
where the folder `A096303` is named `A096303(Digital river conjecture)`. `SHA256SUMS` lists every file.

## Contents

| Folder (under `A096303/`) | Content |
|---|---|
| `lean/` | Binary project (A096303), used for base two |
| `generalization/base03/lean`, `base04/lean`, `base05/lean`, `base09/lean` | Individual bases |
| `generalization/power_family/lean` | Uniform theorem for b = 2^α+1, α ≥ 4 |
| `generalization/zero_cycle/lean` | The class of the zero residue in every base |
| `generalization/all_bases/lean` | Combined classification for 2 ≤ b ≤ 10, including bases 6, 7, 8 and 10 |
| `generalization/base06/notes`, `base07/notes`, `base08/notes` | Certificate scripts cited in the base 4–8 preprint |
| `generalization/all_bases/papers/DigitalRiversInBasesFourSixSevenEight/checks` | Driver of all finite checks of the base 4–8 preprint |

## Lean

Install [elan](https://github.com/leanprover/elan); the toolchain `leanprover/lean4:v4.19.0` is selected by the
`lean-toolchain` files. Only the Lean core library is used. Then run

```sh
python audit.py                 # builds generalization/all_bases/lean and audits 1500 axiom reports
python audit.py power_family    # the uniform theorem alone, 25 reports
```

`audit.py` takes the expected reports and declarations from the project's `check.ps1` (the same criteria in
PowerShell) and accepts only `propext`, `Classical.choice` and `Quot.sound`. A full build of `all_bases/lean`
takes a while; use `LEAN_NUM_THREADS=3` on a machine with 32 GB. `AUDIT.txt` is the output of `check.ps1`
for this revision.

Main statements: `Classification.throughTen` (criterion for 2 ≤ b ≤ 10), `Classification.classification`
(bases with one class are exactly 2^α+1), `PowerFamily.statement`, and the independent restatements in
`all_bases/lean/Audit.lean` and `power_family/lean/Audit.lean`.

## Python checks

With Python 3.10 or later and assertions enabled, no packages:

```sh
cd A096303/generalization/all_bases/papers/DigitalRiversInBasesFourSixSevenEight
python checks/verify.py
```

It runs 49 checks in about twenty seconds. `generalization/power_family/papers/verify.py` holds optional
regression tests; the uniform proof does not use them.

## License

MIT, see `LICENSE`. The preprints themselves are licensed separately under CC BY 4.0.
