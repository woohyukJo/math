# Exactly three digital rivers in base ten

## Files for the record

| File | Purpose |
|---|---|
| [BaseTen.pdf](BaseTen.pdf) | English preprint. Select this as the default preview. |
| [BaseTen.tex](BaseTen.tex) | Complete LaTeX source in one file, including the bibliography. |
| [verify.py](verify.py) | Recomputes every finite statement of the manuscript in twelve tests (Python 3.10+, standard library, about five seconds). |
| DigitalRivers-Companion.zip | Lean 4 proofs, including the formal proof of the decimal classification, axiom audit and file digests. |

## Suggested metadata

| Field | Value |
|---|---|
| Title | Exactly three digital rivers in base ten |
| Resource type | Publication / Preprint |
| Family name | Cho |
| Given name | Woohyuk |
| Affiliation | Yonsei University |
| ORCID | [0009-0006-4112-4458](https://orcid.org/0009-0006-4112-4458) |
| Language | English |
| Version | 1 |
| License for manuscript and TeX | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| License for software | [MIT](https://opensource.org/license/mit) |
| MSC 2020 | 11A63 (primary), 11B37, 68V20 |
| Manuscript date | 22 December 2026 |
| Keywords | Digit sum, digital rivers, digitaddition, orbit intersection, base ten, OEIS A096303, Lean 4 |
| Related material | Continues [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294) (binary case); companion preprints [doi:10.5281/zenodo.25529970](https://doi.org/10.5281/zenodo.25529970) (radices 2^α+1) and [doi:10.5281/zenodo.25530759](https://doi.org/10.5281/zenodo.25530759) (bases 4, 6, 7, 8); [A096303](https://oeis.org/A096303), [A010062](https://oeis.org/A010062); [source revision](https://github.com/woohyukJo/math/commit/7be21bab46d28418ab0d526df5b6eb7d6670b43f) |

## Description

Repeatedly add to a positive integer the sum of its decimal digits. We prove that two such orbits intersect if and only if their starting points have the same greatest common divisor with 9. Hence there are exactly three classes, those of 1, 3 and 9. The same criterion holds, with x+e in place of x, for the map x ↦ x + s(x) + e with any fixed integer e ≥ 0.

The residues prime to 3 are treated by following an orbit through four long blocks; an inequality for weighted sums over digits delays its passage through certain rows. The residues 3 and 6 are treated by a signed recurrence and an induction over a tower of powers of ten. The class of the multiples of 9 is the zero cycle, proved in every radix in an earlier note. Every finite computation is stated in the text and recomputed by the accompanying program verify.py.

The accompanying Lean 4.19.0 project contains a formal proof of the theorem, including the zero cycle. It follows the same strategy with some different constants.

**Disclosure of AI assistance.** OpenAI language models, including Codex, and Anthropic's Claude developed and refined mathematical arguments, wrote the Lean formalization and the Python checks, and drafted the manuscript. The author is responsible for the manuscript and accompanying code.

The manuscript and LaTeX source are licensed under CC BY 4.0. The accompanying code is licensed under MIT.

## Deposit notes

The record is prepared locally. No DOI has been assigned. Use the actual publication date when depositing. The manuscript includes the author's public contact address.

**Confirm the AI disclosure before submission.** It is a draft. Adjust it to the actual human and AI contributions. Zenodo asks that substantive AI use be described in the record description and that the work have a verifiable basis in research by its authors. A successful Lean build establishes the formal statements only.

Specify both licenses in the record. See [LICENSE.md](LICENSE.md).

`DigitalRivers-Companion.zip` is the same archive as in the records of the two companion preprints.

See Zenodo's [generative AI policy](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors), [upload guidance](https://help.zenodo.org/docs/deposit/create-new-upload/) and [licenses and rights](https://help.zenodo.org/docs/deposit/describe-records/licenses/).

## Local reproduction

Compile with `tectonic BaseTen.tex`, or run pdfLaTeX twice. Run `python -B verify.py` with assertions enabled. To verify the Lean proof, unpack `DigitalRivers-Companion.zip` and follow its README; the decimal theorems are `Classification.decimalIff`, `Classification.decimalCount` and `Classification.decimalRepresentative` in `generalization/all_bases/lean/Classification/Decimal/Complete.lean`.
