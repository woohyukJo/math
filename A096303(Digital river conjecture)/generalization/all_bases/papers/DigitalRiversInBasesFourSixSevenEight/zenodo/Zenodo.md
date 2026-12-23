# Digital rivers in bases four, six, seven and eight

Published on Zenodo as [doi:10.5281/zenodo.25530759](https://doi.org/10.5281/zenodo.25530759).

## Files for the record

| File | Purpose |
|---|---|
| [DigitalRiversInBasesFourSixSevenEight.pdf](DigitalRiversInBasesFourSixSevenEight.pdf) | English preprint. Select this as the default preview. |
| [DigitalRiversInBasesFourSixSevenEight.tex](DigitalRiversInBasesFourSixSevenEight.tex) | Complete LaTeX source in one file, including the bibliography. |
| DigitalRivers-Companion.zip | Lean 4 proofs, the Python driver of all finite checks with its certificate scripts, axiom audit and file digests. |

## Suggested metadata

| Field | Value |
|---|---|
| Title | Digital rivers in bases four, six, seven and eight |
| Resource type | Publication / Preprint |
| Family name | Cho |
| Given name | Woohyuk |
| Affiliation | Yonsei University |
| ORCID | [0009-0006-4112-4458](https://orcid.org/0009-0006-4112-4458) |
| Language | English |
| Version | 1 |
| License for manuscripts and TeX | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| License for software | [MIT](https://opensource.org/license/mit) |
| MSC 2020 | 11A63 (primary), 11B37, 68V20 |
| Manuscript date | 22 December 2026 |
| Keywords | Digit sum, digital rivers, digitaddition, orbit intersection, doubling cycles, OEIS A096303, Lean 4 |
| Related material | Continues [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294) (binary case); companion preprint *Digital rivers one above a power of two*; [source revision](https://github.com/woohyukJo/math/commit/7be21bab46d28418ab0d526df5b6eb7d6670b43f) |

## Description

Let s_b(n) be the sum of the base-b digits of n, fix an integer e ≥ 0, and write b−1 = 2^α m with m odd. The residue of x+e modulo m doubles at every step of n ↦ n + s_b(n) + e, so its doubling cycle is an invariant of the orbit. We prove that for b = 4, 6, 7, 8 two orbits meet exactly when these cycles agree. Bases four, six and seven have two rivers and base eight has three.

Orbits with the same label but different residues can only meet after different numbers of steps. The proofs create this delay with rows of length b^h in which one step advances almost exactly one row: lower bounds force a repetition of a row, upper bounds exclude it, and a final carry or a signed recurrence merges the remaining trajectories. The common tools — reverse comparisons, calm words, an aligned lower bound, prices of cells and signed rows — are stated once for a general base. Every finite computation is stated in the text and recomputed by an accompanying Python driver (49 checks).

The accompanying Lean 4.19.0 project verifies the classification for every base from 2 to 10, including these four bases.

**Disclosure of AI assistance.** OpenAI language models, including Codex, and Anthropic's Claude developed and refined mathematical arguments, wrote the Lean formalization and the Python checks, and drafted the manuscripts. The author is responsible for the manuscripts and accompanying code.

The manuscript and LaTeX source are licensed under CC BY 4.0. The accompanying code is licensed under MIT.

## Deposit notes

The record is prepared locally. No DOI has been assigned. Use the actual publication date when depositing. The manuscripts include the author's public contact address.

**Confirm the AI disclosure before submission.** It is a draft. Adjust it to the actual human and AI contributions. Zenodo asks that substantive AI use be described in the record description and that the work have a verifiable basis in research by its authors. A successful Lean build establishes the formal statements only.

Specify both licenses in the record. The manuscripts and LaTeX sources are released under CC BY 4.0, the companion archive under the MIT License. See [LICENSE.md](LICENSE.md).

The same companion archive serves both preprints of this series, *Digital rivers one above a power of two* and *Digital rivers in bases four, six, seven and eight*. If one record is published first, its DOI may be added to the related identifiers of the other.

See Zenodo's [generative AI policy](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors), [upload guidance](https://help.zenodo.org/docs/deposit/create-new-upload/) and [licenses and rights](https://help.zenodo.org/docs/deposit/describe-records/licenses/).

## Local reproduction

Compile each source with `tectonic <file>.tex`, or run pdfLaTeX twice. Each source is a single file with its bibliography. To verify the mathematics, unpack `DigitalRivers-Companion.zip` and follow its README. The archive is assembled by `generalization/all_bases/companion/build_archive.py` in the repository.
