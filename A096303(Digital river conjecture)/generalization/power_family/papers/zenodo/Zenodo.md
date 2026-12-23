# Digital rivers one above a power of two

Published on Zenodo as [doi:10.5281/zenodo.25529970](https://doi.org/10.5281/zenodo.25529970).

## Files for the record

| File | Purpose |
|---|---|
| [DigitalRiversOneAboveAPowerOfTwo.pdf](DigitalRiversOneAboveAPowerOfTwo.pdf) | Main preprint: every radix 2^α+1 with α ≥ 4. Select this as the default preview. |
| [Ternary.pdf](Ternary.pdf) | Companion manuscript *Coalescence of ternary digital rivers* (radix 3). |
| [BaseNine.pdf](BaseNine.pdf) | Companion manuscript *Coalescence of digital rivers in base nine* (radix 9). |
| [DigitalRiversOneAboveAPowerOfTwo.tex](DigitalRiversOneAboveAPowerOfTwo.tex), [Ternary.tex](Ternary.tex), [BaseNine.tex](BaseNine.tex) | Complete LaTeX sources. |
| DigitalRivers-Companion.zip | Lean 4 proofs (including radix 5 and the classification of radices with one river), Python checks, axiom audit and file digests. |

## Suggested metadata

| Field | Value |
|---|---|
| Title | Digital rivers one above a power of two |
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
| Manuscript date | 20 December 2026 |
| Keywords | Digit sum, digital rivers, digitaddition, orbit intersection, radix 2^α+1, OEIS A096303, Lean 4 |
| Related material | Continues [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294) (binary case); [A096303](https://oeis.org/A096303), [A010062](https://oeis.org/A010062); [source revision](https://github.com/woohyukJo/math/commit/7be21bab46d28418ab0d526df5b6eb7d6670b43f) |

## Description

Let s_b(n) be the sum of the base-b digits of n and fix an integer e ≥ 0. We prove that in every radix b = 2^α+1 with α ≥ 4 all positive orbits of n ↦ n + s_b(n) + e meet. The phase of a comparison trajectory is forced by its clock after log₂(b−1) steps, and within a fixed phase the digit-sum map is monotone below b³. From this we derive forward and reverse barriers, an endpoint estimate for a trajectory below the diagonal, and a short synchronizing word; two intermediate descents bridge the initial word to the asymptotic regime. No precomputed trajectory table is used.

Together with the binary case, the companion manuscripts on radices 3 and 9 included in this record, and a Lean proof for radix 5, this shows that the radices in which all orbits meet are exactly b = 2^α+1. A further proposition locates a common point of the orbits starting below X within O(X log log X / (log X)^{1/(b−1)}) of X.

The accompanying Lean 4.19.0 project verifies the uniform theorem, the four small radices and the classification of radices with a single river.

**Disclosure of AI assistance.** OpenAI language models, including Codex, and Anthropic's Claude developed and refined mathematical arguments, wrote the Lean formalization and the Python checks, and drafted the manuscripts. The author is responsible for the manuscripts and accompanying code.

The manuscripts and LaTeX sources are licensed under CC BY 4.0. The accompanying code is licensed under MIT.

## Deposit notes

The record is prepared locally. No DOI has been assigned. Use the actual publication date when depositing. The manuscripts include the author's public contact address.

**Confirm the AI disclosure before submission.** It is a draft. Adjust it to the actual human and AI contributions. Zenodo asks that substantive AI use be described in the record description and that the work have a verifiable basis in research by its authors. A successful Lean build establishes the formal statements only.

Specify both licenses in the record. The manuscripts and LaTeX sources are released under CC BY 4.0, the companion archive under the MIT License. See [LICENSE.md](LICENSE.md).

The same companion archive serves both preprints of this series, *Digital rivers one above a power of two* and *Digital rivers in bases four, six, seven and eight*. If one record is published first, its DOI may be added to the related identifiers of the other.

See Zenodo's [generative AI policy](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors), [upload guidance](https://help.zenodo.org/docs/deposit/create-new-upload/) and [licenses and rights](https://help.zenodo.org/docs/deposit/describe-records/licenses/).

## Local reproduction

Compile each source with `tectonic <file>.tex`, or run pdfLaTeX twice. Each source is a single file with its bibliography. To verify the mathematics, unpack `DigitalRivers-Companion.zip` and follow its README. The archive is assembled by `generalization/all_bases/companion/build_archive.py` in the repository.
