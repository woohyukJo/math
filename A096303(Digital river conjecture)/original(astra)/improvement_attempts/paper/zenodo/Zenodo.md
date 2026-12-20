# Coalescence of binary digital rivers

## Files for the record

| File | Purpose |
|---|---|
| [BinaryDigitalRivers.pdf](BinaryDigitalRivers.pdf) | English preprint. Select this as the default preview. |
| [OnePage.pdf](OnePage.pdf) | Optional one-page summary with the result, proof idea, and quantitative bounds. |
| [BinaryDigitalRivers.tex](BinaryDigitalRivers.tex) | Complete LaTeX source, including the bibliography. |
| [A096303-Lean.zip](A096303-Lean.zip) | Standalone Lean project, verification instructions, axiom reports and file digests. |

## Suggested metadata

| Field | Value |
|---|---|
| Resource type | Publication / Preprint |
| Title | Coalescence of binary digital rivers |
| Family name | Cho |
| Given name | Woohyuk |
| Affiliation | Yonsei University |
| ORCID | [0009-0006-4112-4458](https://orcid.org/0009-0006-4112-4458) |
| Language | English |
| Version | 1 |
| License for manuscript, summary and TeX | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) |
| License for software | [MIT](https://opensource.org/license/mit) |
| Manuscript date | 20 December 2026 |
| MSC 2020 | 11A63 (primary), 11B37, 68V20 |
| Keywords | Binary digit sum, digital rivers, digitaddition, orbit intersection, OEIS A096303, Lean 4 |
| Related material | [A096303](https://oeis.org/A096303), [A010062](https://oeis.org/A010062), [Lean source revision](https://github.com/woohyukJo/math/commit/9522e7dc1d4ef6551233f483af526b32796328d7) |

## Description

Let s(n) count the ones in the binary expansion of n. We prove that every positive orbit of F(n) = n + s(n) meets the orbit of 1, settling the conjecture in OEIS A096303. We place three consecutive intervals with prescribed prefix digit sums. In the first two, a comparison with the diagonal brings the orbits close to a common boundary. In the third, a recurrence on signed displacements contains a copy of itself at a smaller bit length. A five-step identity gives the initial case.

For any fixed nonnegative integer b, the orbits of n ↦ n + s(n) + b starting in [1, X] visit a common point within O_b(X log log X / √log X) of X. The first joining time in A096303 is O(n log log n / (log n)^(3/2)).

The accompanying Lean 4.19.0 project verifies qualitative coalescence, the common-tail property and existence of a least joining time. The quantitative estimates are proved in the manuscript.

**Disclosure of AI assistance.** OpenAI language models generated and refined mathematical arguments, wrote Python code, and assisted with the literature search and drafting. The Lean formalization was developed with OpenAI Codex, Anthropic's Claude, and Google's Gemini. The author is responsible for the manuscript and accompanying code.

The paper, one-page summary and LaTeX source are licensed under CC BY 4.0. The accompanying code is licensed under MIT.

## Deposit notes

The record is prepared locally. No DOI has been assigned. Use the actual publication date when depositing. If a DOI is reserved, it may be added to the manuscript before publication. The preprint includes the author's public contact address.

Specify both licenses in the record. The manuscript, summary and LaTeX source are released under Creative Commons Attribution 4.0 International (CC BY 4.0). The accompanying software is released under the MIT License. This is a file-specific allocation, with no choice between the two licenses for a given file. See [LICENSE.md](LICENSE.md).

Include the disclosure in the record description. Zenodo asks that substantive AI use be described there and that the work have a verifiable basis in research by its authors. Before submission, confirm the description against the actual human and AI contributions and check the claims and references. A successful Lean build establishes the formal statements only.

See Zenodo's [generative AI policy](https://support.zenodo.org/help/en-gb/13-policies/227-what-is-your-usage-policy-for-generative-ai-for-depositors), [upload guidance](https://help.zenodo.org/docs/deposit/create-new-upload/), [DOI reservation](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) and [licenses and rights](https://help.zenodo.org/docs/deposit/describe-records/licenses/).

## Local reproduction

Compile the source with `tectonic BinaryDigitalRivers.tex`, or run pdfLaTeX twice. All references are typeset from the same file. No external figures, stylesheets or bibliography databases are required beyond the standard LaTeX packages listed in the preamble. To regenerate the summary from the same source, run `python support/summary.py` and `tectonic tmp/OnePage.tex`. The marker `END_ONE_PAGE` separates the summary from the rest of the proof.

To verify the mathematics in the archive, unpack `A096303-Lean.zip` and follow the enclosed README. The scripts in `support/` are maintainers' tools for assembling that archive from the pinned project revision. They are unnecessary for reviewing or verifying the deposited files.
