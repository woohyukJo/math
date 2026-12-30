# Proof of the Generalized Digital River Conjecture

**Coalescence of Digital Rivers in Arbitrary Bases**

**Woohyuk Cho** · Yonsei University · [ORCID 0009-0006-4112-4458](https://orcid.org/0009-0006-4112-4458) · [woosng753@gmail.com](mailto:woosng753@gmail.com)

[English preprint](MeetingInEveryBase.pdf) · [LaTeX source](MeetingInEveryBase.tex) · [Licenses](LICENSE.md) · [Pinned proof index](https://github.com/woohyukJo/math/blob/ac85c3327db67b8e487bab84660099260d3f369d/A096303(Digital%20river%20conjecture)/generalization/PROOF_INDEX.md)

For a fixed integer base $b\ge2$ and drift $e\ge0$, put $T_e(x)=x+s_b(x)+e$. For $x,y\ge0$ with $x+e,y+e>0$, the proposed criterion for an intersection at possibly different times is

$$
x+e\equiv 2^k(y+e)\pmod m\quad\text{for some }0\le k<m,
\qquad m=\text{odd part of } b-1.
$$

The paper gives a computer-assisted proof candidate. Its mathematical supplement and finite checks are part of the argument. Lean proves the classification through base ten and the zero class at all bases. It also proves several general ingredients. The all-base equivalence is still awaiting a complete formal proof. Appendix D distinguishes kernel checks, native evaluation and external computations.

## Reading the paper

| Question | Where to start |
|---|---|
| What is the invariant and what does it predict? | Page 1 and Sections 1 and 10. |
| What makes a finite merger possible? | Sections 2 and 3 and Appendix A. The placement is chosen for the entire finite list. |
| Why must a path enter the list? | Sections 4–6 and Appendices B–C. The obstruction is a sequence of clock repetitions in consecutive blocks. |
| Which calculations settle each range? | Sections 7–9. The worked base-154 example follows the first table. |
| Which assumptions remain outside Lean? | Appendix D and the [formalization handoff](https://github.com/woohyukJo/math/blob/ac85c3327db67b8e487bab84660099260d3f369d/A096303(Digital%20river%20conjecture)/generalization/all_bases/lean/handoff/README.md) in Korean. |

The snapshot used for the technical arguments is `ac85c3327db67b8e487bab84660099260d3f369d`. It predates this article. Its historical status comments describe individual notes at the time they were written. Appendix D lists the branches used by the paper.

## Source, checks and archive

Use a normal Python 3.10 or newer interpreter with assertions enabled. The small checks and packaging scripts require only the standard library.

```text
python -B verify_article.py
python -B verify_article.py --inventory
```

This checks the first intersections and densities, independently enumerates the stable cycles from base 11 to 256, and applies the backward elimination to the supplied coefficient sets. It checks the keys, the first empty column of every row, the requested comparison counts and the subtotals of the larger tables. It does not verify the derivation of those sets or repeat the all-period and denominator scans. The optional `--inventory` run also recomputes the five totals covering 19,550,118 nonzero cycles, the 309,809,439 lower-denominator orbits, the 163,728,823 representatives after reflection, and the split at period $b/40$ in the upper interval. It uses multiplicative orders computed from prime powers and generates no long list of phases. The commands for the full comparisons are in Appendix D.

To typeset the article in the source directory use `tectonic --untrusted MeetingInEveryBase.tex`. The bibliography is included in the TeX source. No figures or external data files are needed for typesetting.

In the Git checkout use the following commands after building the PDF.

```text
python -B build_companion.py
python -B build_companion.py --check
```

[The builder](build_companion.py) reads the cited revision from the TeX source, collects the original proof notes, programs, Lean sources and linked background material from Git, then adds this paper and a per-file SHA-256 manifest. It writes `MeetingInEveryBase-companion.zip`. It excludes local untracked files, caches and older upload archives. The article and [consistency checks](verify_article.py) are included at the top level.

If you are reading the extracted archive, the directories named in the article are relative to this file. Start at `generalization/PROOF_INDEX.md` or open `generalization/all_bases/notes/rivers/AllBases.md`. For the Lean record open `generalization/all_bases/lean/handoff/README.md`. PDF links point to the published Git revision. The same named files are available offline. The two verification scripts can be used without network access in the extracted copy. To run the archive check from there, place the original ZIP beside the script.

OpenAI Codex assisted with the research, programs, formalization and manuscript. Anthropic Claude and Google Gemini also assisted with Lean formalization.
