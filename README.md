# math

Mathematical proofs, mostly formalized in [Lean 4](https://lean-lang.org/). Each project has its own folder.

## Digital rivers

Add to a number the sum of its digits, and repeat. In base two, starting from 4 gives 4, 5, 7, 10, 12, … Do any two starting points eventually reach a common number?

**Base two: always.** Every positive integer eventually joins the sequence starting from 1. This settles the conjecture in [OEIS A096303](https://oeis.org/A096303).

- Preprint: Woohyuk Cho, *Coalescence of binary digital rivers*, version 1, Zenodo, 2026. [doi:10.5281/zenodo.25450294](https://doi.org/10.5281/zenodo.25450294)
- [One-page summary](<A096303(Digital river conjecture)/original(astra)/improvement_attempts/paper/zenodo/OnePage.pdf>) · [Lean statement](<A096303(Digital river conjecture)/lean/Statement.lean>) · [Lean proof](<A096303(Digital river conjecture)/lean/Main.lean>)

**Other bases.** Let $s_b(x)$ be the digit sum of $x$ in base $b$. Fix an integer $e\ge0$ and iterate $x\mapsto x+s_b(x)+e$ from starts $x\ge0$ with $x+e>0$. The following are proved in Lean for every $e$.

- All starts meet exactly when $b=2^a+1$ for some $a\ge0$.
- For $2\le b\le10$, write $b-1=2^a m$ with $m$ odd. Two starts $x,y$ meet exactly when $x+e$ and $y+e$ lie in the same cycle of doubling modulo $m$.

| Base | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| Number of separate rivers | 1 | 1 | 2 | 1 | 2 | 2 | 3 | 1 | 3 |

Whether the second criterion holds in every base is open.

- Preprint on bases $2^a+1$: Woohyuk Cho, *Digital rivers one above a power of two*, version 1, Zenodo, 2026. [doi:10.5281/zenodo.25529970](https://doi.org/10.5281/zenodo.25529970)
- Preprint on bases 4, 6, 7 and 8: Woohyuk Cho, *Digital rivers in bases four, six, seven and eight*, version 1, Zenodo, 2026. [doi:10.5281/zenodo.25530759](https://doi.org/10.5281/zenodo.25530759)

[Project guide](<A096303(Digital river conjecture)/README.md>) · [Results for general bases](<A096303(Digital river conjecture)/generalization/README.md>) · [Proof index](<A096303(Digital river conjecture)/generalization/PROOF_INDEX.md>) · [한국어 연구 지도](<A096303(Digital river conjecture)/generalization/RESEARCH_MAP.ko.md>)

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), which selects the Lean version pinned by each project. The proofs use Lean core without Mathlib.

| Result | Folder | Command |
|---|---|---|
| Base two | `A096303(Digital river conjecture)/lean` | `bash check.sh` |
| General bases | `A096303(Digital river conjecture)/generalization/all_bases/lean` | `./check.ps1` (PowerShell) |

The final theorems depend only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The general build is memory intensive. With 16 parallel jobs it exhausted 32 GB of RAM. Set the environment variable `LEAN_NUM_THREADS` to a small number such as 3 before building.

## License

© 2026 Woohyuk Cho. Unless a file or folder states otherwise:

- Code, including Lean, Python, C, scripts and build configuration, is under the [MIT License](LICENSE).
- Papers, notes and other documentation, including LaTeX sources and PDFs, are under [CC BY 4.0](LICENSE-CC-BY-4.0). To credit a paper, use its citation above.

Referenced works and external tools keep their own terms.
