# General digital river papers

## All integer bases

**[Proof of the Generalized Digital River Conjecture — Coalescence of Digital Rivers in Arbitrary Bases](MeetingInEveryBase/MeetingInEveryBase.pdf)** by Woohyuk Cho. This English preprint presents the general proof candidate for every integer base and every fixed nonnegative drift, including the number and density of the meeting classes. The article, its supporting mathematical notes and the finite calculations form the argument. Appendix D records the limits of the partial Lean formalization.

[LaTeX](MeetingInEveryBase/MeetingInEveryBase.tex) · [Reader's guide](MeetingInEveryBase/README.md) · [Article checks](MeetingInEveryBase/verify_article.py) · [Companion archive builder](MeetingInEveryBase/build_companion.py) · [Zenodo deposit guide](MeetingInEveryBase/zenodo/Zenodo.md)

## Earlier papers

[Results and current status](../../README.md) · [Research notes](../../PROOF_INDEX.md)

These manuscripts record the results at the time of writing. Each computation below uses Python 3.10 or later with assertions enabled. Run the commands in the folder of the linked script.

| Paper | Read | Reproduce the calculations |
|---|---|---|
| 01. Digital rivers in arbitrary bases — drift and finite-state obstructions | [PDF](DigitalRiversInArbitraryBases/DigitalRiversInArbitraryBases.pdf) · [TeX](DigitalRiversInArbitraryBases/DigitalRiversInArbitraryBases.tex) | [verify_seeds.py](DigitalRiversInArbitraryBases/verify_seeds.py) · `python -B verify_seeds.py` |
| 02. Beyond ternary rivers — uniform bounds and phase separation | [PDF](BeyondTernaryRivers/BeyondTernaryRivers.pdf) · [TeX](BeyondTernaryRivers/BeyondTernaryRivers.tex) · [한국어 안내](BeyondTernaryRivers/README.md) | [verify.py](BeyondTernaryRivers/verify.py) · [crosscheck.py](BeyondTernaryRivers/crosscheck.py) · [phase_probe.py](BeyondTernaryRivers/phase_probe.py) |
| 04. Digital rivers in bases four, six, seven and eight | [PDF](DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) · [TeX](DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) · [DOI](https://doi.org/10.5281/zenodo.25530759) | [checks/verify.py](DigitalRiversInBasesFourSixSevenEight/checks/verify.py) · `python -B checks/verify.py` in DigitalRiversInBasesFourSixSevenEight |

Upload packages for Zenodo, with metadata in `Zenodo.md`, are in [DigitalRiversInBasesFourSixSevenEight/zenodo](DigitalRiversInBasesFourSixSevenEight/zenodo/Zenodo.md), [power_family/papers/zenodo](../../power_family/papers/zenodo/Zenodo.md) and [base10/papers/zenodo](../../base10/papers/zenodo/Zenodo.md). All three use the companion archive built by [companion/build_archive.py](../companion/build_archive.py).

The [power-family manuscript](../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex) ([DOI](https://doi.org/10.5281/zenodo.25529970)) stays with its [Lean project](../../power_family/lean/HANDOFF.md). The single-base manuscripts are kept with their bases: [base four](../../base04/papers/BaseFour.tex) and [base ten](../../base10/papers/BaseTen.tex). Note 04 contains the base-four manuscript as its Section 8.
