# General digital river papers

[Results and current status](../../README.md) · [Research notes](../../PROOF_INDEX.md)

These manuscripts record the results at the time of writing. Each computation below uses Python 3.10 or later with assertions enabled. Run the commands in the folder of the linked script.

| Paper | Read | Reproduce the calculations |
|---|---|---|
| 01. Digital rivers in arbitrary bases — drift and finite-state obstructions | [PDF](DigitalRiversInArbitraryBases/DigitalRiversInArbitraryBases.pdf) · [TeX](DigitalRiversInArbitraryBases/DigitalRiversInArbitraryBases.tex) | [verify_seeds.py](DigitalRiversInArbitraryBases/verify_seeds.py) · `python -B verify_seeds.py` |
| 02. Beyond ternary rivers — uniform bounds and phase separation | [PDF](BeyondTernaryRivers/BeyondTernaryRivers.pdf) · [TeX](BeyondTernaryRivers/BeyondTernaryRivers.tex) · [한국어 안내](BeyondTernaryRivers/README.md) | [verify.py](BeyondTernaryRivers/verify.py) · [crosscheck.py](BeyondTernaryRivers/crosscheck.py) · [phase_probe.py](BeyondTernaryRivers/phase_probe.py) |
| 04. Digital rivers in bases four, six, seven and eight | [PDF](DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.pdf) · [TeX](DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) | [checks/verify.py](DigitalRiversInBasesFourSixSevenEight/checks/verify.py) · `python -B checks/verify.py` in DigitalRiversInBasesFourSixSevenEight |

The [power-family manuscript](../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex) stays with its [Lean project](../../power_family/lean/HANDOFF.md). The single-base manuscripts are kept with their bases: [base four](../../base04/papers/BaseFour.tex) and [base ten](../../base10/papers/BaseTen.tex). Note 04 contains the base-four manuscript as its Section 8.
