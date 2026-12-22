# General digital river papers

[Results and current status](../../README.md) · [Research notes](../../PROOF_INDEX.md)

These manuscripts record the results at the time of writing. Each computation below uses Python 3.10 or later with assertions enabled. Run the commands in the folder of the linked script.

| Paper | Read | Reproduce the calculations |
|---|---|---|
| 01. Digital rivers in arbitrary bases — drift and finite-state obstructions | [PDF](GDRC_01/GDRC_01.pdf) · [TeX](GDRC_01/GDRC_01.tex) | [verify_seeds.py](GDRC_01/verify_seeds.py) · `python -B verify_seeds.py` |
| 02. Beyond ternary rivers — uniform bounds and phase separation | [PDF](GDRC_02/GDRC_02.pdf) · [TeX](GDRC_02/GDRC_02.tex) · [한국어 안내](GDRC_02/README.md) | [verify.py](GDRC_02/verify.py) · [crosscheck.py](GDRC_02/crosscheck.py) · [phase_probe.py](GDRC_02/phase_probe.py) |
| 04. Digital rivers in bases four, six, seven and eight | [PDF](GDRC_04/GDRC_04.pdf) · [TeX](GDRC_04/GDRC_04.tex) | [checks/verify.py](GDRC_04/checks/verify.py) · `python -B checks/verify.py` in GDRC_04 |

The [power-family manuscript](../../power_family/papers/GDRC_03.tex) stays with its [Lean project](../../power_family/lean/HANDOFF.md). The single-base manuscripts are kept with their bases: [base four](../../base04/papers/BaseFour.tex) and [base ten](../../base10/papers/BaseTen.tex). Note 04 contains the base-four manuscript as its Section 8.
