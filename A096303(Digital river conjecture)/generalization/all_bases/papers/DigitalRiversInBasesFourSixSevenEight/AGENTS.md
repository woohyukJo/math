# Digital rivers in bases four, six, seven and eight

DigitalRiversInBasesFourSixSevenEight.tex is the main file; it inputs the section files sec_*.tex in order.
Compile once with Tectonic, or twice with LaTeX.
Run `python checks/verify.py` from this folder (Python 3.10+, assertions enabled, no packages).
It runs the generic checks in checks/common.py and the note scripts of base06, base07 and base08
in place, three at a time; keep --jobs at 3 or less.
Section 8 is the base-four manuscript base04/papers/BaseFour.tex with labels prefixed by q-.
Leave BaseFour.tex unchanged and edit sec_base4.tex here.
