# Base ten manuscript

`BaseTen.tex` is the English proof of the decimal classification. It follows the route of the
Lean proof in `all_bases/lean/Classification/Decimal/`, with some constants chosen differently.
`verify.py` recomputes every finite input of the manuscript (`python -B verify.py`, assertions on,
about five seconds). Keep the test names in the table of the last section in step with the script.
Use Tectonic or run pdfLaTeX twice, and commit the PDF with the source.
