# Reproducing the companion archive

In a checkout containing the proof revision 9522e7d, run these commands from the preprint directory with Python 3.10 or later and Lean 4.19.0.

```sh
python -B support/prepare_lean.py
python -B support/archive.py
```

The first command creates `tmp/A096303-Lean/` and expects that path to be unused. It reads the original Lean sources from the pinned Git revision. The second builds the project, verifies the declarations, checks the original source bytes, and writes `A096303-Lean.zip`. Rerun just the second command to refresh the audit files in an existing staging directory.

The archive contains the proof sources and the checking interface. Build products, machine-specific paths, development logs and unrelated experiments are excluded.
