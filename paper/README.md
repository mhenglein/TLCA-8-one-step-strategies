# One step at a time

[Four-page draft](../output/pdf/one-step.pdf) · [Source guide](../sources/README.md)

The paper gives ordinary arguments for all four clauses. The proof records contain additional checks and definitions. Lean verifies [the first result](../formal/README.md). Page 2 links the audited declarations at afd7ad4. Formal verification of the other three is in progress.

* Page 1 fixes the statement and shows a loop with an exit.
* Page 2 proves [cofinality](../research/claims/C002.md).
* Page 3 proves [enumeration](../research/claims/C004.md) and [joining](../research/claims/C003.md).
* Page 4 rules out [total selectors](../research/claims/C005.md).

## Rebuild

From the repository root with Python 3.12 and curl, use a fresh virtual environment.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to regenerate. The script downloads DejaVu 2.37 and checks the archive hash. Alternatively use `--fonts path/to/dejavu-fonts-ttf-2.37.zip`. It checks text, margins, glyphs, PDF link annotations and byte equality in check mode. Its typesetting helpers are adapted from [TLCA 11](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/d09225707a69228f25ed2ee030f093edce97fa4d/paper/build.py), MIT.
