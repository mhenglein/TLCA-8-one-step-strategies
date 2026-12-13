# One step at a time

[Four-page draft](../output/pdf/one-step.pdf) · [Source guide](../sources/README.md)

The paper gives ordinary arguments for all four clauses. The proof records contain additional checks and definitions. Lean verifies [all four statements](../formal/README.md). See the [technical appendix](../research/appendix.md) for the numerical proof and the two limits. All four pages link declarations at [70ce1e4](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal).

* Page 1 fixes the statement and shows a loop with an exit.
* Page 2 reduces [cofinality](../research/claims/C002.md) to [one target](../research/claims/C006.md).
* Page 3 proves [enumeration](../research/claims/C004.md) and [joining](../research/claims/C003.md) on both [domains](../research/claims/C007.md).
* Page 4 rules out even a [total size bound](../research/claims/C005.md). The appendices cover [numerical programs](../research/claims/C008.md) and [tree codes](../research/claims/C009.md).

## Rebuild

From the repository root with Python 3.12 and curl, use a fresh virtual environment.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

Omit `--check` to regenerate. The script downloads DejaVu 2.37 and checks the archive hash. Alternatively use `--fonts path/to/dejavu-fonts-ttf-2.37.zip`. It checks text, margins, glyphs, PDF link annotations and byte equality in check mode. Its typesetting helpers are adapted from [TLCA 11](https://github.com/mhenglein/TLCA-11-intersection-type-normalization/blob/d09225707a69228f25ed2ee030f093edce97fa4d/paper/build.py), MIT.
