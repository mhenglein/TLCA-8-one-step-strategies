# Two papers on effective one-step strategies

| Paper | Scope | Editable source | PDF |
|---|---|---|---|
| One step at a time | The four original TLCA 8 clauses under Statman’s definitions | [LaTeX](one-step.tex) | [4 pages](../output/pdf/one-step.pdf) |
| Can two contraction orbits always meet? | [Q005](../research/questions/Q005.md), working paper on partial results | [LaTeX](contractions.tex) | [7 pages](../output/pdf/contractions.pdf) |

The [shared style](tlca8.sty) implements the same page layout for both papers. Each source contains its mathematics, examples and references. There are no separate figures, bibliography files or generated text to fetch. The PDFs link the [sources](../sources/README.md), proof records and specific Lean declarations. The project wrote both papers with AI assistance. The [original review](../reviews/exposition.md) predates the LaTeX edition.

## Rebuild or verify

Use Tectonic 0.17.0 on the command path, Python 3.12 and the pinned PDF reader. From the repository root run

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install -r paper/requirements.txt
.venv/bin/python paper/build.py --check
```

To regenerate after editing, run `.venv/bin/python paper/build.py`. The script builds serially in a new temporary directory, checks page counts, text, references and footers, and rejects missing glyphs or overflowing boxes. Check mode compares both PDFs byte for byte. Tectonic may fetch standard packages on its first run. The distributed bytes use a fixed build date and UTC. A different engine or bundle may produce different bytes.

To compile just the LaTeX without Python, run these commands in the repository root.

```sh
mkdir -p output/pdf
(cd paper && SOURCE_DATE_EPOCH=1797120000 TZ=UTC tectonic --untrusted -o ../output/pdf one-step.tex)
(cd paper && SOURCE_DATE_EPOCH=1797120000 TZ=UTC tectonic --untrusted -o ../output/pdf contractions.tex)
```

## Proof map

* The original paper covers [cofinality](../research/claims/C002.md), [joining](../research/claims/C003.md), [enumeration](../research/claims/C004.md) and [nonexistence of a total selector](../research/claims/C005.md). Its [technical appendix](../research/appendix.md) explains the programming model and two additional impossibility results.
* The working paper covers the [finite comparisons](contractions.md), [recurrent case](recurrent-forks.md), [closed-input equivalence](proper-forks.md) and [counter construction](clock.md). The last page explains the untagged case left open. Original item 2 permits expansion.
* The original paper pins its proof links to [70ce1e4](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal). The working paper uses [d31cadf](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/d31cadf2f66f648626601e81d7b3f6f478f35123/formal). The [Lean check](../formal/README.md) runs separately.
