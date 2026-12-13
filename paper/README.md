# Two papers on effective one-step strategies

| Paper | Scope | Reading copy | Editable source |
|---|---|---|---|
| One step at a time | The four original TLCA 8 clauses under Statman’s definitions | [PDF, 4 pages](../output/pdf/one-step.pdf) | [LaTeX](one-step.tex) |
| Can two contraction orbits always meet? | [Q005](../research/questions/Q005.md), working paper on partial results | [PDF, 18 pages](../output/pdf/contractions.pdf) | [LaTeX](contractions.tex) |

Edit the LaTeX sources to change the papers. The Markdown notes below supply additional proofs and are independent of the build.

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

## Supporting proofs

* The original paper covers [cofinality](../research/claims/C002.md), [joining](../research/claims/C003.md), [enumeration](../research/claims/C004.md) and [nonexistence of a total selector](../research/claims/C005.md). Its [technical appendix](../research/appendix.md) explains the programming model and two additional impossibility results.
* The working paper covers the [finite comparisons](contractions.md), [recurrent case](recurrent-forks.md), [closed-input equivalence](proper-forks.md), [counter construction](clock.md), [nonrepeating developments](../research/claims/C025.md) and [periodic comparison](../research/claims/C027.md). Pages 13–15 prove the cycle bound, explain the search problem and rule out four size limits. Pages 16–18 reduce comparison to closed fixed points and test a proposed invariant. Original item 2 permits expansion.
* The original paper pins its proof links to [70ce1e4](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal). The working paper uses [ea3adaf](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/ea3adafbb0fe6af597c5328b54959c4c38dcce70/formal). The [Lean check](../formal/README.md) runs separately.
