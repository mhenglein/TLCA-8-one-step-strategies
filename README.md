# TLCA 8 · Effective one-step strategies

Can a computable function choose a single beta step from the term on screen and still catch up with every alternative reduction?

[Original question](https://tlca.di.unito.it/opltlca/problem8.pdf) · [Precise statements](research/problem.md) · [Source notes](sources/README.md) · [Current state](STATE.md) · [Research index](research/INDEX.md)

**[Four-page draft](output/pdf/one-step.pdf)** · [Rebuild](paper/README.md)

The draft argues that all four results transfer. Review and formal verification are in progress. In particular, the Church-Rosser strategy may expand a term, yet both inputs must reduce to the point where their orbits meet.

Run `python3.12 scripts/check.py` to check the ledger, local links and tooling. These checks alone certify no mathematics.

AI-assisted project based on the [frontier research template](https://github.com/mhenglein/frontier-research-template). See [Contributing](CONTRIBUTING.md).
