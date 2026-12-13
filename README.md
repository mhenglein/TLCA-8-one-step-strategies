# TLCA 8 · Effective one-step strategies

[Four-page paper](output/pdf/one-step.pdf) · [Lean proof of cofinality](formal/FrontierResearch/Strategy.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf) · [Source guide](sources/README.md)

**The paper argues that all four results transfer to full beta reduction.** Lean verifies the first result. The other three formal proofs are in progress. No claim of priority or acceptance by the TLCA list.

Take M = Ω (I I), where Ω reduces to itself and I is the identity. Contracting Ω leaves M unchanged. A function that sees only M will make that same choice forever. To catch up with the alternative reduction to Ω I, it must contract I I instead.

[Our selector](formal/FrontierResearch/Cofinal.lean) builds finite tables of choices. Before adding a step it checks that every assigned term still has a route to a reduct of its complete development. The search is computable and very expensive.

| Statement from Statman | Argument | Evidence |
|---|---|---|
| One contraction can catch up with every reduct | [Finite extensions](research/claims/C002.md) | [Lean](formal/README.md) · [Clean replay](results/cofinal.json) |
| Conversion orbits can meet at a common reduct | [Finite closed components](research/claims/C003.md) | Paper page 3 |
| One orbit can list a whole conversion class | [Join finite chains](research/claims/C004.md) | Paper page 3 |
| No total common-reduct selector exists | [Growing tail](research/claims/C005.md) | Paper page 4 |

The [precise statements](research/problem.md) matter. Church-Rosser here permits expansions. Enumeration needs one seed per class. The last result concerns a function defined on all pairs, even nonconvertible ones.

## Check the proof

With Lean 4.33.1 and Python 3, run `./formal/check.sh`. This compiles from scratch, compares the exact axiom sets and replays the kernel. See the [paper build](paper/README.md), [reader objections](reviews/first-reader.md), [research state](STATE.md), [index](research/INDEX.md) and [contribution guide](CONTRIBUTING.md).

AI-assisted project based on the [frontier research template](https://github.com/mhenglein/frontier-research-template).
