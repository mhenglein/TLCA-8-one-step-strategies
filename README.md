# TLCA 8 · Effective one-step strategies

[Four-page paper](output/pdf/one-step.pdf) · [Four Lean theorems](formal/FrontierResearch.lean) · [Original question](https://tlca.di.unito.it/opltlca/problem8.pdf) · [Source guide](sources/README.md)

**All four results transfer to full beta reduction under Statman’s conversion definition.** [A clean build](results/all.json) checked all four Lean proofs, 43 exact axiom inventories and fresh kernel replay. The review was by independent AI readers. No priority or peer review claim.

Take M = Ω (I I), where Ω reduces to itself and I is the identity. Contracting Ω leaves M unchanged. A function that sees only M will make that same choice forever. To catch up with the alternative reduction to Ω I, it must contract I I instead.

[Our selector](formal/FrontierResearch/Cofinal.lean) builds finite tables of choices. Before adding a step it checks that every assigned term still has a route to a reduct of its complete development. The search is computable and very expensive.

| Statement from Statman | Argument | Evidence |
|---|---|---|
| One contraction can catch up with every reduct | [Finite extensions](research/claims/C002.md) | [Strategy.A](formal/FrontierResearch/Strategy.lean) |
| Conversion orbits can meet at a common reduct | [Redirect at a certified center](research/approaches/A004.md) | [Joining.C](formal/FrontierResearch/Joining.lean) |
| One orbit can list a whole conversion class | [Join finite chains](research/claims/C004.md) | [Enumeration.E](formal/FrontierResearch/Enumeration.lean) |
| No total common-reduct selector exists | [Growing tail](research/claims/C005.md) | [Diagonal.noSelector](formal/FrontierResearch/Diagonal.lean) |

The [precise statements](research/problem.md) matter. Church-Rosser here permits expansions. Enumeration needs one seed per class. The last result concerns a function defined on all pairs, even nonconvertible ones.

The strategies are executable Lean definitions. The fourth result uses one closed lambda program on numerical codes. The [coding argument](research/claims/C005.md) uses Church’s representation theorem in ordinary mathematics. See [formal scope and controls](formal/README.md).

## Check the proof

With Lean 4.33.1 and Python 3, run `./formal/check.sh`. This compiles from scratch, compares the exact axiom sets and replays the kernel. See the [paper build](paper/README.md), [reader objections](reviews/first-reader.md), [research state](STATE.md), [index](research/INDEX.md) and [contribution guide](CONTRIBUTING.md).

AI-assisted project based on the [frontier research template](https://github.com/mhenglein/frontier-research-template).
