# Research state

[Four questions](research/problem.md) · [Plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues)

All four statements under [Statman’s definitions](sources/README.md) have ordinary proofs and [Lean theorems](formal/FrontierResearch.lean). The [four-page paper](output/pdf/one-step.pdf) gives the arguments. The [clean source check](results/all.json) at 49c689a passed 43 exact axiom checks and fresh kernel replay. The [earlier receipt](results/cofinal.json) covers only cofinality and controls.

## Scope and review

* The [first reader](reviews/first-reader.md) requested stronger coverage arguments. The [source reader](reviews/source-and-proof.md) questioned the first orbit construction. The [proof used in Lean](research/approaches/A004.md) replaces it and separately proves both reductions to the meeting point. See the [final review](reviews/recheck.md).
* The positive functions use terminating search. The impossibility theorem uses uniform numerical lambda computability. The [coding equivalence](research/claims/C005.md) invokes the standard representation theorem outside Lean. No time bound or verified compiler is claimed.
* A Church-Rosser strategy restricted to contractions is a different problem. We make no claim about priority. Only the abstract, references and metadata of the 1997 chapter were available for comparison with the complete 1996 report.

## Ownership

The integration record is [issue 7](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/7). Issues 1-6 cover the source, proofs and beta controls. Their closing comments record exact revisions and file releases. No ongoing implementation is required for the four stated results.
