# Research state

[Four questions](research/problem.md) · [Plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues)

All four statements under [Statman’s definitions](sources/README.md) have ordinary proofs and [Lean theorems](formal/FrontierResearch.lean). Start with the [four-page paper](output/pdf/one-step.pdf) and [technical appendix](research/appendix.md). The [clean verification](results/extensions.json) at [dd9db02](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/dd9db02dc939f3925abdea649a1a6565aa0ffe89/formal) passed 167 exact axiom checks and fresh kernel replay. The [independent statement](formal/FrontierResearch/Contracts.lean) checks the public theorem against the explicit numerical program and step definitions.

The [direct lookup](research/claims/C010.md), [absence of a meeting deadline](research/claims/C011.md) and [impossibility of choosing seeds uniformly](research/claims/C012.md) use one arithmetic coding. See the [review](reviews/limits.md) and [139-check receipt](results/limits.json). Earlier receipts cover [cofinality](results/cofinal.json), [the four proofs](results/all.json) and [the first strengthening](results/strengthened.json).

## Extensions and open question

[Three transfer theorems](research/claims/C013.md) apply to abstract rewriting. See [the independent reading](reviews/abstract.md) for the exact assumptions.

[Contraction-only joining](research/questions/Q005.md) remains unresolved here. [A counterexample](research/claims/C014.md) refutes the implication from cofinality. [A sufficient condition](research/claims/C015.md) yields a total recursive strategy. Two safe but incompatible assignments refute that condition for unrestricted beta. The next task would be to control which assignments are admitted before a return route is known. See [the internal review](reviews/directed.md).

## Scope and review

* The [one-target condition and finite meetings](research/claims/C006.md) simplify and strengthen the positive results. The [closed-domain proof](research/claims/C007.md) corrects an ambiguity. The original E and C can leave closed terms.
* The negative result now rules out even an upper bound on the smallest common reduct when one input is fixed. Lean proves [representation for successful recursive computations](research/claims/C008.md) and the theorem on [bijective syntax codes](research/claims/C009.md). Lean also proves [uniform total recursive programs](research/claims/C010.md) for the actual positive strategies. [Verification at 977ea5c](results/uniform.json) passed 123 exact axiom checks and fresh replay. See the [internal review](reviews/uniform.md).
* See the [new paper review](reviews/exposition.md), [first reconstruction](reviews/first-reader.md), [source comparison](reviews/source-and-proof.md), [first release review](reviews/recheck.md) and [follow-up review](reviews/strengthening.md). These were internal AI reviews. A meeting strategy restricted to contractions is a separate problem. The full 1996 report supplies the definitions. The 1997 proceedings comparison was limited to its abstract, references and metadata. No priority claim.

## Ownership

[Issue 7](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/7) records the first integration. [Issue 11](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/11) covers the follow-up and integrates issues 8, 9, 10 and 12. Their closing comments record exact revisions and release of ownership. No change to the original target is needed.

[Issue 14](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/14) integrates the computation layer from issues 15–16. [Issue 20](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/20) combines ranking and lookup, time and seed results from issues 17–19. Internal reviews and evidence accompany both.

[Issue 21](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/21) covers the revised paper. [Issue 22](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/22) covers abstract rewriting. [Issue 25](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/25) integrates issues 17 through 24 and records the limits of the contraction-only investigation. The open question has no active writer.
