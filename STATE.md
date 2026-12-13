# Research state

[Four questions](research/problem.md) · [Plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues)

All four statements under [Statman’s definitions](sources/README.md) have ordinary proofs and [Lean theorems](formal/FrontierResearch.lean). Start with the [four-page paper](output/pdf/one-step.pdf). The [clean verification](results/strengthened.json) at [e885f83](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/e885f8369a7c31ccdbd56b81137e246a870efa07/formal) passed 107 exact axiom checks and fresh kernel replay. Earlier receipts cover [the first release](results/all.json) and [cofinality](results/cofinal.json).

The [direct rank and lookup](research/claims/C010.md), [meeting-time bound](research/claims/C011.md) and [seed impossibility](research/claims/C012.md) are checked on the same terms. See the [review](reviews/limits.md) and [combined receipt](results/limits.json).

## Scope and review

* The [one-target condition and finite meetings](research/claims/C006.md) simplify and strengthen the positive results. The [closed-domain proof](research/claims/C007.md) corrects an ambiguity. The original E and C can leave closed terms.
* The negative result now rules out even an upper bound on the smallest common reduct when one input is fixed. Lean proves [representation for successful recursive computations](research/claims/C008.md) and the theorem on [bijective syntax codes](research/claims/C009.md). Lean also proves [uniform total recursive programs](research/claims/C010.md) for the actual positive strategies. [Verification at 977ea5c](results/uniform.json) passed 123 exact axiom checks and fresh replay. See the [internal review](reviews/uniform.md).
* See the [first reconstruction](reviews/first-reader.md), [source comparison](reviews/source-and-proof.md), [first release review](reviews/recheck.md) and [follow-up review](reviews/strengthening.md). These were internal AI reviews. A meeting strategy restricted to contractions is a separate problem. The full 1996 report supplies the definitions. The 1997 proceedings comparison was limited to its abstract, references and metadata. No priority claim.

## Ownership

[Issue 7](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/7) records the first integration. [Issue 11](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/11) covers the follow-up and integrates issues 8, 9, 10 and 12. Their closing comments record exact revisions and release of ownership. No change to the original target is needed.

[Issue 14](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/14) integrates the computation layer from issues 15–16. [Issue 20](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/20) combines ranking and lookup, time and seed results from issues 17–19. Internal reviews and evidence accompany both.
