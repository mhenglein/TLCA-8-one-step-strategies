# Research state

[Four questions](research/problem.md) · [Plan](research/PLAN.md) · [Issues](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues)

All four statements under [Statman’s definitions](sources/README.md) have ordinary proofs and [Lean theorems](formal/FrontierResearch.lean). Start with the [four-page paper](output/pdf/one-step.pdf) and [technical appendix](research/appendix.md). The [clean verification](results/extensions.json) at [dd9db02](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/dd9db02dc939f3925abdea649a1a6565aa0ffe89/formal) passed 167 exact axiom checks and fresh kernel replay. The [independent statement](formal/FrontierResearch/Contracts.lean) checks the public theorem against the explicit numerical program and step definitions.

The [direct lookup](research/claims/C010.md), [absence of a meeting deadline](research/claims/C011.md) and [impossibility of choosing seeds uniformly](research/claims/C012.md) use one arithmetic coding. See the [review](reviews/limits.md) and [139-check receipt](results/limits.json). Earlier receipts cover [cofinality](results/cofinal.json), [the four proofs](results/all.json) and [the first strengthening](results/strengthened.json).

## Extensions and open question

[Three transfer theorems](research/claims/C013.md) apply to abstract rewriting. See [the independent reading](reviews/abstract.md) for the exact assumptions.

[Contraction-only joining](research/questions/Q005.md) remains unresolved here. [C016](research/claims/C016.md) gives one total program outside nontrivial recurrent components. [C017](research/claims/C017.md) also covers any prescribed terminal size, including the [earlier counterexample](research/claims/C014.md). A strategy covering all classes at once is missing. [C018](research/claims/C018.md) defeats every total comparison even on closed recurrent forks. [C019](research/claims/C019.md) rules out an abstract extension of the theorem, with a counterexample on numbers.

[C023](research/claims/C023.md) uses a recurrent beta term as a counter. The resulting strategy joins all convertible pairs in entire classes encoding arbitrary terms. [C024](research/claims/C024.md) proves this works beyond every computable comparison radius. It also exhibits distant pairs outside those classes. See the [proof](paper/clock.md), [review](reviews/clock.md), [314 exact inventories and replay](results/clock.json) at [d31cadf](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/d31cadf2f66f648626601e81d7b3f6f478f35123/formal) and [issue 35](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/35).

[C021](research/claims/C021.md) reduces the question to a total recursive map with obligations on closed inputs. It must take a changing step when possible, reach a reduct of each development and join pairs of convertible recurrent proper forks. Both inputs must have two different reducts other than themselves. [C022](research/claims/C022.md) improves the unconditional guarantee while showing that comparison still fails. See the [proof](paper/proper-forks.md), [internal review](reviews/proper-forks.md), [273 exact inventories and replay](results/proper-forks.json) at [2587975](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/2587975e042bac6ade01c4cb35e93816f5ed7553/formal) and [issue 34](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/34).

[C020](research/claims/C020.md) gives an exact reduction. It suffices to find one total recursive legal guide, cofinal on all terms, that joins convertible recurrent forks. The [proof](paper/recurrent-forks.md) uses finite paths to keep the guide accessible when a step is fixed. See [review](reviews/forks.md) and [237 checks with fresh kernel replay](results/forks.json) at [018c054](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/018c0547a7cf347d179dbe4b522ac4e2d118390c/formal). [Issue 33](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/33) covers this reduction.

Read the [separate note](paper/contractions.md), [internal review](reviews/recurrence.md) and [combined verification](results/recurrence.json). Source [4faf07e](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/4faf07eb2d254dab51c4769259ddb0b97c740fc6/formal) passed 213 exact axiom checks and fresh kernel replay. The [old sufficient condition](research/claims/C015.md) is a special case of the new schedule. Its failure on arbitrary safe tables still stands.

## Editable papers

[Issue 36](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/36) covers the [four original results](paper/one-step.tex) and the [contraction-only working paper](paper/contractions.tex). See the [PDFs and build](paper/README.md), [review](reviews/latex.md) and [verification](results/latex.json). Keep the sources, matching PDFs and public links together on each revision. [Issue 37](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/37) investigates nonrepeating complete developments.

## Scope and review

* The [one-target condition and finite meetings](research/claims/C006.md) simplify and strengthen the positive results. The [closed-domain proof](research/claims/C007.md) corrects an ambiguity. The original E and C can leave closed terms.
* The negative result now rules out even an upper bound on the smallest common reduct when one input is fixed. Lean proves [representation for successful recursive computations](research/claims/C008.md) and the theorem on [bijective syntax codes](research/claims/C009.md). Lean also proves [uniform total recursive programs](research/claims/C010.md) for the actual positive strategies. [Verification at 977ea5c](results/uniform.json) passed 123 exact axiom checks and fresh replay. See the [internal review](reviews/uniform.md).
* See the [new paper review](reviews/exposition.md), [first reconstruction](reviews/first-reader.md), [source comparison](reviews/source-and-proof.md), [first release review](reviews/recheck.md) and [follow-up review](reviews/strengthening.md). These were internal AI reviews. A meeting strategy restricted to contractions is a separate problem. The full 1996 report supplies the definitions. The 1997 proceedings comparison was limited to its abstract, references and metadata. No priority claim.

## Ownership

[Issue 7](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/7) records the first integration. [Issue 11](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/11) covers the follow-up and integrates issues 8, 9, 10 and 12. Their closing comments record exact revisions and release of ownership. No change to the original target is needed.

[Issue 14](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/14) integrates the computation layer from issues 15–16. [Issue 20](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/20) combines ranking and lookup, time and seed results from issues 17–19. Internal reviews and evidence accompany both.

[Issue 21](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/21) covers the revised paper. [Issue 22](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/22) covers abstract rewriting. [Issue 25](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/25) integrates issues 17 through 24 and records the limits of the contraction-only investigation. [Issue 32](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/32) records the integration and handoff of issues 26–31. Track further work on the open question in [issue 23](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/23).
