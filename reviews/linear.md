# Internal review of the linear steps before a forbidden contraction

14 December 2026 · Independent internal AI readings · [Review scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/106) · [Lean](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/514a1145f07b04f7e3003feb513608c38ed19c6b) · [Manuscript](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/37330f4e238ba80435df447a56d52c153a332268)

## Which claim failed?

[The original question](../research/problem.md) allows both directions in the second strategy. [Q005](../research/questions/Q005.md) requires one total recursive map taking a contraction whenever one exists. The [directed test](../research/claims/C084.md) would suffice to produce such a map. [C086](../research/claims/C086.md) disproves only a proposed way to meet this test by changing a bounded number of final steps.

An early independent check objected that this example fails as a separator. Indeed, one can peel the outer layer of s to reach t, with successive sizes 47 + 4r, 48 + 4r, 45 + 4r and 42 + 4r. The test requires the *source of the deleted step* a to have no permitted route to b. It places no such requirement on s. The example satisfies the hypotheses and the conclusion. The objection excludes any inference that [global avoidance](../research/questions/Q006.md) fails.

## Reconstruction from the paper

The paper reader worked from the problem, the introduction and the relevant sections without opening Lean or earlier reviews. They recovered the forced path, the single residual through the selected linear contractions, the calculation of three complete developments and the return paths through all stacks. They checked the deletion and size formula, including 44 → 41 → 38 and the deleted step to 50 at r = 2. Positive use of every binder persists, so the first alternative of Corollary 28.4 applies to all approaches. The verdict was a pass with minor exposition requests.

The [revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d80864f278a8bcb82e58a30a642f30e08feb7855) spells out both inductions, the fresh binder convention and the distinction between iterated layers and term application. The integration check compared the revised equalities with [nestStar](../formal/FrontierResearch/LinearDevelop.lean#L31), [develop](../formal/FrontierResearch/LinearDevelop.lean#L41), [inner](../formal/FrontierResearch/LinearDevelop.lean#L50) and [second](../formal/FrontierResearch/LinearDevelop.lean#L57). The second development keeps the outer application because r is positive. The third substitutes A in the body of G.

The reader also questioned weak head steps under binders and asked for the return from a common reduct in Section 22. The [weak head convention](../paper/contractions.tex#L1457) stops at an unapplied abstraction. Each displayed head step there has an argument available on the left spine. The steps under layers in that proof are internal steps. The [trap argument](../paper/contractions.tex#L3298) already uses confluence and recurrence to include arbitrary periodic starts. These checks required no change to Section 22. The reader checked the revision and withdrew all five concerns.

## Independent formal reading

A separate reader compared the manuscript to the seven new Lean modules and the imported predicates. The reader rechecked the revised induction and the fresh binder and layer conventions against Lean. Both readings passed with one coverage qualification.

* The [combined theorem](../formal/FrontierResearch/LinearExample.lean#L60) uses stack indices 1 and 0 for T₂ and T₁. The [approach](../formal/FrontierResearch/LinearStacks.lean#L81) uses 35 + 2r ≤ 31 + 4r, first valid at r = 2. The [return paths](../formal/FrontierResearch/LinearStacks.lean#L66) remain strictly above n. [Way](../formal/FrontierResearch/SeparatorStep.lean#L24) checks sources. Every destination in the instance separately meets the threshold, including a at size n.
* [Once](../formal/FrontierResearch/LinearMark.lean#L91) counts exactly one use in a chosen step. [Relevance](../formal/FrontierResearch/LinearRelevant.lean#L16) only requires positive use of every binder. Its preservation rules out erasure on **every** permitted approach. This proves the [entry condition](../formal/FrontierResearch/LinearExample.lean#L50).
* Erasing marks gives the right [underlying term](../formal/FrontierResearch/LinearMark.lean#L60). There is [one valid mark](../formal/FrontierResearch/LinearMark.lean#L86). It [survives the linear choices](../formal/FrontierResearch/LinearMark.lean#L99) and [contracts at the end](../formal/FrontierResearch/LinearMark.lean#L107). The last assertion is a separate theorem. The mark denotes an application whose function is G, a closed abstraction.
* [All positions](../formal/FrontierResearch/LinearSuffix.lean#L43) have the same contractum. This proves [nonreachability](../formal/FrontierResearch/LinearSuffix.lean#L57) even if a different step is selected. The paper instantiates the observation at the initial marked position. There is no separate Lean theorem selecting that particular position first.

## Verification

[Lean 4.33.1](../results/linear.json) passed the clean formal check and fresh kernel replay with one thread. All 1,750 earlier inventories are unchanged. Of 68 additions, four use no axioms, eleven use only `propext`, 26 add `Quot.sound`, and 27 also use `Classical.choice`. The 34 infrastructure tests passed. No bounded search supplies a premise.

[Both papers](../results/linear-paper.json) rebuilt byte for byte from a clean archive and the standalone ZIP. The article is unchanged. The working paper keeps all previous labels, citations and PDF links. All 13 article pages and working pages 1–61 rendered identically to the previous inspection. Pages 62–81 were inspected again. The [declaration guide](../output/pdf/contractions.pdf#page=69) links the proof revision. [Issue 106](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/106) tracks the final combined checks, remote files, CI and release of ownership.
