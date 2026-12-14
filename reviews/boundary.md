# Internal review of the one-round criterion

14 December 2026 · Independent internal AI readings · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/108) · [Formal revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/f59b00afcb4b6191285cc2773fb10a6362318a98) · [Manuscript](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/1c4e28c8af073088a0823473738f5504720ba017)

The [original problem](../research/problem.md) permits expansion in the second strategy. [Q005](../research/questions/Q005.md) asks for a single total recursive strategy using contractions alone. [Theorem 29.1](../output/pdf/contractions.pdf#page=64) characterises the sufficient hypothesis [Q006](../research/questions/Q006.md) class by class. The implication from a proof for all classes to Q005 is conditional.

## Reconstruction from the paper

The paper reader worked from the original problem and manuscript without Lean or earlier reviews. They recovered the two serializations, safe return to the original phase, the cover in both cases and all implications. In particular the enlargement step lets an arbitrary common predecessor supply an eligible one. They found no counterexample and asked for five clarifications.

The [revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/caf1536aeeae76226762872e9ec75704f433e02d) states finiteness directly and separates serialization as Lemma 29.2. The original order of the sufficient conditions was correct but easy to confuse with the opposite order of the serializations. The return now substitutes a = dᵖ⁻¹(y) explicitly and uses d(a) outside the image. The choice from P_F(z) excludes both D and the new exceptions. In the converse the original D is reintroduced and the second set named D′. The proof uses mutual access for the old deletion only on the final part of each path.

The paper reader approved the revised proof. They suggested one further reminder about enlarging the exceptions to include F ∪ D. This is harmless. Membership in P_F(z) already excludes F, the revised sentence excludes D, and reaching a term by a path avoiding F ∪ D excludes that union at both endpoints. The Lean convention is recorded below.

## Independent formal reading

A different reader inspected the six new modules, their dependencies and the manuscript. The reader confirmed the directions of the two serializations, the rotation of the crossing, the finite exceptions and the combination of two representatives. The review raised three points about scope.

1. The predicate [AllAt](../formal/FrontierResearch/BoundaryCriterion.lean#L13) asks only for access to candidates. The separate [simultaneous](../formal/FrontierResearch/BoundaryCriterion.lean#L28) theorem gives the stronger statement. Its quantifier ranges over every z in the class with infinitely many [periodic predecessors](../formal/FrontierResearch/SourcesCriterion.lean#L16). Periodicity applies to the predecessor. No such assumption is made about z.
2. The [chain control](../formal/FrontierResearch/BoundaryExamples.lean#L18) states uniqueness of the eligible term and nonperiodicity of each ordinary successor. The sentence identifying the two periodic terms of the image is a short deduction from Proposition 12.5. [Classification](../formal/FrontierResearch/EndChain.lean#L87) supplies Pₙ, [exact membership](../formal/FrontierResearch/BoundaryStep.lean#L21) gives P₀ ⇒ Pₙ and [the edge equivalence](../formal/FrontierResearch/EndChainTail.lean#L24) gives exactly n = 0 or 1. Both are [periodic](../formal/FrontierResearch/EndChainTail.lean#L35). This combination has no separate theorem name.
3. [Totality](../formal/FrontierResearch/BoundaryCode.lean#L80) is for one numerical program. It computes [the list](../formal/FrontierResearch/BoundaryCode.lean#L64) and terminates on every natural number by [surjectivity](../formal/FrontierResearch/BoundaryCode.lean#L67). The program need not recognise eligibility or solve any path problem. The [strategy theorem](../formal/FrontierResearch/BoundaryPair.lean#L86) takes the universal pair property as an assumption.

After checking these declarations the formal reader withdrew all three concerns. The revised example points directly to the edge formula and the program description specifies numerical list codes.

## Integration checks

* [Prefix](../formal/FrontierResearch/BoundaryStep.lean#L39) and [suffix](../formal/FrontierResearch/RaySerial.lean#L22) each assert existence of a serialization. They are used separately. Both process a selected root last, including when it duplicates or erases the argument.
* [Avoid](../formal/FrontierResearch/EndAvoid.lean#L16) checks edge sources. [Linked](../formal/FrontierResearch/BoundaryStep.lean#L18), [Pred](../formal/FrontierResearch/SourcesCriterion.lean#L16) and [Candidate.out](../formal/FrontierResearch/BoundaryCriterion.lean#L22) supply the endpoint checks. For (E), add the finite deletion to the exceptions if needed.
* The [pair condition](../formal/FrontierResearch/BoundaryPair.lean#L15) quantifies over all finite lists. [Combination](../formal/FrontierResearch/BoundaryPair.lean#L40) uses it after enlargement. A witness outside the enlarged deletion is outside the old exceptions, even if its path has length zero. No implication for a test at only one deletion is used.

[Lean 4.33.1](../results/boundary.json) passed single-threaded clean compilation and fresh kernel replay. The first 1,818 entries in the axiom inventory did not change. Of 45 additions, one uses only `propext`, 20 also use `Quot.sound` and 24 additionally use `Classical.choice`. All 34 infrastructure tests passed. No bounded search supplies a premise.

[Both papers](../results/boundary-paper.json) rebuilt byte for byte from a clean archive and from the standalone ZIP. All 13 article pages and working paper pages 1–62 match the previous inspected render. The integrator inspected pages 63–84. The [declaration guide](../output/pdf/contractions.pdf#page=71) links the proof revision. All earlier labels, citations and PDF links were retained. The first build preceded the replay receipt and correctly rejected that missing link. The completed sources passed all checks. All 14 external source links responded, including the survey on retry. [Issue 108](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/108) records the combined checks, remote files, CI and release of the paths.
