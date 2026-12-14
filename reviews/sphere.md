# Internal review of finite certificates on two layers

14 December 2026 · Internal AI review · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/110) · [Lean](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/5187de1d86228c51b7b5133efdf4eca6a8b7d47a) · [Manuscript](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d87284763f8b45956abc65fa3834d75f922ad9c3)

The [original question](../research/problem.md) allows expansion for the meeting strategy. [Q005](../research/questions/Q005.md) allows only contractions and fixes normal forms. [Theorem 30.1](../output/pdf/contractions.pdf#page=66) gives a test for [Q006](../research/questions/Q006.md), a sufficient condition for Q005. The equivalence concerns the condition. Neither the condition nor the existence of the desired strategy has been established.

## First reading from the manuscript

A reader worked from the original problem and the [paper before revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/5d8e77f7a40611eedc515876da8ad53b8a941cf3) without Lean or earlier reviews. They recovered the bound from L+1 iterates under dᵖ on a list of length L and cancellation on the cycle. They reconstructed necessity using the finite exception set from Section 29 and sufficiency by the last exit along a periodic parallel path from Section 8. They checked that a single stage can dominate both the radius gap minus one and every length in a finite family. They found no error in the equivalence or in the added remark.

The reader asked for greater clarity on five points. The [revised proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d87284763f8b45956abc65fa3834d75f922ad9c3) makes n an explicit input, references recurrence and explains why the first assertion is vacuous in the finite case. The section fixes p > 0 above the theorem. The program takes p−1. Every natural number [codes a quadruple](../formal/FrontierResearch/SphereCode.lean#L77) and the text now explains decoding. The final paragraph distinguishes failure at a stage from failure at every stage for one valid triple.

The reader confirmed the changes resolved the concerns. The step from recurrence to reachability uses confluence, as explained [earlier in the paper](../paper/contractions.tex#L205). If x is convertible to a periodic t, take a common reduct. Recurrence takes that reduct back to t. The bound h is for one finite test. There is no bound asserted for an accepting stage.

A second paper reader independently reconstructed the theorem, example and remark and accepted the revised text. They also suggested making the union of the balls, the confluence step and the excluded successor explicit. In Example 30.3, [chainRange](../formal/FrontierResearch/SphereExamples.lean#L21) gives Pₙ₊₂ outside Bₙ₊₁. If the intermediate term were in Bₙ its ordinary step would put Pₙ₊₂ in Bₙ₊₁. In the example J is the term V V from Proposition 12.5. Elsewhere J(F) denotes the parallel image of a set. The notation was retained for consistency with the earlier results.

## Comparison with Lean

A different reader checked the formal revision against the manuscript and the [added remark](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/dfc25ff481a4a1877557145612d8148cb151a7ea). They confirmed the positive return convention, cancellation bound, finite and infinite cases, last exit, transport to arbitrary deletions, path tests, all-input coding and controls. They found no objection to the theorem or its quantifiers. Their review was static. The independent kernel check is recorded below.

Two limits matter. The new remark is a paper deduction. Also [Sphere.total](../formal/FrontierResearch/SphereCode.lean#L84) computes the Boolean value for a supplied stage. It does not find the first accepting stage. To clarify the connection, [Sphere.strategy](../formal/FrontierResearch/SphereCheck.lean#L103) uses eventual acceptance only to recover (E). [Ends.program](../formal/FrontierResearch/EndProgram.lean#L44) uses its own tests of finite tables. It does not search for a stage of the new checker.

## Checks on the argument

* **Last exit.** An early objection concerned a parallel path re-entering the deleted ball. The proof takes the last visit to the outer ball. The [inductive proof](../formal/FrontierResearch/SphereCriterion.lean#L49) allows each re-entry and starts the invariant again on the next exit. The strict inequality m > n puts the entire one-step parallel image of Bₙ in Bₘ. This is exactly what [serialization](../formal/FrontierResearch/BoundaryStep.lean#L60) needs after the exit.
* **Choice of start.** For [Remark 30.4](../output/pdf/contractions.pdf#page=67) take the last vertex in Bₙ₊₁ itself. Its successor is outside Bₙ₊₁ so that vertex cannot be in Bₙ. All subsequent edges serialize outside Bₙ. This gives a start that may depend on the target. The [integer line](../research/approaches/A042.md) separates this conclusion from access by one start in an abstract graph. The remark is an ordinary proof.
* **Endpoints.** [Avoid](../formal/FrontierResearch/EndAvoid.lean#L16) checks edge sources. In [Pass](../formal/FrontierResearch/SphereCriterion.lean#L11) both layers exclude the deletion when m > n. A route may append a deleted vertex but cannot leave it. For (E) one may add F to the exceptions. In the converse, all generated paths start at reducts of the centre. Only forbidden reducts need [absorption](../formal/FrontierResearch/SphereList.lean#L39).
* **What is formal.** [Soundness](../formal/FrontierResearch/SphereCheck.lean#L66) and [completeness](../formal/FrontierResearch/SphereCheck.lean#L75) prove the exact equivalence with eventual success. The precise length interpretation of the h rounds follows on paper by induction on the [route definition](../formal/FrontierResearch/SphereCheck.lean#L14). There is no separate formal theorem measuring every path in the list. [Totality](../formal/FrontierResearch/SphereCode.lean#L84) concerns one bounded stage on any natural input. [Universal eventual acceptance](../formal/FrontierResearch/SphereCheck.lean#L91) remains an assumption.

## Verification

[Lean 4.33.1](../results/sphere.json) passed clean compilation, 1,904 exact axiom checks and fresh kernel replay. All 1,863 earlier inventories are unchanged. Among 41 additions, one uses only `propext`, 18 also use `Quot.sound` and 22 additionally use `Classical.choice`. All 34 infrastructure tests passed.

An execution check on P₀ with period proposal one gave ball list lengths 8 and 60 at radii 1 and 2. The first two layer lists had lengths 1 and 2. Each has just one distinct term by [chainLayer](../formal/FrontierResearch/SphereExamples.lean#L49). Stage zero rejected and stage two accepted at radius zero. A variable passed at zero. I I with proposal one failed at two. The [general control proofs](../formal/FrontierResearch/SphereExamples.lean#L94) supply the universal statements.

[Paper checks](../results/sphere-paper.json) cover both PDFs, the standalone source build and the existing links. The original article, its appendix and the previous results in the working paper are unchanged.
