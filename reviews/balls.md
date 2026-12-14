# Internal review of parallel balls and two erasers

14 December 2026 · AI-assisted internal review · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/99) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/db462db3a6713b2c8fa657f703830ed19942e24a) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/39773a56a18939507aaa7c7072f49ba3d3148224) · [Section 26.2](../output/pdf/contractions.pdf#page=56)

## Scope

[C081](../research/claims/C081.md) and [C082](../research/claims/C082.md) concern one necessary condition for separation of matching active applications. The example establishes the weaker condition on the infinite side. The second result requires larger sets of endpoints within each family. Neither result provides separated origins, explains how to handle nonmatching applications, or proves or refutes the strategy. The [four original answers](../research/problem.md) use their original step conventions.

## An objection to recurrence

An independent reader initially proposed the following path from Pᵢ. Contract to Hᵢ, reduce under the binder and substitute Dᵢ. The reader obtained Pⱼ Dᵢ Dⱼ, whose two extra arguments could have prevented recurrence. On rechecking the application tree the reader withdrew that objection.

With j = 1−i, the body has the form Dⱼ X z Dⱼ, where X is Dⱼ Iᵢ z Dⱼ. Contracting Dⱼ X erases all of X. The body becomes Eⱼ z Dⱼ. Substitution of Dᵢ for z leaves exactly Pⱼ. The other internal choice contracts inside X, preserving the outer eraser. [Two complete developments](../formal/FrontierResearch/BallsTower.lean#L36) give Pⱼ. Periodicity implies recurrence by [Periodic.recurs](../formal/FrontierResearch/BlockRule.lean#L34). The [complete case analysis](../formal/FrontierResearch/BallsBoundary.lean#L61) then checks the bound for the whole recurrent set.

## Paper reconstruction

A fresh reader worked from the problem and [first version](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/80f35c71515fadafd55166bdefdb2fe7fd9cdd71) of the new section without Lean or earlier reviews. Under right confinement the reader took **all** matching applications with recurrent children and safe return paths in both directions. Given radius n and extra set H, the centre exclusion at depth k uses the enlarged rectangle with sides L ∪ H and R. At depth k+n the exclusion uses L and R. An arbitrary endpoint on the left keeps the very same right witness. The reader recovered both orientations and the argument excluding paths between the two families, then checked each one-step branch and development in the table for both indices. In particular the payload in Qᵢ may contain the variable bound by its surrounding lambda.

The reader requested a clearer distinction between the two exclusions, a recursion for both infinite sets and a path displaying the two initial terms. The [revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/39773a56a18939507aaa7c7072f49ba3d3148224) includes all three. The reader rechecked it and found no remaining issue. Only pages 56–57 changed visually. We re-rendered both PDFs and inspected the two revised pages. All link targets and page locations were unchanged.

## Lean readback

A separate reader inspected all five Balls modules and the imported definitions at the proof revision. The formal statement passed. The reader checked the two orientations, the order of choices, source and endpoint conventions and the six-form induction. The reader performed a source review. The clean runs below are separate evidence.

* [Large](../formal/FrontierResearch/BallsLarge.lean#L20) chooses a centre after the radius and finite list, then includes every endpoint of that span. Parallel reduction allows reflexivity. Shorter spans can therefore be padded. The extra list restricts only the centre. Neither the centre nor an entire family has to be invariant under unlimited reduction.
* [Around](../formal/FrontierResearch/BallsCenter.lean#L20) covers application endpoints. A root step can change the component classes. To put a child in the same family, [first](../formal/FrontierResearch/BallsLarge.lean#L23) and [second](../formal/FrontierResearch/BallsLarge.lean#L36) keep the other child fixed. Each uses the same witness for the entire ball. [Split](../formal/FrontierResearch/BallsLarge.lean#L50) requires the same families for every radius. In the [main implication](../formal/FrontierResearch/BallsLarge.lean#L54) the finite projection on the other side contains every recurrent member of that component class.
* [Avoid](../formal/FrontierResearch/EndAvoid.lean#L16) checks edge sources. Both endpoints of the forbidden cross-path are members of their respective families and hence outside the projection. No relaxation at a last edge is involved.
* [Form](../formal/FrontierResearch/BallsBoundary.lean#L29) allows an arbitrary term in the argument of S and under the binder of Q. Closure is one-way. No converse saying every such expression is reachable is needed. [Boundedness](../formal/FrontierResearch/BallsBoundary.lean#L119) uses recurrence of the target to reach it from P₀. The named terms are closed by inspection of the displayed syntax. The Lean result is on unrestricted terms and does not separately assert syntactic closedness of the example.

## Verification

* [Proof receipt](../results/balls.json). A clean single-thread run with Lean 4.33.1 passed fresh kernel replay and all 1661 exact axiom checks. The earlier 1633 inventories are unchanged. The 34 repository tests passed. No experiments were registered or run.
* [Paper receipt](../results/balls-paper.json). A fresh source archive and standalone ZIP produced the same two PDFs and source ZIP byte for byte. The original article, both appendices, bibliography, style and preceding proofs are unchanged. All 143 earlier working paper labels, all citations and the old declaration links remain.
* All 88 pages were rendered and inspected. All 13 original pages and the first 55 working paper pages are pixel-identical to the last reviewed edition. Theorem 26.8 is on page 56 and Proposition 26.9 on page 57. The declaration index starts on page 58. The new links are on page 63.
* All 86 and 683 distinct earlier PDF URLs remain in the two papers. All 589 pinned declaration links were read back at their exact revisions. All 14 external source locations returned HTTP 200. Live appendix links were updated.
* [Issue 99](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/99) records public verification and release of paths. These are internal checks, without external peer review.
