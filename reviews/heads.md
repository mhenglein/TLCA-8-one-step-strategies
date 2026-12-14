# Independent checks of the closed root reduction

13 December 2026 · [Assignment](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/59) · [Lean](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/b6be87c0756e9762f68869ef372e3b5640b39e4e) · [First typeset argument](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/a0dbc97ebd5fe4930d31e3aa15f2c885381b1a94) · [Revised argument](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/324da3c39414e139006be776e0d9a48aa984a446)

Internal AI-assisted readings. The target is [C040](../research/claims/C040.md), an equivalence between two forms of a sufficient condition. [Q005](../research/questions/Q005.md) remains open. The approved problem and original article have not changed.

## First readings before Lean

A reader checked the ordinary argument in [issue 57](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/57) before formalization. They supported stripping a lambda and decomposing the periodic subset of a class when a root redex never appears. Their warning about projecting even nonperiodic forbidden subterms matters. Taking two cofinite sets separately could also leave infinitely many exceptions in a product. The proof fixes a safe coordinate during each move. With exactly one infinite factor it moves the finite coordinate first.

I rejected the reader's stronger claim that a failing class itself must contain a periodic root redex. [Binder reflection](../formal/FrontierResearch/EndSealControls.lean#L25) shows that a failure would remain a failure under a lambda. Every periodic member of that new class would be an abstraction. The conclusion quantifies over some failing class.

A second reader reconstructed the marker argument from the question and manuscript without Lean. They advised withholding the theorem over three objections. All were worth making explicit in [Section 13](../output/pdf/contractions.pdf#page=20).

* A contraction can manufacture a marker. The reader proposed applying a duplicator to Ω to obtain an application of copies of Ω. Decoding each endpoint separately really would fail. Instead the proof reads the source once, lifting the return path from the specified preimage. Copies newly formed by reduction remain literal. The revision gives this example and explains the step argument, including capture, duplication, erasure and self-steps. See [path lifting](../formal/FrontierResearch/EndSealPath.lean#L103) and [recovery](../formal/FrontierResearch/EndSealEqual.lean#L39).
* Simply developing both endpoints of w →* x gives the wrong orientation. The actual [projection induction](../formal/FrontierResearch/EndSealEqual.lean#L30) maintains wᵢ →* dⁱw after i steps from w. Project the next edge against this path. At the last index j this gives x →* dʲw, excluding the fresh variable.
* The reader objected that eventual equality leaves early corrections unprotected. Without marking the two preimages need only agree eventually. With marking they already agree at index zero. [Commutation](../formal/FrontierResearch/EndSealPath.lean#L54) gives equality of marked images at every index, so [the exclusion of full cycles](../formal/FrontierResearch/EndSealEscape.lean#L43) protects even the first segment.

On rereading the revision, this reader withdrew the three objections. They suggested clarifying the binder and indexing conventions. Here and throughout, substitution avoids capture, and the de Bruijn proof shifts the free index under each lambda. A copy already present in the preimage can be contracted there and reproduces itself. The proof numbers each serialization by its endpoint. In particular the first segment ends at d¹v. These conventions give the same paths.

## Separate formal reading

A third reader began with the original problem sheet, the project question and its stronger variant. The sheet lists the four combinator results and warns that lambda residuals can change structure. The project uses Statman's report to fix the exact steps. The stronger question rules out expansions and the finite deletion test is a further, sufficient condition.

After that reading the reviewer checked all ten new modules. The definitions of periodic membership, stability, and ordinary versus parallel steps agree with the statements. They checked both product cases, fresh variables under binders, recovery despite manufactured copies, surjectivity by a late iterate, and endpoint correction. They found no substantive defect. The closed criterion allows arbitrary positive periods. Neither implication asserts that every closed periodic root class passes the test.

The [final edit](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/229bed7d50e114d11a7b54902d3802f7a077538a) makes the induction parameter exactly the least closing depth, clarifies binder renaming and literal copies, and numbers the segment from dⁱv to dⁱ⁺¹v. I checked the corrections against [the induction](../formal/FrontierResearch/EndSealRoot.lean#L15) and [the segment proof](../formal/FrontierResearch/EndSealEscape.lean#L43). Only pages 21 and 22 changed in the rendered document. No substantive objection remains.

## Reproduction

The [clean Lean check](../results/heads.json) covered all 169 proof inputs, 747 exact axiom reports and fresh kernel replay. The 34 infrastructure tests passed. No new axiom was added. The proof uses classical reasoning in propositions, with the numerical construction of C038 unchanged.

The [paper check](../results/heads-paper.json) covers the 13-page article, the 36-page working paper with its appendices and the source archive. The previous article is byte-identical. Pages 1 and 3–19 of the working paper were pixel-identical after rendering. I inspected the other pages, including the entire new proof, all declaration links and the reflowed appendices. All old PDF URLs remain. The external document URLs responded, and all 228 distinct pinned Lean links resolve to declaration lines. The new proof results are separate from the illustrative calculation in [issue 60](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/60).
