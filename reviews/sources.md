# Internal review of the periodic predecessor test

14 December 2026 · AI-assisted internal review · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/101) · [Lean proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/9b471a257b275ac5b49f2c68967292125686f38f) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/6f58a6962400b083ba94212ad5e03aee5c4c6a67) · [Section 27](../output/pdf/contractions.pdf#page=58)

## Verdict and limits

[C083](../research/claims/C083.md) characterizes the **global** finite avoidance assertion. The two independent readings passed. The intersection hypothesis itself is open. A positive answer would imply [Q005](../research/questions/Q005.md). A negative answer would refute [global finite avoidance](../research/questions/Q006.md) without ruling out other strategies. The uniform enumeration of the sets is an observation on paper. There is no infinitude or disjointness test here.

## First reading from the paper

A fresh reader read the original problem and [the new section](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d0ad832e6f79808855aa5fe4332c72b067e65713) without opening Lean or prior reviews. The reader recovered the two implications. After enlarging F by a finite H, one surviving periodic source reaches almost all periodic terms. Every infinite P_F(z) in that class contains a term outside those exceptions. The final path to z may use H. For the converse, the infinitely many periodic terms served by an active origin return to it. Apply the intersection hypothesis in each instance of the global pair criterion. The proof never assumes that two arbitrary targets have matching components.

The reader challenged the jump from almost all periodic targets to every displayed target in Example 27.2. The latter statement holds because the targets have additional paths between them. For each n choose k with the term of index n+k outside the finite exception set. From that term peel k layers off both stacks. This second path avoids the original F. The starting term does not depend on n.

The [first revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/df8f603f1910e240262c8ddcfcff3e8061664854) gives that path, fixes the index convention and states the dependence of the source on F, H and the radius. It uses general serialization from Section 6. The [final revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/6f58a6962400b083ba94212ad5e03aee5c4c6a67) spells out why both span endpoints miss the parallel ball of the deletion. The reader rechecked the changes and reported no remaining objection.

## Independent formal reading

Another reader checked the three Sources modules and underlying definitions without running builds. The checks passed.

* [Pred](../formal/FrontierResearch/SourcesCriterion.lean#L16) requires a periodic starting term and an ordinary contraction path. It excludes both endpoints from the deletion, including for a length-zero path. [Many](../formal/FrontierResearch/SourcesCriterion.lean#L19) requires a member outside every finite list. [Rotor.join](../formal/FrontierResearch/RotorTest.lean#L19) equates the common-reduct relation with conversion on arbitrary terms.
* [Active origins](../formal/FrontierResearch/SourcesCriterion.lean#L32) have many surviving periodic predecessors in the right class. The [reverse implication](../formal/FrontierResearch/SourcesCriterion.lean#L38) uses [Origins.criterion](../formal/FrontierResearch/OriginsPair.lean#L68) for the restricted classes where it suffices to prove the pair test. This is a global inference. The paper makes no local converse for arbitrary classes.
* [Together](../formal/FrontierResearch/SourcesTogether.lean#L33) chooses the source after both finite lists and the radius, before any eligible target. Reflexivity allows shorter parallel spans and radius zero. Paths between the source and ball members avoid both lists. The witness path from the source to each eligible target must avoid only the first list. In Lean, [Ends.choose](../formal/FrontierResearch/EndAvoid.lean#L37) implements the extra exclusion through a cofinite predicate and weakens the path restriction back to the first list.
* [The positive example](../formal/FrontierResearch/SourcesExamples.lean#L18) needs no global assumption. In the [second example](../formal/FrontierResearch/SourcesExamples.lean#L76), deleting the two H phases instead of the P phases is essential. The empty path gives membership. The classification of the four phases and the forced first step rule out every other periodic predecessor for each target. The two targets are convertible and the sets are disjoint. Neither set is infinite.

## Verification

* [Formal receipt](../results/sources.json). A single-thread clean clone with Lean 4.33.1 passed 1685 exact axiom checks and fresh kernel replay. All 1661 earlier inventories are unchanged. All 34 repository tests passed. There were no registered experiments.
* [Paper receipt](../results/sources-paper.json). Both PDFs and the standalone ZIP reproduced byte for byte from a clean source archive and the ten standalone files. The original article, both appendices, style, bibliography, preceding mathematical sections, 146 prior working paper labels, citations and declaration links are preserved.
* All 89 pages were rendered. The 13 original pages and the first 57 working paper pages matched the prior inspected renderings exactly. We inspected the changed pages, including the shifted declaration index and appendices. The two revisions changed only page 58 visually and that page was rechecked. The index starts on page 59 and the new declaration links are on page 64.
* All 86 and 699 distinct earlier PDF URLs remain. All 603 pinned declaration lines were checked at their exact revisions. All 14 external source locations returned HTTP 200. Live appendix and index links were updated.
* [Issue 101](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/101) records integration, public checks and release of paths. The checks are internal. No external review is claimed.
