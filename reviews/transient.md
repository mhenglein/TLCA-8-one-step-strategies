# Internal review of closed representatives

14 December 2026 · AI-assisted internal review · [Review scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/92) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/6221550df773e4406a9a9589471caf385fd17720) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/c1a836bea8f98bae57c4aff763b4c6f33d4c56b9) · [Section 25](../output/pdf/contractions.pdf#page=50)

## Scope and risk

[The criterion](../formal/FrontierResearch/TransientProgram.lean#L75) equates the general list premise with the closed root premise. [The strategy implication](../formal/FrontierResearch/TransientProgram.lean#L78) assumes such a list. Neither the list nor the strategy is constructed unconditionally. No converse from a strategy to a list is shown.

The investigation began with the suggestion to mark every copy. The test now quantifies over every preimage, including the one reached by lifting a return path. One preliminary reading described the projection direction backwards. The [actual lemma](../formal/FrontierResearch/EndSealEqual.lean#L30) takes w →* v to v →* dʲw for some j. This is what ensures the loss of the fresh variable in late iterates. Newly generated copies may remain literal. [The example](../formal/FrontierResearch/TransientLiteral.lean#L66) checks precisely this possibility.

## Independent formal reading

An independent reader inspected the formal revision at 6221550 without running builds. They found no fatal gap. They checked that the candidate list includes transient preimages, the repeated samples imply periodicity at the stated cutoff, and recurrence gives the right direction of scope transfer. The two path lifts, choice independent of the supplied period, reduction of the depth bound, within-class injectivity, surjectivity, numerical program and three examples were checked against the Section 24 premise.

We sharpen one point in the reader's explanation of root reflection. A closed nonabstraction can still be a root redex, for instance Ω. To handle a whole variable being replaced, the [actual markers](../formal/FrontierResearch/TransientSelect.lean#L37) always start with an application of Ω to another argument. Hence the [variable case](../formal/FrontierResearch/TransientStep.lean#L32) also works. The reader explicitly distinguished the assumed enumeration from an unconditional strategy.

## Independent mathematical reading

A fresh reader examined the original TLCA statement, the problem record, Sections 1, 12, 13 and 23–25, and the rendering at 4961713. They did so before any Lean files or prior reviews. They reconstructed the finite preimages, return bound, choice of marker, bijection and preservation of failure. They found no counterexample or visual defect. Their verdict was conditional on clarifying three parts of the presentation.

[The revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/c1a836bea8f98bae57c4aff763b4c6f33d4c56b9) defines the closing depth and recursive list explicitly and derives the return length (j − i)p. It labels both implications of Theorem 25.1. Lemma 25.4 now spells out scope, the two thresholds, the common multiple, the lifted periodic preimage and the exclusion of full cycles needed to repair an avoiding path. No Lean files changed in that revision. We repeated clean builds, checked destinations again and inspected every page that changed after revision.

The same reader rechecked the revised proof and pages 50–53. They confirmed that all three concerns were resolved and found no new mathematical or rendering defect. The page 52–53 break falls within an ordinary paragraph. Neither reader ran builds. The checks below were done separately.

## Reproduction

* The [formal receipt](../results/transient.json) covers 310 inputs. Lean 4.33.1 ran with one thread in a clean clone. All 1590 exact inventories and fresh kernel replay passed, together with 34 infrastructure tests. There were no registered experiments. The previous 1541 inventories are unchanged. The 49 additions include the size implication and controls. [Section 13](../formal/FrontierResearch/EndSealRoot.lean#L22) and [Section 20](../formal/FrontierResearch/TrapCriterion.lean#L67) use that implication. Their conclusions are unchanged.
* The [publication receipt](../results/transient-paper.json) covers both articles, the bibliography and the standalone ZIP. The PDFs and ZIP were identical after both clean builds. The first article, both appendices, the style, bibliography and Sections 2–24 of the working paper are unchanged. All 127 previous working paper labels, citations and pinned declarations remain. We rendered all 83 pages. The original article and working paper pages 3–49 match the earlier inspected renderings exactly. We inspected the changed pages, including formulas, transitions, the declaration index and the appendices.
* The earlier 86 and 611 distinct URLs are retained. All 537 distinct pinned Lean declaration links reach the intended revision and declaration lines. All 14 non-repository document URLs returned HTTP 200, including the survey after a timeout and retry.
* [Issue 92](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/92) records integration, public readback, CI and the release of paths.
