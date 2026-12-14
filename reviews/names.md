# Internal review of selection at the root

14 December 2026 · AI-assisted review · [Review scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/90) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/812a1fd89dfe87638c0f83dd1a11597817cbdab7) · [Manuscripts](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/17a7c2a3da4269c4d4e4bff549f0078511c890bd) · [Section 24](../output/pdf/contractions.pdf#page=48)

## Statement and challenge

The [formal equivalence](../formal/FrontierResearch/NamesEquivalence.lean#L51) compares two existence statements about computably enumerable sets. Only the [strategy implication](../formal/FrontierResearch/NamesEquivalence.lean#L62) concludes [Q005](../research/questions/Q005.md). The proof gives no unconditional list. A failure has infinitely many periodic terms and violates [(E)](../research/questions/Q006.md).

An early objection was that two names may be discovered to be convertible only after both have been accepted. The [merger](../formal/FrontierResearch/NamesChoice.lean#L69) is not valid for arbitrary lists. Original names are unique by hypothesis. The supplementary report is an exact finite set of periodic terms in one class. A candidate conflict with an original name is therefore decidable by membership when the second report appears. The earlier evidence wins, with original names first in a tie. A delayed original report can lose to another term in the [six-phase example](../formal/FrontierResearch/NamesControls.lean#L47). Neither test needs to know when no further names will appear.

## Independent formal reading

The reader examined the pinned proof at 812a1fd, including the inherited enumeration and uniqueness definitions. They found no semantic or quantifier error. A root redex is syntactically an application of a lambda. Its arguments may be open. In the general predicate only periodic members count. Taking the first root phase therefore includes testing for periodicity. Merely filtering the original names for a root redex would not implement this step.

The reader traced the reverse construction from finite reports and the given root set through structural closure. The final list includes variables, abstractions and suitable products. The tests inspect finite evidence. Coverage and uniqueness are proof obligations, never runtime questions about infinitude or a negative conversion result. They confirmed the role of the [finite sibling](../formal/FrontierResearch/NamesWrapper.lean#L45) under the explicit hypothesis of a failure. We retain the distinction between the root restriction on the input list and the unrestricted output list.

## Independent mathematical reading

A separate reader examined Section 24 and its dependencies at 17a7c2a before consulting any Lean files or earlier reviews. They reconstructed the priority rules, coverage by induction including finite factors, and the implication to Q005. They found no fatal gap and confirmed the corrected build command. They suggested naming the product argument separately. We retain its proof in Section 13 and point to the two cases again in Section 24. The finite certificate explicitly requires each entry to reach every entry. Throughout Section 24 a failure requires infinity. The broader induction asks only that (E) be false.

We disagree with the reader's suggested shortcut in the forward direction. A reported periodic term in a class containing a periodic root redex need not itself be one. In [the six phases](../formal/FrontierResearch/PeakTerms.lean#L15), the left child of the initial term is an application, but [phase 2](../formal/FrontierResearch/NamesControls.lean#L36) is a root redex. The product argument applies only if **no phase** is a root redex. We retain the [first phase search](../formal/FrontierResearch/NamesFirst.lean#L27). No assumption about the existence of an infinite failure is needed to disprove that structural shortcut.

## Reproduction and editorial checks

* [Formal receipt](../results/names.json). The fresh clone passed 34 infrastructure tests, 1541 exact axiom inventories and fresh kernel replay, including 57 new inventories. Lean 4.33.1 ran with one thread. The manifest had no registered experiment.
* [Publication receipt](../results/names-paper.json). Both PDFs and the source ZIP rebuilt byte for byte from a clean archive and the standalone package. We rendered all 80 pages. The earlier inspections apply to identical renderings on pages 3–47 of the working paper and all except page 12 in the article. We inspected all changed pages for spacing, formulas, links and transitions. All 122 previous working paper labels remain. Sections 2 through 23 and both bibliographies are unchanged. We checked 509 distinct pinned Lean declarations.
* [Copyable commands](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/91). The source in both papers previously produced a single en dash. The new build check rejected each old PDF. Both pypdf and Poppler now recover `python3 paper/build.py --check`. This was the only extracted text change in the original article. No changes to the four answers, authorship or disclosure.
* [Integration](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/90) records the released revision, public readback, CI and path release.
