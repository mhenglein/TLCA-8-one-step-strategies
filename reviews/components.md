# Internal review of recurrence under separation

14 December 2026 · AI-assisted internal review · [Review scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/96) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/08a3fa1e5137088131037b4dbf3f275b931361d4) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/2097709aed469a8dfafdef14daf183464c1bcec3) · [Theorem 26.5](../output/pdf/contractions.pdf#page=55)

## Scope

[C079](../research/claims/C079.md) assumes two matching active applications with no common surviving periodic predecessor for the same finite deletion. It gives a necessary condition on the two component classes. It assumes no confinement direction in advance. Neither a separated pair nor an implication from two infinite families back to separation is proved. The [worked example](../research/claims/C080.md) passes the pair test with every matching active application for the specified deletion. Q005 and Q006 remain open.

## Challenge and resolution

One reader challenged the derivation for the unconfined component. They accepted the inference of a finite set of reducts on the confined side, but objected to assuming both sides confined or inferring recurrence from finiteness. They also noted that distinct confined components need not be equal. Those objections would invalidate either shortcut.

The proof uses [supply](../formal/FrontierResearch/ComponentSupply.lean#L22) twice, as written out in [pass](../formal/FrontierResearch/ComponentHits.lean#L23). The input to the second choice is the result of the first. Its depth can be larger and depends on that result. No previously specified target pair need be reached. With the left side protected, the middle paths are p q →* p q′ →* p′ q′. All left sources stay among the reducts of c, outside L. No condition on q′ and R is needed. For a protected right side the paths are p q →* p′ q →* p′ q′ and all right sources stay outside R. [hits](../formal/FrontierResearch/ComponentHits.lean#L38) therefore needs no confinement hypothesis.

The same reader rechecked the expanded proof and both declarations. They withdrew the objection, confirmed the finite descent and the last path argument, and reported no remaining defect. The two explicit path orders above also record the minor exposition suggestions in that reading and the fresh paper reading.

## Independent mathematical reading

A fresh reader examined the original problem and relevant paper sections including 21, 22 and 26 before looking at any Lean, issue discussions or previous reviews. They reconstructed the two choices, checked the minimal-intersection argument and the finite and infinite conclusions, and found no defect. They suggested spelling out the right-protected path given above. The paper says which component changes first. The reader also checked the revised recurrence explanation and pages 54–56.

## Independent formal reading

A separate reader inspected the five new modules and their definitions and dependencies. They confirmed [finite descent](../formal/FrontierResearch/ComponentSupply.lean#L54) by list induction, [recurrence of the selected children](../formal/FrontierResearch/ComponentHits.lean#L56), and both orientations of the [path argument](../formal/FrontierResearch/ComponentObstruction.lean#L25). [The precise conclusion](../formal/FrontierResearch/ComponentObstruction.lean#L43) is a disjunction of two conjunctions. In either orientation both requirements hold simultaneously.

[Family](../formal/FrontierResearch/ComponentFamilies.lean#L18) supplies a member outside every finite list. The supporting applications are allowed to depend on the members. [Enclosed](../formal/FrontierResearch/ComponentFamilies.lean#L26) includes a nonemptiness witness. [Avoid](../formal/FrontierResearch/EndAvoid.lean#L16) tests edge sources. The family endpoints are explicitly outside the projection, and the active origins are outside the original deletion. In the [control](../formal/FrontierResearch/ComponentExample.lean#L60) the left projection is missed altogether by recurrent members, despite the failure of the left test. No reviewer ran builds.

## Verification

* [Formal receipt](../results/components.json). Lean 4.33.1 used one thread on a clean clone. All 1633 exact inventories and fresh kernel replay passed. The 1614 earlier inventories are unchanged. All 34 infrastructure tests passed. There were no registered experiments.
* [Publication receipt](../results/components-paper.json). Clean source and standalone package builds both matched the two PDFs and the ZIP byte for byte. The original article, both appendices, bibliography, style and Sections 1–25 of the working paper are unchanged. The earlier part of Section 26 now explicitly derives exclusion of q via the reverse span. All 139 previous working paper labels and all earlier citations and Lean links remain.
* All 86 pages were rendered. The 13 main pages and working paper pages 1–53 match the previously inspected images. We inspected the changed pages and rechecked pagination after expanding the opening of Section 26.1. Theorem 26.5 and its link target are both on page 55. The argument continues on page 56.
* All 86 and 664 earlier distinct URLs were retained. All 575 pinned Lean declaration links were checked at their revisions. The 14 external document locations returned HTTP 200. Live appendix links were updated.
* [Issue 96](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/96) records integration, public readback, CI and the release of paths. [Issue 97](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/97) separately tests whether the two families can exist in beta reduction.
