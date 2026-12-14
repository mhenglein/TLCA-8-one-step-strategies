# Internal review of access to an active application

14 December 2026 · AI-assisted internal review · [Review scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/94) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/a2a2866c0e5dd12a3e0aae97058d90e1d1747933) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/a9b12e38822a8128ea37512b21db9c4efcc20556) · [Section 26](../output/pdf/contractions.pdf#page=53)

## Scope

For one finite deletion and one [active](../formal/FrontierResearch/OriginsActive.lean#L14) application, at least one component test works on all matching inputs. [Matching](../formal/FrontierResearch/SidesChoice.lean#L16) requires separate conversion of the two children. The proof gives no algorithm to select a side from the deletion and the origin. [Separation](../formal/FrontierResearch/SidesSeparation.lean#L44) is a hypothesis. [The control](../formal/FrontierResearch/SidesExample.lean#L58) shows that the left side can fail in a class satisfying (E). We have no separated pair, no general proof of (E), and no general contraction strategy. The four original answers are unchanged.

## Initial objection

An independent challenge to the initial idea found a genuine gap. Comparing the children with common reducts does not suffice to reach the exact children of a served term. In a product of two chains u → p → f and v → q → a, deleting p a and f q prevents every interleaving from reaching f a. This is a warning about the argument. It supplies no active beta example. Also, [C037](../research/claims/C037.md) precludes assuming component conversion and the [failed swap](../research/questions/Q006.md) precludes moving arbitrary internal steps across a head contraction.

The proof uses neither direct access nor a backwards swap. The [bound](../formal/FrontierResearch/SidesProject.lean#L16) gives access to developed children, uniformly in the later reduct. The [cycle exclusion](../formal/FrontierResearch/SidesProject.lean#L42) gives a safe return that the two finite chains need not have.

## Independent mathematical reading

A fresh reader reconstructed the proof from the problem and working paper before any Lean or earlier reviews. They checked the order of the quantifiers, both component paths, finite exclusion, the return around the cycle and the use of the opposite side. They found no mathematical defect. They inspected pages 53–55 and asked for three clarifications.

[The revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/a9b12e38822a8128ea37512b21db9c4efcc20556) makes the dependence on F and z explicit. It writes out the intermediate reductions from the kth to the nth development and identifies the periodic witness in the proof of Corollary 26.3. The reader rechecked all three points and both revised pages, 53–54, with a verdict of PASS.

## Independent formal reading

A separate reader checked the four modules and definitions. They confirmed the uniform bound, n = 0, both directions of the avoiding paths, the four cases of the confinement proof and the forced example. [Avoid](../formal/FrontierResearch/EndAvoid.lean#L16) checks sources. The statement of [finish](../formal/FrontierResearch/SidesProject.lean#L42) returns paths and a disjunction, with no separate endpoint fields. [Round](../formal/FrontierResearch/OriginsCover.lean#L39) gives the endpoints explicitly. The projected application misses at least one projection. This keeps every endpoint outside the deletion in the main theorem. For confinement even a deleted final point would automatically satisfy the asserted membership.

The reader flagged a distinction between the size formulation and the Lean conclusion. [matching](../formal/FrontierResearch/SidesSeparation.lean#L57) tests projection membership directly. The size consequence on paper follows because a projection returns either a child or the whole term, hence cannot increase [size](../formal/FrontierResearch/Diagonal.lean#L9). No separate size theorem is claimed in those modules. The review file was pending at the time of that reading. This file supplies it. No independent reader ran a build.

## Verification

* [Proof receipt](../results/sides.json). Lean 4.33.1 used one thread in a clean clone. All 1614 exact inventories and fresh kernel replay passed, including the unchanged 1590 earlier inventories and 24 additions. All 34 infrastructure tests passed. There were no registered experiments.
* [Publication receipt](../results/sides-paper.json). Both clean builds produced identical PDFs and standalone ZIP. The main article, appendices, style, bibliography and Sections 2–25 of the working paper are unchanged. All 134 previous working paper labels and all citations and Lean links remain. We rendered all 85 pages. The 13 main pages and working paper pages 1 and 3–52 match previously inspected renderings exactly. We inspected all changed pages, repeated both builds after the three edits and inspected the two pages that changed again.
* The earlier 86 and 641 distinct URLs remain. All 558 pinned declaration lines were checked at their revisions. The 14 external document URLs returned HTTP 200. The declaration index and live appendix page links were updated.
* [Issue 94](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/94) records integration, public readback, CI and release of paths. [Issue 95](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/95) tests an implication for recurrent components separately.
