# Review of the partial transversal criterion

14 December 2026 · Internal AI review · [Issue 88](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/88) · [First proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/65d2f022daed8e753bc9ebac1336f212c106297d) · [Numerical equivalence and combined proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/6ebcf9574333c5eb6f83637a395fdef29da98ab3) · [Paper and linked receipt](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d90b3eced462b7c26d5cc9a48d8d335abc1cd2ab) · [Section 23](../output/pdf/contractions.pdf#page=46)

The result is conditional. [C067](../research/claims/C067.md) assumes a computably enumerable set of periodic terms with at most one term in each conversion class. It must meet every class with infinitely many periodic terms where (E) fails. [C068](../research/claims/C068.md) allows finitely many missed failures. Neither [Q005](../research/questions/Q005.md) nor [Q006](../research/questions/Q006.md) is resolved. The four answers in the [main article](../output/pdf/one-step.pdf) are unchanged.

## Early challenge

A reader of the base revision objected that the old sharing lemma assumed readiness at every key. They also questioned whether it would be necessary to fix paths from all phases of a cycle and asked for an argument when an allowed path continues after a fixed endpoint. These are genuine issues for a direct use of Sections 7 and 12.

The proof now uses the [reachable keys only](../formal/FrontierResearch/EndMeet.lean#L53). A clear start shares with the very same representative t, even if other keys reachable from t are not ready. It does not merely reach an unspecified phase. An [allowed path agrees with a fixed path](../formal/FrontierResearch/AnchorMeet.lean#L38) from t until one ends. The earlier endpoint can follow the remaining path, including the empty case. We never infer transitivity of sharing or that the two starts must reach t. This resolves the objection about phases. The older readiness lemmas remain available with their original statements.

## Independent formal reading

A separate reader examined the new declarations and their dependencies against the requested quantifiers at the first proof revision. They confirmed the total, unary legal program, its cofinality and the quantifier order on all convertible pairs, including open terms. The uniqueness and coverage proofs justify extension. The numerical test uses neither as an oracle. The reader confirmed that selecting the finitely many additional constants is an existence argument. The missed class in the negative implication can depend on the proposed transversal and the finite list.

The reader asked whether a probe on arbitrary computable inputs, with success at every sufficiently late stage, demanded more than the usual existential definition. The subsequent [Lean equivalence](../formal/FrontierResearch/AnchorProgram.lean#L88) checks both directions. From a test on paired codes take the bounded disjunction up to the stage and compose with the input programs. Conversely apply the uniform test to the projections from a pair. The integrating writer checked this addition and its manuscript wording. The direct numerical equivalence is included in the final replay.

The [one-loop control](../formal/FrontierResearch/AnchorControls.lean#L72) fails readiness but passes the new local rule. The [two-loop control](../formal/FrontierResearch/AnchorControls.lean#L83) has no meeting even by allowed paths. It violates uniqueness. Neither control tests global coverage.

## Follow-up and independent paper reading

The formal reader rechecked the equivalence at 6ebcf95 and accepted the numerical construction. They asked for explicit agreement with Lean on nonperiodic inputs. Only the periodic members of the enumerable predicate count. Looking for a positive return time together with the membership witness enumerates that intersection.

A fresh reader reconstructed Section 23 at d90b3ec from the paper. They checked the local readiness argument, the fixed prefix at the common representative, the use of recurrence at the new endpoint and the nonuniform finite choice. They identified a possible ambiguity about monotonicity. It is the disjunction over a growing prefix that stays true. The original test can change its answer. Neither reader found a counterexample or an argument for the premise.

The [revised text](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/8ec3ae2c32aad5429a92c85bdb57bc1ae71aeff4) makes both distinctions explicit. It also states the promise of periodic inputs for the conversion test. The integrating writer compared the changes against the definitions and checked the new pagination. The Lean sources did not change.

## Reproduction

* [Lean receipt](../results/anchors.json). The initial proof passed 1483 exact axiom checks. The final proof at 6ebcf95 passed 1484 and fresh kernel replay on Lean 4.33.1 in a new checkout with one Lean thread. The receipt hashes 290 formal inputs. All 34 infrastructure tests passed. No experiment was requested by the manifest.
* [Paper receipt](../results/anchors-paper.json). The first clean archive lacked the linked formal receipt. After adding the receipt, the clean archive and standalone ZIP built identical PDFs and source packages. All 78 pages were rendered and inspected. The original article is unchanged. The working paper retains all 116 prior labels and all citations. Sections 2 through 22 have identical source. We checked all previous PDF URLs, the 489 distinct pinned Lean declarations in both articles and the live page links.
* [Issue 88](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/88) records the integration commit, GitHub checks, comparison of public files and release of paths.
