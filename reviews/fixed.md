# Review of closed fixed points and constructor marks

13 December 2026 · Internal independent checks for [C034](../research/claims/C034.md), [C035](../research/claims/C035.md) and [C036](../research/claims/C036.md). Issues [42](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/42), [43](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/43) and [44](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/44).

Scope covers the [formal changes](https://github.com/mhenglein/TLCA-8-one-step-strategies/compare/476f6a2c401da440ff4f1492d25054d8520225cf...ea3adafbb0fe6af597c5328b54959c4c38dcce70) and [pages 16–18](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/58a9c3cc17994bcc37f0f095cd5ef8b69e96f00e/output/pdf/contractions.pdf#page=16). The reviewers used separate read-only sessions. These were internal AI-assisted reviews. Neither reviewer edited the proofs or ran the build.

## First reading without Lean

The mathematical reader started with the original specification, Q005 and the working paper. They reconstructed the implication from a bound by searching for the sole target phase at periods 1 and 1. For the reverse implication they recovered the product period, common closure, marker and rotation. They checked one slot, two slots and the general induction. A valid positive answer permits a terminating search for an ordinary path to the second periodic term by recurrence. Our proof uses the equivalent detector route through C031.

The reader found the reflection argument sound but wanted the substitution invariant as a separate lemma. They also requested explicit shared closure, the meaning of the slot list, the test's behavior outside the promise and the finite test's treatment of intermediate rounds. Their initial summary described totality on closed pairs. The formal statement requires totality on **all** pairs. Page 16 now explicitly includes open inputs and permits either answer outside the closed fixed domain. The two existences agree because closedness and fixedness are decidable.

The reader independently checked the labelled triangle argument, the repetition bound and the two normal arguments attached to I H. They agreed the example defeats survival tests only. The paper now explains why determinism and decreasing mark sets cover intermediate and later rounds.

## Separate formal reading

A second reader checked the changes from [476f6a2](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/476f6a2c401da440ff4f1492d25054d8520225cf) to [ea3adaf](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/ea3adafbb0fe6af597c5328b54959c4c38dcce70) against Q005 and the paper, without other reviews. They verified full contextual beta, the definition of development and the positive return convention. Rotor.faithful needs both payloads closed and only the first one periodic. Rotor.reduction supplies both periods and handles arbitrary inputs. Slot.reflect needs recurrence and nonclosure on the first side. Its grammar admits erasure and duplication and forces a closed payload at each surviving marker.

The auditor verified total numerical computation on the whole input domain, the equivalence to the periodic bound and the one-way implication to the strategy. They confirmed that Origin.exactTest assumes a return time, and Origin.limit supplies two nonconvertible closed untagged fixed proper forks. They asked to link the Lean parameter and list order to the mathematical formula and to specify the marker index, finite numerical palette and set interpretation. These points are now explicit. In RotorControls.slots the erasing source is provably nonrecurrent. It illustrates why the hypothesis matters.

## Integration check

The integrator read the final statements, checked the index convention and reviewed the updated exposition at [58a9c3c](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/58a9c3cc17994bcc37f0f095cd5ef8b69e96f00e). The marker starts at free index zero only after closing the payloads. The two-variable negative control uses the same three new lambdas and respective proposed periods two and three. The 48-slot control uses periods six and eight. The [proof receipt](../results/fixed.json) and [paper receipt](../results/fixed-paper.json) record the checked revisions. No mathematical objection remains from these readings.

The comparison and the all-class strategy are still open. An impossibility theorem for this comparison alone would not refute Q005.
