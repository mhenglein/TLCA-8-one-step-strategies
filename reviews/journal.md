# Independent readings of the two articles

13 December 2026 · [Scope and integration](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/46) · [Previous edition](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/d88335884f43d9195dd625caf8ffc4cd2eb5cb2f) · [Checked manuscripts](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/44da61b17ff0ab750e2d2001478a125bb19536cb/paper) · [Build record](../results/journal.json)

**The four original answers are unchanged. The contraction-only problem remains open.** Two separate internal readers reviewed the manuscripts and their appendices. Neither wrote the articles, edited the proofs or ran the builds. The integrator compared the editions, checked the corrections and inspected the rendered pages. These are internal checks. No external referee is involved.

## Four original questions

The [first reader](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/49) started with the [problem](../research/problem.md), [source guide](../sources/README.md) and [new paper](../output/pdf/one-step.pdf), including the appendices. The reader reconstructed the arguments before opening the earlier texts or Lean.

| Clause | Reconstruction | Corresponding evidence |
|---|---|---|
| 1 | Projection makes one development target per key sufficient. Finite certificates give permanent choices. | [C002](../research/claims/C002.md) |
| 3 | Finite chains are joined by fresh wrappers. Each class has a covering seed. | [C004](../research/claims/C004.md) |
| 2 | Redirect the chain successor at certified finite centers. Both orbits meet at a common reduct. An individual call can expand. | [C003](../research/claims/C003.md) |
| 4 | With the right input fixed, the growing tail and marked boxes force a lower bound contradicting the proposed total program. | [C005](../research/claims/C005.md) and [C009](../research/claims/C009.md) |

The comparison with the previous edition and the Lean statements revealed no lost argument or reversal of quantifiers. The reader asked for six clarifications, all adopted.

* The negative result excludes an upper bound on the **minimum** size of a common reduct. The box argument now spells out its parameters, the iterated applications and the behavior of marks under substitution and binder shifts.
* Injective coding makes a code-bounded descendant set finite. The proof explains why the relevant finite set is closed under successors and supplies a center.
* The closed-domain enumeration and joining maps are separate constructions. An expansion can open a closed term.
* The original [four-result declarations](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal) and the later [combined audit](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/ea3adafbb0fe6af597c5328b54959c4c38dcce70/formal) have different revision links.

## Stronger question

The [second reader](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/50) checked the [working paper](../output/pdf/contractions.pdf), its appendices, the previous edition and the corresponding formal statements. The reader reported no missing obligation or change of mathematical scope. The six principal theorems formerly numbered 1 through 6 now appear as 1.2, 1.3, 6.1, 7.1, 8.1 and 10.1. In particular, the program in Theorem 8.1 can depend on the bound. The comparison hypothesis of Theorem 10.1 is sufficient for [Q005](../research/questions/Q005.md). Its necessity is unknown. Corollary 5.1 is a deduction on paper.

Four points required clarification.

* The formal [cycle bound](../formal/FrontierResearch/PhaseDistance.lean) at parameter `n` allows up to `n + 1` representatives. For the theorem with at most `m` cycles, use [`Phase.cycles`](../formal/FrontierResearch/PhaseResult.lean) at `m - 1`.
* A two-input comparison radius depends on the ordered term codes. Later searches with supplied periods have a different signature.
* In Appendix A take the largest of the finitely many meeting indices along the fixed path from the same term. Single-valuedness lets each earlier meeting continue to that point. No comparison of paths from different starts is needed.
* Appendix D proves strict shrinkage of the set excluded from a guarantee. The actual sets of failures of two programs need not be known.

The working paper stops at [C036](../research/claims/C036.md). The separate [component question](../research/approaches/A017.md) records an ordinary calculation that limits direct recursion. Neither that calculation nor the search for examples is a Lean proof of a new comparison theorem.

## Release checks

The [article](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/47) and [technical supplement](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/48) were combined and revised in one publication worktree. The integrator checked the parallel rule, scope of the finite-table invariants, examples, theorem numbers, references and the separation between paper arguments and formal results. The original authorship, AI acknowledgments and source credits remain. No mathematical objection from either reading remains unresolved. The readers did not independently repeat the full kernel replay.

The two papers now include all five older technical notes as LaTeX appendices. The old Markdown locations provide navigation and dated links. Comparing the PDFs with the previous edition found all 36 and 178 distinct URLs respectively. All 24 and 63 distinct local targets in the former notes are linked from the corresponding PDFs. The integrator checked the 176 declaration locations against the pinned source lines and all internal PDF targets. The [build record](../results/journal.json) covers a clean archive, an unpacked standalone build and inspection of all 43 pages, including any pages changed during review. The 148 files in the [existing proof receipt](../results/fixed.json) are unchanged. See [issue 46](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/46) for final public verification.
