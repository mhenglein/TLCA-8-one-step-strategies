# Reading the contraction-only proof

14 December 2026 · [Issue 23](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/23#issuecomment-7706830207) · [Build and link checks](../results/layers-paper.json) · [Proof review](layers-proof.md)

**Accepted for local handoff after internal review.** The manuscript revision is `1b19e68771a5abf8a29e3d63167f263be2ad6dac` on `codex/tlca-8-20261214`. The previous edition and the public proof base are at `f353328bfaa49e9ca29a7f70b2e15dbea6171231`. The article changes leave the Lean sources, the audit and the proof checker intact.

## How to read the result

[Theorem 1.2](../output/pdf/contractions.pdf#page=1) states [Q005](../research/questions/Q005.md) for one total recursive function on open and closed terms. A call fixes a normal form and otherwise makes a single contextual contraction, possibly a self-contraction. The intersection may have different indices. [The original article](../output/pdf/one-step.pdf) still proves Statman's four clauses. Its second clause allows an expansion and requires a step even at a normal form.

[Section 31](../output/pdf/contractions.pdf#page=67) proves [Q006](../research/questions/Q006.md) assuming the grid lemma. [Sections 32–34](../output/pdf/contractions.pdf#page=69) prove the lemma. Together with [Theorem 12.2](../output/pdf/contractions.pdf#page=17) this gives the joining function. [Section 35](../output/pdf/contractions.pdf#page=75) explains both terminating searches. [Section 36](../output/pdf/contractions.pdf#page=76) adds the integer line and the two-term trap. The [new declaration map](../output/pdf/contractions.pdf#page=84) identifies their proofs and the numbered results.

## Independent internal readings

Three separate read-only reviews compared the new arguments with the formal development and [C098](../research/claims/C098.md), [C099](../research/claims/C099.md), [C092](../research/claims/C092.md) and [C093](../research/claims/C093.md). Each accepted the mathematics. They were internal AI-assisted reviews. External peer review remains outstanding.

1. The reader for the geometry and marking argument checked that the cap, band width and row bound are fixed before the final path length. Only one finite axis needs periodicity. The paper now distinguishes recovery of the endpoints from preservation of the original paths, gives the substitution implication and spells out clipping across increment and development.
2. The reader for the size bound checked commutation through blocked substitutions, preservation of times in copies, projection on both sides of a call and the single opposite key for every higher-order input. The text now states the lower time bound in the call argument, includes the fixed cap in the row bound and reapplies the application mark after reconstruction.
3. The reader for the theorem, algorithms, examples and companion article checked the step convention, termination and the 52 new Lean links. The revision corrects two residual open-status sentences and says explicitly to compare every pair of positions in finite orbit prefixes. The same-index comparison would miss asynchronous meetings.

The main technical boundary is the distinction between arbitrary intermediate terms and periodic endpoints. The finite deletion theorem is existential. The program in Theorem 35.1 takes a centre, proposed positive period and parallel radius. It returns a cutoff and an optional start. The cutoff gives no bound on ordinary path length for arbitrary distant targets. The joining program needs only the positive table tests and the proof that their search terminates.

## Checks and limits

* Rebuilt the previous articles and ZIP before editing. Compared both sources and appendices with that edition. All 212 previous LaTeX labels and every earlier PDF URL survive. Earlier claims and approaches received only page-link updates. Dated review receipts keep their historical page numbers.
* The first draft exceeded a line width in the definition of the abstraction record. Moving the final definition into the following sentence fixed it. Both final builds passed the warning, A4, metadata, text and internal-link checks. Inspected all 13 and 97 pages in rendered sheets at 92 dpi, with closer readings of the title pages, diagram, formulas, program and verification pages.
* Resolved all 753 distinct pinned Lean targets in Git, including older revisions. Each line begins a declaration. Checked the repository paths against Git objects and the 15 distinct outside document locations by HTTP GET with redirects. Retargeted 97 of 266 existing contraction-paper page links in 49 files using the printed theorem headings, sections and appendices.
* The [recorded Lean replay](../results/layers-joining.json) at `98b098cfac05c5dad238f9448fd771db1f0f5856` passed 2,284 exact axiom checks and a fresh kernel replay. All 37 recorded source hashes match. The only change under `formal/` since that replay is its README. No new Lean run was made for this editorial change. The alternative argument through [C094](../research/claims/C094.md)–[C097](../research/claims/C097.md) remains outside the formal verification.
* A fresh local clone passed `scripts/reproduce.py` with 34 tests and no registered experiments. The clean checkout and a separate extraction of the 12-file source package both produced byte-identical PDFs and ZIP. The [receipt](../results/layers-paper.json) records the commands and hashes. The paper revision remains local pending an authorized integration and a check of the published files.

No practical time estimate or priority claim follows. The next separate question is whether one total program can [decide conversion for closed terms fixed by one complete development](../research/claims/C036.md).
