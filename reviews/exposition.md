# Fresh reconstruction of the paper

13 December 2026 · [Issue 21](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/21) · [Paper](../output/pdf/one-step.pdf) · [Appendix](../research/appendix.md)

A fresh internal AI reader started with the problem, its source notes and the four pages. The reader did not open Lean. The main arguments were reconstructible, with four specific concerns about the draft.

* The reader questioned the effectiveness of shortest-path selection. This would be a real problem if the algorithm had to recognize a shortest path. Page 2 now separates the mathematical existence proof from the search for **any** verified finite extension. The invariant is a route for every u, including every new key. The program never tests that a shorter route is impossible.
* The reader requested an explicit threshold for the center argument. Page 3 uses infinitely many distinct immediate predecessors of the center. Choose one beyond the omitted prefixes of both starts and beyond the certificate threshold. The test on arbitrary inputs checks only immediate reducts, then falls back to E.
* The reader questioned what makes larger wrappers available. The new text specifies de Bruijn terms, bijective codes and fresh closed normal arguments built by adding lambdas to I. The size inequality and the constructor formulas are in the appendix.
* The reader requested an explicit size convention and the last inference of the box lemma. Page 4 counts syntax nodes and states why confluence forces n = i ≤ k. The builder is called q to distinguish it from the projected variable b.

The integrator rerendered and inspected all four pages. The verified PDF has SHA-256 `55cde936d969e53d6dc68e9203283f58663097a86ed9bcf3be6bae8dc899d6a9`. Its 34 links include 17 declaration targets checked against the [source snapshot](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/70ce1e48a663bd2157737add945fba1f14c28f79/formal), eight documentation targets and nine citations to five external resources. All five resources returned HTTP 200. Rebuilding with the pinned fonts and `--check` reproduced identical bytes. This is an internal review of the reasoning and rendering.
