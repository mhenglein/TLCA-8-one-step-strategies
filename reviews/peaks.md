# Independent readings of the four size counterexamples

13 December 2026 · [Issue 41](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/41) · [C033](../research/claims/C033.md) · [Paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/d6218ed9001fda98205ada7724824433e5fbf8e1/output/pdf/contractions.pdf#page=15)

Two internal AI readers checked the proposed counterexamples independently. Neither edited sources or ran a build. Both agreed that each size restriction fails on the graph of periodic parallel steps. This is a result about four search limits. It gives no failure of actual strategy orbits.

## First reading without Lean

The mathematical reader worked from the problem, the Q005 statement and the working paper. They found sizes 10 and 19 for Y and X with no spare binders, and 12 and 27 with two. They reconstructed the six- and eight-step lists on page 15. Every entry in either list is different from the others in that list. Each phase has a single redex. The pair adds four nodes. The reader obtained the two thresholds and the four possible exit scores in [C033](../research/claims/C033.md).

For S(r) they computed all four rows of the phase-size table in C033 independently. The six-step sums for offsets 0, 3, 4 and 5 are respectively 1191, 1164, 1179 and 1176. They confirmed the only possible periodic targets from S(5) have offsets 5, 0 or 4. They asked us to distinguish a transient target from its eventual cycle. The [revised text](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/d6218ed9001fda98205ada7724824433e5fbf8e1/paper/contractions.tex) reads the cycle after two further developments and requires periodicity to use it as the immediate target's cycle.

## Formal definitions and proof

The second reader checked [933ceb6](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/933ceb65ee93b755ba8b2618bd52c0e57012dc0a/formal/FrontierResearch) against the project definitions and found no defect. In particular they checked the following points.

* The parallel list is exact. Both directions are proved by induction on the derivation or on syntax. The finite successor checks cover all beta positions.
* Via allows any initial and final phase. It requires the predicate on each edge target. Failure supplies the predicate also at the two original terms, and all four predicates are invariant along a cycle. The cut returns to the chosen starting phase by shifting both ends of an edge.
* The pair controls formally need only a return at six or eight, since they use all phases for a bound or one phase as a witness. Leastness in the ordinary calculation follows from the distinct sizes in each component list. For sum and mean the proof explicitly checks the least positive period six. Multiplying the mean inequality by that positive period is exact.
* The proof excludes directed parallel paths through periodic terms. The statement about reversing an edge on the quotient in C033 is an ordinary consequence of the triangle. No assertion about a size limit on arbitrary paths through transient terms follows.

## Checks

[Lean 4.33.1](../results/peaks.json) passed all 514 exact inventories and fresh kernel replay. The first 467 reports match the previous receipt. [Both papers](../results/peaks-paper.json) reproduced from a clean archive. The opening and new pages were inspected. All 186 PDF links passed, with 144 distinct pinned declarations and seven external documents. The original PDF is unchanged.
