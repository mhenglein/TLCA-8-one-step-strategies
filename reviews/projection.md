# Independent readings of the cycle bound

13 December 2026 · [Issue 40](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/40) · [C030](../research/claims/C030.md) · [C031](../research/claims/C031.md) · [C032](../research/claims/C032.md)

Two internal AI readers worked independently, without edits or builds. Neither found a mathematical defect. They agreed that the restriction on cycle count cannot be dropped in this proof. The existence of a program for [Q005](../research/questions/Q005.md) remains open here.

## Reading without Lean

The first reader used the original scope, Q005 and the working paper. They reconstructed the following proof without prior reviews.

* A parallel reduction between periodic terms is a graph edge. Apply complete development to an entire contraction path enough times to put all vertices on cycles. Choose the shift to preserve both endpoints. Serialization gives the other direction. Recurrence supplies a path for convertible periodic endpoints.
* A neighbor stays in a finite list when shifted by multiples of the source period. A collision bounds the first return, since the shift on a cycle can be undone. The shortest path to a target cycle can have no repeated cycle. Otherwise shift its suffix and remove the segment between visits.
* For at most m cycles, the list after m−1 expansions meets the target cycle, so the warning cannot hold there. Nonconvertible periodic pairs trigger a warning. Thus Theorem 4 gives a program for this m. One program for every m simultaneously would need another argument.

The reader requested a clearer proof of the common shift, cancellation and the finite test for neighbors, as well as details on the longest run, the finite table and false alarms in Theorem 4. The [revised paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/20b1b74799ea05ccb271e12e11a95f43756abae8/paper/contractions.tex) on pages 10–14 addresses them. The general depth test needs eventual acceptance. The concrete warning tests all pairs of proposed periods through the current depth, so acceptance persists. The ordinary proof of the local test may filter by the parallel edge relation. Lean only requires the finite superset in [Phase.contains](../formal/FrontierResearch/PhaseNeighbors.lean).

## Formal correspondence

The second reader checked the [proof revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/0c83ec886127c54ff65bbd86ff851a3d18a72f73/formal/FrontierResearch) against the problem and Q005. They verified the imported steps, exact projection, endpoint shifts, numerical computation and both directions of the criterion.

* [Short](../formal/FrontierResearch/PhasePath.lean) means at most the stated number of periodic parallel edges. A zero-edge path is allowed. [Phase.noFirst](../formal/FrontierResearch/PhaseExamples.lean) excludes ordinary periodic paths in the two-fixed-point control.
* Lean uses a list of at most n+1 representatives in [CycleBound](../formal/FrontierResearch/PhaseDistance.lean). The paper counts cycles. These agree because a representative shared by two periodic terms lies on both their cycles, which then coincide. In the other direction select one term from each of the finitely many cycles. The separate helper Phase.finite needs only some bound. The sharp m−1 statement uses Phase.distance directly.
* A proposed period k in Lean means a return after k+1 developments. The search on paired codes is total even on invalid proposals. W needs no negative output and has no required behavior off periodic pairs. The search for the bound uses the ordinary beta ball. The warning in the converse direction uses the larger iterated lists of [PhaseWave](../formal/FrontierResearch/PhaseWave.lean).
* Periods alone fail even for arbitrary functions of two integers. The failure concerns the bound, without a conclusion about actual orbit intersections.

A separate exploratory reading suggested the two-fixed-point control and warned that not all parallel successors of periodic terms are periodic. We checked both points. The first-step example is now formal. The observation about possible successors leaves open any claim about the algebra of subsets of redexes.

## Validation

[Fresh replay](../results/projection.json) passed all 467 exact axiom checks. The prior 411 reports are unchanged. [Both papers](../results/projection-paper.json) rebuilt byte for byte from a clean source archive. We inspected the opening page and pages 10–14 of the working paper. All 174 link annotations and 132 distinct pinned declarations passed. One of seven external documents timed out once, then returned HTTP 200 on direct retry. The original four-page PDF is unchanged.
