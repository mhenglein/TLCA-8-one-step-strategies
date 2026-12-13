# Internal checks on the counter construction

13 December 2026 · [Issue 35](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/35) · [Reviewed proof d31cadf](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/d31cadf2f66f648626601e81d7b3f6f478f35123/formal)

## Independent reading

A fresh AI reader first reconstructed the [mathematical note](../paper/clock.md) from the question and the paper material. They obtained the product strategy by the increment, then checked the two-phase counter, substitution and the decreasing recovery count. Splitting rules out a contraction across the bracket. Cofinality forces entry from any convertible ancestor. The reader traced both directions of conversion under the wrapper and checked that the strategy is fixed before the radius. They found no material gap.

The reader also checked the ordinary inference in [Q005](../research/questions/Q005.md). It must use the direct [Proper.run](../formal/FrontierResearch/ProperLift.lean) lift before applying [Clock.improve](../formal/FrontierResearch/ClockCode.lean). A later schedule in C020 need not preserve closed orbits. We named the direct lift explicitly. This inference combines the linked proofs. It is not a new audited Lean declaration.

## Challenge to the grammar

An independent analysis grouped nested unfoldings by positive integers. For a list w let Q([]) = D and Q(k :: w) = λx.xᵏ (Q(w) x). The reachable Q([2,2]) I needs more than one step to return to a canonical phase. To get there, unfold the innermost D four times and contract the two alternate boundaries under binders. Its three reducts are Q([2,2,1]) I, Q([4]) I and I² (Q([2]) I). None is a canonical phase. This is an ordinary test case for why recovery may take several calls. The proof needs neither this list characterization nor an exact membership test. [Clock.certified](../formal/FrontierResearch/ClockReset.lean) suffices. [Clock.early](../formal/FrontierResearch/ClockChecks.lean) checks the simpler binder example.

## Independent comparison with Lean

A separate AI reviewer checked the [original statement](../research/problem.md), [Q005](../research/questions/Q005.md), imported conditions and ten Clock modules. They verified the product hypotheses, legality under the outer binder, entry from invisible tags, the numerical program and the placement of the existential strategy before the universal radius. They found no contradiction. Their qualifications were as follows.

* The runtime uses the chosen recursive product program and finite tests. Proof-level choice in the existence proof adds no oracle to the program. We made this explicit in the note.
* [Clock.unbounded](../formal/FrontierResearch/ClockResult.lean) permits self-contractions. The separate radius-dependent result Clock.stronger requires changing steps whenever possible.
* The new guarantee covers all tagged classes. Other meetings may still occur. [Clock.far](../formal/FrontierResearch/ClockResult.lean) gives pairs on both sides of the distinction. A false negative in any total comparison does not refute Q005.

The integrator checked these clarifications, including preservation of the untagged orbits before repair, against the source. No unresolved dissent. Both proof reviews were internal and separate from the integrator's [clean Lean replay](../results/clock.json). All 314 exact inventories passed. The first 273 reports match the [preceding audit](../results/proper-forks.json).
