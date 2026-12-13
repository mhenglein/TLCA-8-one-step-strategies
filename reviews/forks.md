# Internal review of the recurrent-fork reduction

13 December 2026 · [Issue 33](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/33) · [C020](../research/claims/C020.md) · [Proof revision 018c054](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/018c0547a7cf347d179dbe4b522ac4e2d118390c/formal)

## First reading

An independent AI reader reported reading the original problem, the separate question and the [mathematical argument](../paper/recurrent-forks.md) before Lean or previous reviews. The reader supplied the account of that first reading on follow-up. A universal strategy catches each reduct by meeting it. For the converse, every member of a recurrent class reaches the recurrent component. Outside such classes one can move beyond all keys. Inside, the delicate point is retaining an allowed future after installing temporary routes. In both cases the search needs only finite evidence. The reader tested the two self-loops, zero indices and the risk that moving the endpoint spoils safety.

The reader emphasized the distinction between two forks and two successors of one fork. The note now says explicitly that both input terms are recurrent and each admits two different immediate reducts. The upgraded map may differ from the guide. A positive checkpoint is required even though either meeting index can be zero.

The first report called the checkpoint condition necessary. The [example](../formal/FrontierResearch/TailControls.lean) establishes the precise conclusion we need. Checking only the initial point is insufficient for this extension argument. The example does not prove that every solution must use checkpoints.

## Separate challenge to the ordinary proof

A second mathematical reader saw only the statement and the paper-level material. The reader tested a path visiting an endpoint twice, or crossing a later temporary key before that endpoint. Truncating at the first visit handles both, applying this argument to the updated paths at each move. A guide orbit meeting a cycle cannot leave it. Even a transient start then visits the selected endpoint at a positive index.

This reader asked for precision about the swap example. Confluence produces a common descendant. Recurrence gives paths back from that descendant to the two terms. The note now spells out both steps. It also makes repeated requests explicit and describes what happens at a later temporary key.

## Formal review

A separate read-only AI reviewer compared [the goal](../formal/FrontierResearch/ProtectBeta.lean), [the restricted condition](../formal/FrontierResearch/TailGuide.lean) and the [equivalence](../formal/FrontierResearch/TailProgram.lean) with the source distinction. The first reader also compared the argument to the formalization after the ordinary reading.

* [Strict.necessary](../formal/FrontierResearch/Contractions.lean) uses legality to place the meeting below the reduct. Both witnesses are total recursive unary functions on codes of all terms.
* The restricted condition enters only at two genuine forks. A guide that disagrees with a specified path has a different legal successor there. Recurrence passes to both disagreement points. Cofinality transports the result from the recurrent terms to the class.
* The finite test covers every earlier index, for every key. [Tail.pointCode and Tail.testCode](../formal/FrontierResearch/TailProgram.lean) compute it using iterates and finite path checks. [Probe.seek](../formal/FrontierResearch/Cofinal.lean) searches from zero. Its existence argument proves termination. [StrictSchedule.runRule](../formal/FrontierResearch/StrictProgram.lean) supplies a total numerical strategy. Recurrence, convertibility and case distinctions are never program inputs.
* The [cycle controls](../formal/FrontierResearch/TailControls.lean) use an actual legal cofinal guide without assuming C020 has an inhabited side. The two self-loops pass safety and fail the new condition. The two alternating assignments pass it.

## Limits

The readers ran no separate Lean build. The [integrator's replay](../results/forks.json) checked 237 exact axiom inventories and ran the fresh kernel check. No unresolved objection to the equivalence was raised. There is no construction or refutation of the required guide here. The four original results are independent of this reduction.
