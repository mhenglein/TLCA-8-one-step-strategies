# Abstract rewriting review

13 December 2026 · [Proof under review](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/f0e34a9a3b23b873113550f3f9498a126d76d7cf) · [Issue 22](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/22)

A separate read-only AI reviewer examined the three abstract files and their interfaces. This was an internal review. The reviewer did not build the proofs.

* **Does effectiveness apply to every number?** Yes. Injectivity comes from `Numbered` and surjectivity is explicit. `Rewriting.total` gives one total unary recursive function. The witness used to show surjectivity does not supply an oracle to the program.
* **Can fresh predecessors encode an uncomputable choice?** They may be uncomputable. Their only role in the algorithm is to prove that finite search succeeds. [The implementation](../formal/FrontierResearch/Abstract.lean) computes with the finite cover and adjacency tests.
* **What is a meeting?** [Space.Meets](../formal/FrontierResearch/AbstractMeeting.lean) includes both directed reduction witnesses, as well as visits by the two orbits. There is no development assumption for this proof.
* **What fails without extra structure?** On [the empty relation](../formal/FrontierResearch/AbstractExamples.lean), conversion is equality and Church-Rosser holds. No function can take even one conversion step.

One wording correction from the integrator. The first strategy fixes normal inputs and otherwise follows an edge. A genuine edge can also preserve its input. The [self-step example](../formal/FrontierResearch/Controls.lean) prevents reading that implication backwards.

No outstanding objection to the sufficient conditions. No assertion that these conditions are necessary, or that the fourth result transfers to arbitrary graphs.
