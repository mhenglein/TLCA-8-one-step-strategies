# Internal review of finite avoidance

13 December 2026 · [Conditional proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/52) · [Example](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/55) · [Formal revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/238458f57600c6bfef63e4e176433f48b7f73b06) · [Initial typeset proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d706a264d1951528cc18781c8fd41678230e06b8)

## Mathematical reconstruction

The [first reader](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/54#issuecomment-7678491865) examined the approach before the formal proof was written, then checked the revised Section 12. The initial objection concerned the cost of identifying nonperiodic points. The reader withdrew it. In the draft that classification took place only with witnessed eventual repetitions. The final test avoids classification altogether. It checks a positive return time at a reachable term or a list of ordinary paths to iterates.

The reader confirmed that the argument does not use transitivity of sharing. From x we first reach a periodic z. From y and z we reach a common destination. Only one path needs a prefix. If a jump passes the target index, its witness for that skipped index is essential. Empty paths give genuine access at index zero.

The reader also verified the finite replacement for the infinite walk in the first draft. The moving endpoint stops at the first point that satisfies the avoidance test. The sources just assigned all fail that test. Every vertex on the final path passes it, by concatenating the suffix with paths from its endpoint. Thus the final path avoids those assignments. The paper now specifies ordinary contractions in this test and spells out the two uses of confluence with a recurrent target. It marks the transient boundary K I at n = r = 0.

## Example and an objection

A [separate graph investigation](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/53#issuecomment-7678135178) checked travel in both directions on the C029 tail, but left open whether it exhausts the periodic terms. The new proof uses the parallel neighbors of every Pₙ. The first reader accepted the exhaustive calculation in Proposition 12.5.

One assertion from the [graph investigation](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/53#issuecomment-7678391801) was false. A common reduct of periodic terms need only be recurrent. P₀ and itself have the common reduct J A₂, which is transient by [Phase.noFirst](../formal/FrontierResearch/PhaseExamples.lean#L63). The proof uses ordinary paths with transient intermediate terms and makes no such assumption.

## Independent reading against Lean

The [second reader](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/56) reported reading the original question and Section 12 before opening the formal files. The reader reconstructed a single total map on open as well as closed terms, with separate iteration counts and one contraction even when that contraction reproduces its source. The reader found no soundness gap, correctly identified the global assumption as missing and confirmed that the program makes no query to it.

The reader traced the positive tests through the schedule, the safety obligations, the skipped terms and both controls. For the identity chains the reader checked the four forms of parallel outcome, including reduction under the binder, transient terms, index zero and the use of a path through periodic points for exhaustion. The reader noted the endpoint convention discussed below. The integrator checked the [clarifications after review](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/3224541ca87ebdc69e157216788d526b1615cdae) against the unchanged Lean files. They affect pages 18 and 19 only.

## Integrator checks

* [EndMeet](../formal/FrontierResearch/EndMeet.lean) specializes access twice. Excluding one target at a time gives one finite list independent of the start. Taking sharing as the predicate gives meetings at every periodic target.
* [EndAvoid](../formal/FrontierResearch/EndAvoid.lean#L26) requires a start outside the forbidden list. Avoidance checks sources, so removing the finite list from the acceptable targets gives the endpoint convention in Definition 12.1. Class membership is ordinary common reducibility, equivalent to conversion by confluence.
* [EndExtend](../formal/FrontierResearch/EndExtend.lean#L59) uses the global hypothesis in the infinite case. [EndProbe](../formal/FrontierResearch/EndProbe.lean#L51) sets the exception predicate to false. [EndProgram](../formal/FrontierResearch/EndProgram.lean#L44) uses actual numerical tests and yields a single strategy before quantifying over term pairs.
* The [controls](../formal/FrontierResearch/EndControls.lean) prove existence of a nonempty ready safe table serving P₀ and fixing a meeting with P₁. The valid safe table locking X and Y at distinct self-loops is rejected. The final implication requires infinitely many missed targets from every remaining periodic start in some other class if no strategy exists.
* [Lean verification](../results/ends.json) checks 678 exact axiom inventories with fresh kernel replay. All 615 previous reports were retained. The 63 new reports use only subsets of `propext`, `Classical.choice` and `Quot.sound`. [Paper verification](../results/ends-paper.json) records both clean builds, the retained links and page inspection. The first article is byte-identical.

The graph criterion in Remark 12.6 is an argument on paper. Neither that criterion nor (E) is proved for arbitrary infinite periodic classes. The four original answers are unchanged. This is an internal review.
