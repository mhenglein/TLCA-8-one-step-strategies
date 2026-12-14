# Check the four statements and the contraction-only strategy

With Lean 4.33.1 and Python 3 installed, run from the repository root.

```sh
./formal/check.sh
```

The script copies source to a new temporary directory, compiles with warnings as errors, checks the [exact axiom inventory](audit.json) and runs `leanchecker --fresh`. There are no external Lean libraries. CI runs this same [standalone verifier](verify.py). It rejects unreachable proof files. The [independent statement](FrontierResearch/Contracts.lean) spells out the graph of each program and the conversion relation.

## Joining by contractions alone · 14 December 2026

Import `FrontierResearch.LayersResult` for the solution. [Layers.contractOnly](FrontierResearch/LayersResult.lean) gives a unary program computing the graph of the named function `Layers.joinStep` on term codes. The same theorem gives the single-step rule, cofinality and ordinary common reduct with two iteration equalities for every convertible pair. `Layers.joining` has type [ProtectBeta.Goal](FrontierResearch/ProtectBeta.lean). Neither takes hypotheses.

* [Layers.grids](FrontierResearch/LayersBuild.lean) proves the [grid lemma](FrontierResearch/LayersGrid.lean) via [independent budgets](FrontierResearch/LayersFork.lean), [commutation](FrontierResearch/LayersComm.lean), [timing](FrontierResearch/LayersTime.lean), [size observation](FrontierResearch/LayersObs.lean) and [the key bound](FrontierResearch/LayersSep.lean).
* [Layers.ofGrids](FrontierResearch/LayersGeo.lean) proves [Ends.EscapeCondition](FrontierResearch/EndAvoid.lean) using [the pair criterion](FrontierResearch/BoundaryPair.lean). Finite exceptions can include all forbidden destinations.
* [Layers.layers](FrontierResearch/LayersResult.lean) proves eventual acceptance at every valid triple. [Search.first](FrontierResearch/LayersSearch.lean) computes the least accepting stage. [Certificate.get](FrontierResearch/LayersCertificate.lean) computes a cutoff and an optional start serving every periodic target beyond that cutoff. A zero cutoff rejects an invalid period. With a valid return and no start, the deleted ball contains every periodic member of the class. [Controls](FrontierResearch/LayersControls.lean) include the infinite identity chain.

[Paper proof](../output/pdf/contractions.pdf#page=67) · [Programs](../output/pdf/contractions.pdf#page=75) · [Declaration map](../output/pdf/contractions.pdf#page=84) · [Ordinary proof](../research/claims/C098.md) · [Algorithm](../research/claims/C099.md) · [Review](../reviews/layers-proof.md) · [Clean replay](../results/layers-joining.json)

## Read the four original results

[Strategy.A, oneStep and cofinal](FrontierResearch/Strategy.lean) solve the first statement on all untyped terms. Unbound de Bruijn indices represent free variables. [Step](FrontierResearch/Beta.lean) is exactly one contextual contraction. Multi is its reflexive transitive closure. The proofs cover self-steps, normal inputs and reductions beneath abstractions.

* [Triangle](FrontierResearch/Triangle.lean) proves parallel substitution compatibility and the triangle property. Strategy.project derives the projection to a later complete development directly by induction.
* [Cofinal](FrontierResearch/Cofinal.lean) gives the general finite extension proof. System.install works backwards from a witness. The first hit of the target cone can end the route, and a repeated vertex reuses the installed suffix. System.preserve certifies **all** new keys. System.emptyCase treats the empty path separately.
* Probe.seek increments a natural number until a finite test succeeds. Classical choice provides a bound in its erased termination proof. It supplies no runtime value. System.chooseStep recomputes a finite series of tables on input x. Each level processes a finite list covering more terms. The [numerical proof](FrontierResearch/Positive.lean) constructs total program witnesses in the recursive schemes. Exhaustive enumeration is very expensive.
* [Controls](FrontierResearch/Controls.lean) derives the forced exit on the paper's example and executes the search on a small graph. [Residual](FrontierResearch/Residual.lean) follows marks through substitution and proves that forgetting marks yields a real step. It exhibits nested copies, capture avoidance, erasure and self-contraction. These tests are separate from the general proof.

## Other three results

[FrontierResearch.lean](FrontierResearch.lean) states all four results together. No confluence, termination or inhabitance premise is required from the caller.

* [Chains](FrontierResearch/Chains.lean) verifies a finite search preserving the head with least rank. [Enumeration](FrontierResearch/Enumeration.lean) gives the expansion context and E. The empty walk for (x,x) guarantees an entry after the first batch covering x.
* [RedirectCore](FrontierResearch/RedirectCore.lean) bounds the omitted prefix. [Joining](FrontierResearch/Joining.lean) checks finite certificates with increasing syntax and path bounds. Its C returns an immediate certified reduct or E. The two Multi proofs are independent of the two iterate equalities.
* [Strengthening](FrontierResearch/Strengthening.lean) proves the cofinality criterion and finite meetings. [Closed](FrontierResearch/Closed.lean) proves the unrestricted E and C can leave the closed terms. It constructs a second enumeration and joining strategy. `Joining.meet` and `Joining.Domain.finite` serve both domains.
* [Boxes](FrontierResearch/Boxes.lean) verifies the size inequality through substitution. [Diagonal.growsPast](FrontierResearch/Diagonal.lean) turns any successful numerical computation into a pair of closed terms whose common reducts are all larger than its answer.

## The numerical interface

Start with [noTotalSelector](FrontierResearch.lean). The algorithm is one finite binary program. Its output on the two codes must equal the code of H(x,y) for every pair. Only the common-reduct condition requires convertibility. [TreeSyntax](FrontierResearch/TreeSyntax.lean) proves both inverse laws. [TreeCode](FrontierResearch/TreeCode.lean) specializes the diagonal. [Encoding](FrontierResearch/Encoding.lean) proves a stronger result for any coding with recursive constructors for abstraction and application and a recursive size bound. No change-of-coding assumption enters the proof.

1. [RecursiveCode](FrontierResearch/RecursiveCode.lean) defines Kleene programs and proves determinism and the exact minimization rule. The composition arguments are a finite tuple indexed by `Fin k`.
2. [Numerals](FrontierResearch/Numerals.lean) verifies successor, predecessor on successors and conditional branching. [RecursiveTerms](FrontierResearch/RecursiveTerms.lean) implements abstraction and a recursive call using self-application.
3. [RecursiveCompiler](FrontierResearch/RecursiveCompiler.lean) proves that every defined run reduces to the correct numeral after translation. No reflection of divergence is claimed. See [the proof](../research/claims/C008.md) and [controls](FrontierResearch/RecursiveControls.lean).
4. [Bounds](FrontierResearch/Bounds.lean) independently specializes the earlier template interface via the same representation theorem. It includes the [closed-subtype result](../research/claims/C007.md). The direct arithmetic proof does not depend on that specialization.

The [receipt](../results/extensions.json) records the proof revision, checked file hashes and 167 exact inventories. The arithmetic impossibility theorem `noTotalSelector` uses `propext` and `Quot.sound`. Other proofs, including the positive search results, also use `Classical.choice`. Its role is in proofs. It supplies no runtime output. We give no automatic translation of arbitrary Lean programs into recursive codes.


## Additional limits

[MeetingTime](FrontierResearch/MeetingTime.lean) defeats every total recursive limit on either index of a genuine meeting. [Seed](FrontierResearch/Seed.lean) shows why selecting the start of a covering orbit would decide conversion to a fixed B. These results and the [historical template statements](FrontierResearch/Legacy.lean) are checked separately from the main proof. The program model is specified directly, with no assertion about the efficiency of enumerating finite tables.

## Abstract and contraction-only results

[Abstract](FrontierResearch/Abstract.lean) gives the hypotheses for cofinality and enumeration. [AbstractMeeting](FrontierResearch/AbstractMeeting.lean) proves joining from fresh predecessors and Church-Rosser. See [the examples](FrontierResearch/AbstractExamples.lean) for beta, numerical descent and the empty relation.

[Strict.separation](FrontierResearch/Contractions.lean) exhibits an effective cofinal function that keeps two convertible closed terms apart. [Escape.merge](FrontierResearch/Escape.lean) gives two sufficient cases for a permanent meeting. [The schedule](FrontierResearch/StrictSchedule.lean) and [numerical proof](FrontierResearch/StrictProgram.lean) require that every valid safe table be extendible. [StrictExamples.blocked](FrontierResearch/StrictExamples.lean) refutes this premise for beta. None of the four original results depends on this assumption.

## Recurrent components

[ProtectBeta.Goal](FrontierResearch/ProtectBeta.lean) states the contraction-only question, answered by [Layers.joining](FrontierResearch/LayersResult.lean). The [proof note](../output/pdf/contractions.pdf#page=85) explains the four partial results. Run the same standalone command above. [The combined replay](../results/recurrence.json) covers the original proofs and the following declarations.

* [DirectedBeta.uniform](FrontierResearch/DirectedBeta.lean) excludes failures in classes with no nontrivial recurrent component. [StrictSchedule.runRule](FrontierResearch/StrictProgram.lean) allows an additional certified condition on tables. The old theorem remains a corollary.
* [ProtectBeta.numerical](FrontierResearch/ProtectBeta.lean) takes any total recursive binary radius. Its output is a single total recursive cofinal contraction strategy with a precisely bounded guarantee. The theorems `bounded` and `fourControl` give positive controls.
* [Switch.against and Switch.far](FrontierResearch/SwitchDiagonal.lean) supply closed recurrent forks outside any proposed total correct comparison or computable radius. The [finite unfolding argument](FrontierResearch/SwitchPrefix.lean) covers arbitrary contextual steps.
* [Barrier.Numeric.counterexample](FrontierResearch/BarrierNat.lean) refutes the general graph claim on numbers. Its one-step relation uses [graph edges](FrontierResearch/Barrier.lean), not the constructors of [Beta.Step](FrontierResearch/Beta.lean).

## Equivalent form of the contraction-only question

[Tail.equivalence](FrontierResearch/TailProgram.lean) proves `ProtectBeta.Goal ↔ Tail.Core`. The [guide](FrontierResearch/TailGuide.lean) must be effective, legal and cofinal on every term. Only its orbit intersection requirement is restricted to recurrent forks. [Tail.extend](FrontierResearch/TailExtend.lean) gives termination. [Tail.testCode](FrontierResearch/TailProgram.lean) proves computability of the additional test. [Tail.Controls](FrontierResearch/TailControls.lean) separates the full test from a weaker one on a concrete two-cycle. See the [proof](../output/pdf/contractions.pdf#page=91) and [combined verification](../results/forks.json).

## Closed terms and changing steps

[Proper.equivalence](FrontierResearch/ProperJoin.lean) proves `ProtectBeta.Goal ↔ Proper.Restricted`. See the [exact input conditions](FrontierResearch/ProperRule.lean), [handling of erasure](FrontierResearch/ProperLift.lean) and [proof](../output/pdf/contractions.pdf#page=88). [Proper.numerical](FrontierResearch/ProperBound.lean) sharpens the guarantee in C017. [Proper.against and Proper.far](FrontierResearch/ProperLimits.lean) show that the C018 obstruction survives. The [two-term cycle and scope controls](FrontierResearch/ProperExamples.lean) require no assumed solution. See the [combined replay](../results/proper-forks.json).

## A counter inside a term

[Clock.improve](FrontierResearch/ClockCode.lean) joins whole classes of [tagged terms](FrontierResearch/ClockCover.lean) and preserves the input strategy elsewhere. [Clock.unbounded](FrontierResearch/ClockResult.lean) fixes the strategy before quantifying over recursive radii. [Clock.stronger](FrontierResearch/ClockResult.lean) instead starts with a given radius and reduces the exceptional set in C022. [Clock.strict and Clock.omegaOutside](FrontierResearch/ClockChecks.lean) check the scope. See the [proof](../output/pdf/contractions.pdf#page=93) and [combined replay](../results/clock.json).

## Complete developments

[Ray.program](FrontierResearch/RayProgram.lean) gives a total recursive cofinal strategy joining every class with nonrepeating complete developments. [Ray.serialize](FrontierResearch/RaySerial.lean) gives the finite bound and suffix property. [Ray.allLate](FrontierResearch/RayAccess.lean) and [Ray.extend](FrontierResearch/RayExtension.lean) prove the extension theorem. [Ray.uniform](FrontierResearch/RayResult.lean) adds the counter construction and takes changing steps whenever possible. See the [examples](FrontierResearch/RayControls.lean), [pair](FrontierResearch/RayPair.lean), [Section 6](../output/pdf/contractions.pdf#page=8) and [combined replay](../results/rays.json).

## Periodic comparison

[Block.uniform](FrontierResearch/BlockProgram.lean) takes a [positive test](FrontierResearch/BlockProbe.lean) for a warning on periodic pairs. [Block.sufficient](FrontierResearch/BlockProgram.lean) would solve Q005 with an exact warning. [Block.meet](FrontierResearch/BlockRun.lean) forces an overlap of two periodic sets with accessible blocks. [Block.converge](FrontierResearch/BlockMeet.lean) and [Block.extend](FrontierResearch/BlockExtend.lean) prove the finite extension. [Block.numerical](FrontierResearch/BlockBounds.lean) gives an unconditional strategy for each total recursive radius. [Block.covered and Block.notFinite](FrontierResearch/BlockExample.lean) check the gain and the finiteness obstruction. See the [Section 7](../output/pdf/contractions.pdf#page=9) and [combined replay](../results/blocks.json).

## Measuring paths between cycles

[Phase.bounded](FrontierResearch/PhasePath.lean) projects ordinary contractions to parallel edges on periodic terms. [Phase.distance](FrontierResearch/PhaseDistance.lean) counts changes of cycle. [Phase.equivalence](FrontierResearch/PhaseSearch.lean) identifies the exact comparison hypothesis with a total bound on the number of edges to a target cycle. [Phase.numerical](FrontierResearch/PhaseWarning.lean) specifies computation on paired codes. [Phase.cycles and Phase.noPeriodsOnly](FrontierResearch/PhaseResult.lean) check the positive theorem per fixed number of cycles and the negative result for bounds using periods alone. [Phase.oneCycle and Phase.noFirst](FrontierResearch/PhaseExamples.lean) check the examples. See [Section 8](../output/pdf/contractions.pdf#page=12) and the [combined replay](../results/projection.json).

## Counterexamples to four size limits

[Peak.Cut.separates](FrontierResearch/PeakCut.lean) checks every departure from a cycle by shifting to a chosen phase. [Peak.covers and Peak.exactList](FrontierResearch/PeakList.lean) characterize the list of parallel outcomes. [Peak.maxFailure and Peak.minFailure](FrontierResearch/PeakResult.lean) give examples with two independent copies. [Peak.sumFailure and Peak.meanFailure](FrontierResearch/PeakCost.lean) use a temporary extra argument, with [explicit size sums](FrontierResearch/PeakCarried.lean). These results concern paths through periodic terms. They do not refute the strategy. See [Section 9](../output/pdf/contractions.pdf#page=13) and [the audit](../results/peaks.json).

## Comparing closed fixed points

[Rotor.Comparison](FrontierResearch/RotorTest.lean) requires totality on all pairs. Correctness is restricted to closed terms fixed by complete development. [Rotor.reduction, equivalence and sufficient](FrontierResearch/RotorResult.lean) give the exact encoding, equivalence to the periodic search bound, and the conditional implication to Q005. See [rotation](FrontierResearch/RotorFixed.lean), [numerical construction](FrontierResearch/RotorCode.lean), [reflection](FrontierResearch/Slot.lean) and [controls](FrontierResearch/RotorControls.lean). No unconditional test is supplied.

[Origin.invariant](FrontierResearch/OriginKeep.lean) concerns constructor labels surviving all complete developments. [Origin.exactTest](FrontierResearch/OriginPalette.lean) uses a finite palette and a supplied positive return time. [Origin.limit](FrontierResearch/OriginLimit.lean) separates the test from conversion even on closed untagged fixed forks. See [Theorem 10.1 and the counterexample](../output/pdf/contractions.pdf#page=14) and [combined replay](../results/fixed.json).

[Root.counterexample](FrontierResearch/RootPair.lean#L66) exhibits two closed, untagged proper forks fixed by complete development. One root step connects them. [Root.left and Root.right](FrontierResearch/RootPair.lean#L40) separate both pairs of components by confluence and recurrence. See [Proposition 11.3](../output/pdf/contractions.pdf#page=16) and [combined replay](../results/roots.json). The general strategy follows from [Layers.avoidance](FrontierResearch/LayersResult.lean).

## Finite avoidance

[Ends.EscapeCondition](FrontierResearch/EndAvoid.lean#L28) asks for a periodic start with access to all but finitely many periodic targets after a finite deletion. It concerns only classes with infinitely many periodic terms. [Ends.program and sufficient](FrontierResearch/EndProgram.lean#L44) take it as an explicit hypothesis. The [numerical tests](FrontierResearch/EndProbe.lean) have no oracle. They use [finite certificates](FrontierResearch/EndAccess.lean), [allowed meetings](FrontierResearch/EndMeet.lean), [renewal](FrontierResearch/EndRenew.lean) and [extension](FrontierResearch/EndExtend.lean).

[Chain.classify](FrontierResearch/EndChain.lean#L87) and [Chain.condition](FrontierResearch/EndChainTail.lean#L74) verify this in the full conversion class of Block.point 0. [Controls](FrontierResearch/EndControls.lean) exhibit a nonempty accepted table and reject the two locked loops from StrictExamples. They include an explicit consequence of a negative answer. See [Section 12](../output/pdf/contractions.pdf#page=17), [proof replay](../results/ends.json) and [independent review](../reviews/ends.md).

## Closed periodic root redexes

[Root.criterion](FrontierResearch/EndRoot.lean#L104) reduces the finite avoidance condition to classes with a periodic root redex. [Seal.criterion](FrontierResearch/EndSealRoot.lean#L27) adds closedness. The key step is [eventual equality](FrontierResearch/EndSealEqual.lean#L60) for two reducts of a periodic term with the same marked image. [Path lifting](FrontierResearch/EndSealPath.lean#L103) allows stationary steps, and [endpoint correction](FrontierResearch/EndSealEscape.lean#L43) excludes the full cycles of finitely many targets. [Controls](FrontierResearch/EndSealControls.lean) also test the change of class. The restricted premise follows from the unrestricted result. See [C040](../research/claims/C040.md), [Section 13](../output/pdf/contractions.pdf#page=20), [review](../reviews/heads.md) and [fresh replay](../results/heads.json).

## Weak head paths

[Count.standard](FrontierResearch/CountFactor.lean#L72) factors full beta reduction into a deterministic weak head prefix and an internal suffix. [Count.obstruction](FrontierResearch/CountTrap.lean#L53) gives two necessary alternatives. In the second one [Traps.barrier](FrontierResearch/CountTrap.lean#L41) specifies the direction in which paths can get past a finite deletion. [Count.transport](FrontierResearch/CountTransport.lean#L106) transfers access between late weak head paths. See [the chain test](FrontierResearch/CountExamples.lean#L109), [transient ancestor](FrontierResearch/CountControls.lean#L66), [Section 14](../output/pdf/contractions.pdf#page=22), [review](../reviews/count.md) and [replay](../results/count.json). The separate counterexample to a positive head target at every assigned key is on paper.

[LiftHeadPath.longer](FrontierResearch/LiftHeadPath.lean#L67) lifts a finite prefix through one complete development. [LiftHeadCycle.crossing](FrontierResearch/LiftHeadCycle.lean#L39) iterates this step around an arbitrary cycle. [LiftHeadEscape.escapeAt](FrontierResearch/LiftHeadEscape.lean#L45) proves finite avoidance when there are infinitely many periodic terms and every reduct has finitely many periodic internal descendants. [LiftHeadEscape.obstruction](FrontierResearch/LiftHeadEscape.lean#L48) rules out the second alternative of Count.obstruction. See [the three controls](FrontierResearch/LiftHeadControls.lean) and [combined replay](../results/lift.json).

## Detours and return paths

[Detour.step](FrontierResearch/DetourStep.lean#L51) classifies the ordinary reductions in the L example of Section 14. [Periodic terms](FrontierResearch/DetourGraph.lean#L58) and [parallel edges](FrontierResearch/DetourGraph.lean#L69) correspond exactly to those of the argument. [Detour.escapeAt](FrontierResearch/DetourEscape.lean#L54) avoids a finite list by changing the height of the function before reducing the argument.

[ReturnHead.back](FrontierResearch/ReturnHeadPath.lean#L68) shortens a weak head prefix by projecting along a development cycle. [ReturnHead.escapeAt](FrontierResearch/ReturnHeadEscape.lean#L81) assumes a recurrent term with an infinite periodic set, nonrepetition and finitely many periodic starts at each head position. The [product test](FrontierResearch/ReturnHeadProduct.lean#L79) lies outside the finite internal case. [ReturnHead.criterion](FrontierResearch/ReturnHeadTest.lean#L32) restricts (E) to the remaining classes. See [Section 15](../output/pdf/contractions.pdf#page=26), [review](../reviews/detour.md) and [replay](../results/detour.json).

## Uniform access and the finite prefix restriction

[Context.threshold](FrontierResearch/ContextRemote.lean#L44) combines a [test with a fresh variable](FrontierResearch/ContextTest.lean#L44), [projection](FrontierResearch/ContextSpan.lean#L49) and [descent through fixed contexts](FrontierResearch/ContextDescent.lean#L75). The source bound in [Context.uniformAccess](FrontierResearch/ContextAccess.lean#L18) applies at every weak head position. The exceptional targets are chosen before the source. [Context.access](FrontierResearch/ContextAccess.lean#L43) handles every reduct whose weak head path misses the finite list.

[Context.necessary](FrontierResearch/ContextObstruction.lean#L33) gives a [finite prefix](FrontierResearch/ContextPrefix.lean#L16) at each term of a failing class and the extra restriction in the nonrepeating case. See [the criterion](FrontierResearch/ContextObstruction.lean#L47), [controls](FrontierResearch/ContextControls.lean), [Section 16](../output/pdf/contractions.pdf#page=29), [review](../reviews/context.md) and [replay](../results/context.json).

## Distance between development orbits

[Near](FrontierResearch/SyncVariable.lean#L46) allows different offsets on the two orbits. [Sync.far](FrontierResearch/SyncRange.lean#L64) excludes all but finitely many periodic terms near any finite list. [Sync.sufficient](FrontierResearch/SyncAccess.lean#L39) uses an entire path within a fixed radius. A [projection to a variable](FrontierResearch/SyncVariable.lean#L32) gives such a path at radius zero. [Sync.applied](FrontierResearch/SyncDistance.lean#L64) proves the exact increase under application. See the [infinite class](FrontierResearch/SyncFamily.lean#L71), [predecessor sequence](FrontierResearch/SyncControls.lean#L49), [paper](../output/pdf/contractions.pdf#page=32), [review](../reviews/sync.md) and [replay](../results/sync.json).

## An argument passed repeatedly

[Passage.persist](FrontierResearch/PassOften.lean#L74) and [independent](FrontierResearch/PassSlot.lean#L41) separate a unique marker passed infinitely often. For open terms choose the marker above all other free indices of the surrounding term. [splitPath](FrontierResearch/PassPath.lean#L15) and [both](FrontierResearch/PassPath.lean#L24) give the two inclusions for reducts. [splitMember](FrontierResearch/PassMember.lean#L48) and [combine](FrontierResearch/PassPath.lean#L39) give the corresponding periodic representatives, without unique parsing. [smallerClosed](FrontierResearch/PassDescent.lean#L40) permits a smaller open witness. [Cycle.criterion](FrontierResearch/PassCriterion.lean#L34) restricts the sufficient avoidance condition to closed periodic root redexes of exact weak head period two. See [Section 18](../output/pdf/contractions.pdf#page=35), [controls](FrontierResearch/PassControls.lean), [review](../reviews/passage.md) and [replay](../results/passage.json).

## Fixed predecessors in a nonrepeating class

[Delay.predecessors](FrontierResearch/DelayDrift.lean#L49) proves that infinitely many distinct periodic terms can pass one position. [classify](FrontierResearch/DelayCommon.lean#L32) gives the precise fixed points, and [common](FrontierResearch/DelayCommon.lean#L48) gives their common weak head position. [detour](FrontierResearch/DelayAvoid.lean#L59) and [escape](FrontierResearch/DelayAvoid.lean#L72) give paths around arbitrary finite deletions. [exampleClass](FrontierResearch/DelayLimit.lean#L32) shows that the hypothesis of [Sync.sufficient](FrontierResearch/SyncAccess.lean#L39) fails for every fixed starting trajectory and radius. See [Section 19](../output/pdf/contractions.pdf#page=38), [review](../reviews/delay.md) and [combined replay](../results/delay.json).

## A finite trap in a least failure

[Marker.separate](FrontierResearch/MarkerCycle.lean#L43) finds an entire argument passed repeatedly, using the [binder count and right turns](FrontierResearch/MarkerDepth.lean#L12). [Minimal](FrontierResearch/MarkerSmall.lean#L16) compares periodic witnesses across all classes including open terms. [Marker.exposes](FrontierResearch/MarkerSmall.lean#L77) uses the finite marked graph and the actual filling. See both [marker controls](FrontierResearch/MarkerControls.lean).

[Context.Forces](FrontierResearch/ContextChallenge.lean#L39) isolates the premise of the shared descent. The [old instance](FrontierResearch/ContextChallenge.lean#L58) still derives C046. The [new instance](FrontierResearch/TrapExpose.lean#L39) gives [uniform access](FrontierResearch/TrapAccess.lean#L26) for a least witness. [Trap.criterion](FrontierResearch/TrapCriterion.lean#L73) reduces finite avoidance to classes with a closed periodic root redex and a finite trap. [Trap.sufficient](FrontierResearch/TrapCriterion.lean#L83) still has a premise. [Trap.exampleClass](FrontierResearch/TrapExample.lean#L52) verifies a singleton trap with avoidance. See [Section 20](../output/pdf/contractions.pdf#page=40), [review](../reviews/trap.md) and [combined replay](../results/trap.json).

## Pairs of active origins and forced final contractions

[Origins.Round](FrontierResearch/OriginsCover.lean#L39) includes both endpoints. [Origins.Active](FrontierResearch/OriginsActive.lean#L14) quantifies over all finite lists of exceptions. In a caught class [activeCover](FrontierResearch/OriginsActive.lean#L31) gives a finite cover up to finitely many exceptions. [Origins.combine](FrontierResearch/OriginsPair.lean#L25) asks for a common start after enlarging the deletion. An active origin serving this start reaches both old origins. See the [local equivalence](FrontierResearch/OriginsPair.lean#L59), [global criterion](FrontierResearch/OriginsPair.lean#L68), [conditional strategy](FrontierResearch/OriginsPair.lean#L73) and [controls](FrontierResearch/OriginsExample.lean#L63).

[Forced.counterexample](FrontierResearch/ForcedExample.lean#L16) gives a separate class for each length m + 2. The [only contractions](FrontierResearch/ForcedSuffix.lean#L49) lead to the singleton trap, yet the class [satisfies avoidance](FrontierResearch/ForcedAvoid.lean#L33). See [Sections 21–22](../output/pdf/contractions.pdf#page=44), [review](../reviews/origins.md) and [combined replay](../results/origins.json). [Finite avoidance](../research/claims/C098.md) now supplies the pair premise and the strategy.

## One periodic representative per failure

[Section 23](../output/pdf/contractions.pdf#page=47) proves a sufficient condition for Q005. [Uniqueness](FrontierResearch/AnchorMeet.lean#L12) and [coverage](FrontierResearch/AnchorMeet.lean#L17) concern periodic terms. A [recognizer](FrontierResearch/AnchorProgram.lean#L14) gives a total recursive depth test. This is [equivalent](FrontierResearch/AnchorProgram.lean#L88) to one total Boolean program with an existential stage witness. The [program](FrontierResearch/AnchorProgram.lean#L60) uses this test without deciding avoidance or conversion. The old sharing and access theorems now follow from [local versions](FrontierResearch/EndMeet.lean#L52).

[Finite additions](FrontierResearch/AnchorFinite.lean#L34) are existential. [One and two loops](FrontierResearch/AnchorControls.lean#L72) test the local rule. The empty list suffices since there are no failures. See [review](../reviews/anchors.md) and [replay](../results/anchors.json).

## Representatives at the root

[Section 24](../output/pdf/contractions.pdf#page=48) compares two sufficient conditions. [Names.equivalence](FrontierResearch/NamesEquivalence.lean#L51) and [Names.strategy](FrontierResearch/NamesEquivalence.lean#L62) retain open terms. A general name gives its [first root phase](FrontierResearch/NamesFirst.lean#L27) if it has one. Conversely [exact finite lists](FrontierResearch/NamesCertificate.lean#L21) supply missing root names by [bounded tests](FrontierResearch/NamesTests.lean#L91). The [constructor rules](FrontierResearch/NamesBuild.lean#L25) preserve uniqueness. [Induction](FrontierResearch/NamesLift.lean#L35) gives coverage and the [program](FrontierResearch/NamesProgram.lean#L67) is effective.

[Different report times](FrontierResearch/NamesControls.lean#L47) can change the selection. [An application with Ω](FrontierResearch/NamesWrapper.lean#L45) checks the need for finite factors under the assumption of a failure. See the [review](../reviews/names.md) and [replay](../results/names.json).

## Closing a periodic class

[Section 25](../output/pdf/contractions.pdf#page=51) proves [Transient.criterion](FrontierResearch/TransientProgram.lean#L75) and the [strategy implication](FrontierResearch/TransientProgram.lean#L78). The empty list now suffices. The program tests [every preimage](FrontierResearch/EndSealEqual.lean#L15) at a [finite cutoff](FrontierResearch/TransientFibre.lean#L65). With depth bound k + 1 the test uses the fresh index k + 1, and [substitution](FrontierResearch/TransientStep.lean#L45) uses k.

[The common choice](FrontierResearch/TransientStep.lean#L17) gives [periodic preimages](FrontierResearch/TransientClose.lean#L53) and [injectivity within each class](FrontierResearch/TransientClose.lean#L35). See [the program](FrontierResearch/TransientProgram.lean#L43), [controls](FrontierResearch/TransientControls.lean), [review](../reviews/transient.md) and [replay](../results/transient.json). The [size argument](FrontierResearch/EndSealEqual.lean#L24) still gives the hypotheses used in [Section 13](../research/claims/C040.md) and [Section 20](../research/claims/C061.md).

## Reaching an active application

[Section 26](../output/pdf/contractions.pdf#page=53) proves [Sides.oneSide](FrontierResearch/SidesChoice.lean#L72). For a fixed active application and finite deletion, [one test](FrontierResearch/SidesChoice.lean#L16) works for every match. The [component bound](FrontierResearch/SidesProject.lean#L16) is independent of the served term. [Returning safely](FrontierResearch/SidesProject.lean#L42) gives the [unbounded choice of rounds](FrontierResearch/SidesChoice.lean#L48).

[Separation](FrontierResearch/SidesSeparation.lean#L44) confines the same side at both origins if they match. The [example](FrontierResearch/SidesExample.lean#L58) forces the right side. See the [review](../reviews/sides.md) and [replay](../results/sides.json). [Q005](../research/questions/Q005.md) and [Q006](../research/questions/Q006.md) now have positive answers.

## Recurrence under separation

[Theorem 26.5](../output/pdf/contractions.pdf#page=55) combines [Component.hits](FrontierResearch/ComponentHits.lean#L38) and [Component.obstruction](FrontierResearch/ComponentObstruction.lean#L43). The [supply lemma](FrontierResearch/ComponentSupply.lean#L22) chooses a new returning application below both given inputs. [Two successive choices](FrontierResearch/ComponentHits.lean#L23) suffice if either component has a reduct from which its projection is unreachable.

[Divided](FrontierResearch/ComponentFamilies.lean#L22) requires two infinite families of recurrent terms with both directions of access excluded. [Enclosed](FrontierResearch/ComponentFamilies.lean#L26) requires at least one recurrent term and puts all of them for that component class in the finite projection. See [the worked control](FrontierResearch/ComponentExample.lean#L60), [review](../reviews/components.md) and [replay](../results/components.json). No existence of a separated pair is claimed.

## Parallel balls

[Theorem 26.8](../output/pdf/contractions.pdf#page=56) gives [Balls.necessary](FrontierResearch/BallsLarge.lean#L54). Its [two families](FrontierResearch/BallsLarge.lean#L50) must each contain [arbitrarily large balls](FrontierResearch/BallsLarge.lean#L20). For every fixed radius and finite list, [choose a centre](FrontierResearch/BallsCenter.lean#L24) first, then test all endpoints with one component fixed.

[Proposition 26.9](../output/pdf/contractions.pdf#page=57) proves [Tower.strict](FrontierResearch/BallsBoundary.lean#L132). The class of two alternating erasers has [two infinite families](FrontierResearch/BallsControl.lean#L82). Yet every recurrent term in it hits the deletion [within two developments](FrontierResearch/BallsBoundary.lean#L119). See [review](../reviews/balls.md) and [replay](../results/balls.json).

## Periodic predecessors

[Theorem 27.1](../output/pdf/contractions.pdf#page=58) and [Sources.criterion](FrontierResearch/SourcesCriterion.lean#L70) equate global finite avoidance with the intersection of two infinite [predecessor sets](FrontierResearch/SourcesCriterion.lean#L16) for arbitrary convertible targets. The latter hypothesis would [suffice for Q005](FrontierResearch/SourcesCriterion.lean#L76). [Sources.simultaneous](FrontierResearch/SourcesTogether.lean#L37) chooses a single source before any eligible target. Only the paths to and from members of the prescribed ball must also avoid the extra finite list.

The controls give [one source for an infinite family](FrontierResearch/SourcesExamples.lean#L18) and [disjoint singleton sets](FrontierResearch/SourcesExamples.lean#L76) after a different deletion. See [review](../reviews/sources.md) and [replay](../results/sources.json). The enumeration observation is on paper. No algorithm for deciding infinitude or disjointness is claimed.

## Removing one size-increasing contraction

[Theorem 28.2](../output/pdf/contractions.pdf#page=59) is [Separator.criterion](FrontierResearch/SeparatorCriterion.lean#L40). The [test](FrontierResearch/SeparatorStep.lean#L36) uses the ordered endpoints of each forbidden step. Both targets must be [large](FrontierResearch/SeparatorStep.lean#L27) at the chosen level. The source size check on each step is enough since each destination of a path in the test satisfies the size bound independently. In [Entry](FrontierResearch/SeparatorEntry.lean#L31), a final source below the bound automatically satisfies the first alternative.

[Corollary 28.4](../output/pdf/contractions.pdf#page=61) is [Separator.entryCriterion](FrontierResearch/SeparatorEntry.lean#L53). It uses [transport](FrontierResearch/SeparatorLift.lean#L62) and [strict descent](FrontierResearch/SeparatorEntry.lean#L14). The [conditional strategy](FrontierResearch/SeparatorEntry.lean#L57) requires the full restricted test. The [examples](FrontierResearch/SeparatorAccess.lean#L61) cover an actual exposed function, two copies and a finite cycle. [Review](../reviews/separator.md) · [Replay](../results/separator.json)

## Linear contractions before a missing step

[Proposition 28.8](../output/pdf/contractions.pdf#page=62) is [Linear.exampleFamily](FrontierResearch/LinearExample.lean#L60) with [Linear.fires](FrontierResearch/LinearMark.lean#L107). The paper uses Tⱼ for [stack r (j−1)](FrontierResearch/LinearBase.lean#L31) when j ≥ 1. [Once](FrontierResearch/LinearMark.lean#L91) requires exactly one use. Each chosen contraction [transports the mark](FrontierResearch/LinearMark.lean#L99). [All contractions](FrontierResearch/LinearSuffix.lean#L43) at that term agree on the result. [Relevance](FrontierResearch/LinearRelevant.lean#L16) requires at least one use at every binder and excludes erasure on [all approaches](FrontierResearch/LinearExample.lean#L50).

[Three developments](FrontierResearch/LinearDevelop.lean#L68) return each stack to itself. [Large targets](FrontierResearch/LinearStacks.lean#L66) and [a path between them](FrontierResearch/LinearStacks.lean#L62) yield infinitely many common periodic predecessors, despite [the local obstruction](FrontierResearch/LinearSuffix.lean#L57). See [C086](../research/claims/C086.md), [review](../reviews/linear.md) and [replay](../results/linear.json).

## One parallel round from a finite deletion

[Theorem 29.1](../output/pdf/contractions.pdf#page=64) uses [Boundary.localCriterion](FrontierResearch/BoundaryCriterion.lean#L53) and [Boundary.pairCriterion](FrontierResearch/BoundaryPair.lean#L74). Both fix one class with infinitely many periodic terms. [The global equivalence](FrontierResearch/BoundaryPair.lean#L77) needs no such hypothesis because [eligibility](FrontierResearch/BoundaryPair.lean#L13) already implies it.

[Boundary.total](FrontierResearch/BoundaryCode.lean#L80) computes [the exact parallel image](FrontierResearch/BoundaryStep.lean#L21) on codes of lists. An entry can be repeated. This program does no filtering for eligibility. [Linked](FrontierResearch/BoundaryStep.lean#L18) checks both endpoints. [Avoid](FrontierResearch/EndAvoid.lean#L16) checks edge sources. In the proof a candidate lies outside the deletion by [Candidate.out](FrontierResearch/BoundaryCriterion.lean#L22). [Pred](FrontierResearch/SourcesCriterion.lean#L16) requires survival of both endpoints even on a path of length zero. The [simultaneous start](FrontierResearch/BoundaryCriterion.lean#L28) works for arbitrary targets with infinitely many periodic predecessors.

[Controls](FrontierResearch/BoundaryExamples.lean#L18) · [Review](../reviews/boundary.md) · [Replay](../results/boundary.json)

## Finite certificates on two layers

[Theorem 30.1](../output/pdf/contractions.pdf#page=66) uses [Sphere.localTest](FrontierResearch/SphereCriterion.lean#L84) for one periodic centre and [Sphere.exactCheck](FrontierResearch/SphereCheck.lean#L93) for all classes. The [strategy](FrontierResearch/SphereCheck.lean#L103) assumes [eventual acceptance on every valid triple](FrontierResearch/SphereCheck.lean#L91). [Layers.accepts](FrontierResearch/LayersResult.lean) proves this premise.

[Sphere.total](FrontierResearch/SphereCode.lean#L84) gives one recursive program for the [Boolean test](FrontierResearch/SphereCheck.lean#L62) on codes of (x,k,n,h). The return time is k+1. A [period bound](FrontierResearch/SphereList.lean#L62) computes the [exact layer](FrontierResearch/SphereList.lean#L80) on valid inputs. Lists can repeat entries. The [path search](FrontierResearch/SphereCheck.lean#L14) extends only from surviving vertices. The final vertex of each required path survives by layer membership. [Soundness](FrontierResearch/SphereCheck.lean#L66) and [eventual acceptance given a witness](FrontierResearch/SphereCheck.lean#L75) cover both directions. The paper spells out the length bound by induction and derives separate access for each target in Remark 30.4.

[Least stage on the identity chain](FrontierResearch/SphereExamples.lean#L94) · [Empty layer and false period](FrontierResearch/SphereExamples.lean#L117) · [Review](../reviews/sphere.md) · [Replay](../results/sphere.json)

## Two obstructions to shortcuts for finite avoidance

[LayersTrap.exampleClass](FrontierResearch/LayersTrapDrift.lean#L104) exhibits a minimal two-term trap even when every weak head path drifts. [The periodic set](FrontierResearch/LayersTrapEscape.lean#L59), [invariant for every detour](FrontierResearch/LayersTrapCatch.lean#L22) and [two disjoint paths](FrontierResearch/LayersTrapDrift.lean#L93) cover every positive period and every ordinary path from a surviving periodic start.

[LayersLine.exampleClass](FrontierResearch/LayersLineEscape.lean#L93) gives the entire integer line. [Walk](FrontierResearch/LayersLineDistance.lean#L16) allows a final free rotation. On periodic terms it measures distance at most n in the graph of cycles. [The distance formula](FrontierResearch/LayersLineDistance.lean#L46) and [coverage](FrontierResearch/LayersLineDistance.lean#L77) give a [unique midpoint cycle](FrontierResearch/LayersLineDistance.lean#L86) for every radius. Removing the middle vertex leaves two infinite components by the ordinary graph argument.

Each example passes [Sphere.check](FrontierResearch/SphereCheck.lean#L62) at all sufficiently large stages for every valid triple in its class. [Trap review](../reviews/layers-trap.md) · [Line review](../reviews/layers-line.md) · [Combined replay](../results/layers.json)
