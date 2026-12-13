# Review of the nonrepeating result

13 December 2026 · [Issue 37](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/37) · [C025](../research/claims/C025.md) · [C026](../research/claims/C026.md)

**Outcome.** Two independent internal AI readers found no outstanding objection to the stated coverage. Neither reader ran a build. This is a partial answer to [Q005](../research/questions/Q005.md). The four original statements are unchanged.

## Reconstructing the argument before Lean

The first reader used the original problem, Q005 and the working paper without opening Lean or earlier reviews. The account obtained from [pages 8–9](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/89663eba034659b79b64e5df6390e024133b299e/output/pdf/contractions.pdf#page=8) was as follows.

1. At a blocked parallel step the remaining endpoint lies in the ball of the blocking key. The obligation supplies an exact iterate of that endpoint. For a step from index i to i+1 this reaches index i+1+k, strictly larger even if k = 0.
2. Every fixed finite union of balls is eventually avoided on a nonrepeating orbit. A sufficiently late parallel step can be serialized despite the table. The two triangle arrows carry this access along a conversion path with a shift of zero or one at each edge.
3. First gather all affected starts at one late iterate. Their paths may introduce new obstructions. Choose a second threshold for this enlarged table. Stop the subsequent walk at the first point with a parallel arrow to an iterate beyond the second threshold. A key just written on the walk cannot obstruct this last serialization, since it would already have passed the stop test.
4. This argument recovers access to late iterates from each assigned key. Only now does the development case of the obligation give safety. Repetition permits the ordinary extension. The counter and changing-step repair preserve the guarantee.

The reader asked for the first-stop reasoning to be explicit, including why the stop itself has no assignment. We added both reasons to page 9. The temporary common endpoint is not used as a safety proof for all keys. An ordinary return path need not force the developments to repeat. The example on page 9 illustrates the distinction.

A separate analysis of periodicity supplied the two out-of-phase copies of a three-cycle on page 8. The first reader confirmed the computation. This example is ordinary mathematics. It rules out a cycle-overlap test. It does not rule out other comparison tests.

## Comparing the declarations

The second reader independently inspected the nine Ray modules at [5465aa5](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/5465aa55c9c59e24c7fffaa5689fc5f4ee2d9896/formal/FrontierResearch). They checked full beta steps, the size bound, class invariance, both threshold inequalities, the changed endpoint, the semantics of the positive tests and the final quantifiers. The numerical test uses the existing beta system and its computable development. No decision about repetition is an input to the program.

[Ray.program](../formal/FrontierResearch/RayProgram.lean) permits an exception on the first argument. [Ray.invariant](../formal/FrontierResearch/RayOrbit.lean) makes the condition symmetric on convertible inputs. [Ray.uniform](../formal/FrontierResearch/RayResult.lean) adds the tag test in the conclusion and a changing step whenever possible. The exception concerns complete developments, not the strategy orbit. [Ray.examplePair](../formal/FrontierResearch/RayPair.lean) gives a pair in the exception without asserting that its orbits miss each other. These scope cautions are retained in C025, C026 and the working paper.

## Integration checks

The [fresh replay](../results/rays.json) checked 354 axiom inventories, preserving the previous 314 exactly. No change to the earlier formal modules was needed. The [paper build](../results/rays-paper.json) reproduces both PDFs. We inspected the revised first page and the two new pages, including the final first-stop paragraph. All 119 link annotations were checked, including 77 distinct pinned declaration targets. The four-page paper is unchanged. These checks cover the present claims only.
