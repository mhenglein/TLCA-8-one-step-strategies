# Recurrent components and computable comparisons

13 December 2026 · [Issue 32](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/32) · [Proof revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/4faf07eb2d254dab51c4769259ddb0b97c740fc6) · [Clean verification](../results/recurrence.json)

**Verdict.** [C016](../research/claims/C016.md)–[C018](../research/claims/C018.md) are results about full beta reduction. [C019](../research/claims/C019.md) is an obstruction on a different graph. None establishes or refutes [Q005](../research/questions/Q005.md). The reviews were internal AI readings, independent of the writers. There was no external peer review.

## First reading before Lean

A fresh reader reconstructed §§1–2 from [the note at 520a503](https://github.com/mhenglein/TLCA-8-one-step-strategies/blob/520a503655a1f8bc65a948cdb07e44da5946b8d3/paper/contractions.md) and the problem before opening proofs or prior reviews. The reader identified the two cases for the extension. Either the starts can be brought past all keys, or a blocked return stops at a recurrent fork key. Installing the routes backwards allows the same endpoint to serve the new commitments. The reader also reconstructed the two modes of the numerical switch, the approximation by a term ending in Ω and the diagonal using a normal program literal.

The first reading exposed a quantifier risk. It described **every** allowed path as cofinal. The proof only needs **one** such path for each given reduct. The empty table already permits the path that keeps contracting Ω in Ω (I I) forever, missing the cone of Ω I. The note now says this explicitly. The rule on passing pairs applies to all keys, before learning which are recurrent. It is used at recurrent fork keys.

## Formal comparison and responses

The same reader then checked the schedule, positive invariant, numerical program and switch proofs. The beta sources reviewed at 520a503 are identical at 4faf07e. The reader checked the clarified wording afterwards.

* The orbit indices start at zero. Assignments persist, and the stage serving an input depends only on that term. The exception test certifies a fact about the class. It supplies no advice to the numerical program.
* A prior reader at e7185f4 identified that a family closure condition on budgets should be connected explicitly to total binary recursion on the term codes. [ProtectBeta.numerical](../formal/FrontierResearch/ProtectBeta.lean) does this at 6dd9d24. Its quantifiers give a strategy for each prescribed radius. Interchanging those quantifiers remains unjustified.
* [Switch.prefixLift](../formal/FrontierResearch/SwitchPrefix.lean) proves that a sufficient approximation depth exists for each finite reduction. No effective bound on arbitrary meetings follows. The note now uses the existential statement.
* The reader questioned whether all incorrect tests must be sound on yes answers. [Switch.against](../formal/FrontierResearch/SwitchDiagonal.lean) needs no soundness. It forces one wrong Boolean result. Only `missed`, which forces a false negative, assumes positive soundness on the specified pairs. The reader confirmed this distinction after rechecking. The note explains how a total binary test on codes gives the required family action.
* A separate read-only attack examined disjoint finite sets closed under allowed moves. Those are sufficient certificates of permanent separation, as in [the locked example](../formal/FrontierResearch/StrictExamples.lean). They need not exist for infinite trapped regions in the abstract graph. The attack gave no proof that every bad beta table is detected.

## Graph review

A separate reader reconstructed the graph from [C019](../research/claims/C019.md) before opening the four Barrier files at 4faf07e. Running the program on its own code gives a bridge between the two unused arms. Return to an origin repeats the strategy's initial choice. The reader checked uniqueness through all probe depths, the directed path between the origins, the confinement of both orbits and the numerical coding. The positive cofinal strategy and the explicit directed path rule out vacuity.

The reviewer flagged three presentation points. First, the result concerns directed graph steps. Second, self-loops at invalid codes are part of the extension to Nat. Third, the lemma called `confluent` gives a path back along any conversion. For ordinary confluence of two forward paths, reverse each by a path and meet at the start. The claim record now spells these out. The reader also saw this review link before the record was written. The final repository check validates the link.

## Verification and limits

The integrator read back the hypotheses and checked every changed Lean module. The [archive receipt](../results/recurrence.json) records 213 exact inventories and fresh kernel replay. The prior 167 inventories have not changed. Readers did not rerun the full build independently. No outstanding objection to the stated partial results was reported. This leaves the unrestricted contraction strategy question open.
