# Review of the nonrepeating trap

14 December 2026 · [C092](../research/claims/C092.md) · [Issue 85](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/85) · Internal AI review

A reader proposed the erasing generator. A second reader independently checked the formulas and then read the four new Lean files and their dependencies. The integrator wrote the proofs, checked the source and compared the conclusions to [C061](../research/claims/C061.md) and the [finite-stage criterion](../research/claims/C089.md).

## Corrections and failure tests

* The first proposal developed U Y to d(Y) D(d(Y)) and allowed extra periodic pairs. This overlooked K z under the binder. Its contraction makes the correct answer d(Y) B, as checked in the turn case of [images](../formal/FrontierResearch/LayersTrapStack.lean#L104). That correction reduced the proposed cut to U B and U U.
* A grammar allowing arbitrary pairs with D wrappers is suitable for unrestricted reducts but too broad for the trap. In particular U D(B) already lies beyond the first hit on the trajectory from U B. The stronger [invariant](../formal/FrontierResearch/LayersTrapCatch.lean#L17) controls where a wrapper may occur. It does not bound the payload. Empty paths and last hits are allowed by [Traps](../formal/FrontierResearch/CountTrap.lean#L15).
* The right component keeps its original base along the two trajectories used for the lower bound. This assertion would be false for general pairs, which can exchange stacks. The introductory comments were narrowed after review.

## Quantifiers and dependencies

1. [Member](../formal/FrontierResearch/EndParts.lean#L12) uses conversion and a positive return. The argument goes through the preceding phase twice. It does not presume that the candidate is fixed or that its period divides two. The converse gives a two-round return on the entire classified set.
2. [Drift](../formal/FrontierResearch/CountTransport.lean#L14) means eventual avoidance of each finite list. Unbounded size along one deterministic path suffices. The [transport](../formal/FrontierResearch/LayersTrapDrift.lean#L44) goes backwards along reductions **to** a recurrent point. The two disjoint paths start at periodic terms, so testing the empty detour suffices to exclude every singleton.
3. The [detour](../formal/FrontierResearch/LayersTrapEscape.lean#L45) bounds all edge sources. In [escape](../formal/FrontierResearch/LayersTrapEscape.lean#L74) the final target is closed and outside the list of terms of size at most n. Thus every required endpoint also survives. The cut used for the trap and the arbitrary deletion used in this argument need not agree.
4. [Acceptance](../formal/FrontierResearch/LayersTrapEscape.lean#L87) applies to every centre convertible to the example with a witnessed positive return k+1. The stage bound can depend on the centre, witness and radius. There is no deadline for arbitrary classes.

The compiled [combined result](../formal/FrontierResearch/LayersTrapDrift.lean#L104) belongs to this class only. See the [combined verification](../results/layers.json). No paper release or external review is claimed.
