# Review of the label argument and the two sequences

14 December 2026 · Independent internal AI readings · [Scope](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/114#issuecomment-7692442757) · [Follow-up](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/111#issuecomment-7693555401) · Local base `928273a1bc8c606ac3e6e471744e066fcbc653b9`

These are **ordinary mathematical proofs**. The existing fresh replay at [the examples](../results/layers.json) does not include the general label and coordinate arguments.

## C094

Two readers independently checked [the draft](../research/claims/C094.md), including substitution under binders, the second complement, repeated selections, the matrix argument and the lift from periodic paths. A third reader checked the same dependencies while reviewing C095. No counterexample was found. The connection with [Lévy's labels](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf) concerns the contraction rule. We use the stated numerical interpretation and give the properties needed here directly.

* The redex time sits on the immediate lambda, not on the application. A root modification caused by another contraction can raise the application time without disturbing that lambda. Substituting in an argument copies or erases the whole marked pair. No time inserted during a parallel step is incremented again in that step.
* The intersection formula concerns selections on the same source. Intermediate redexes need not be redexes in the full development. The second complement picks residuals of first-round creations, not every redex created in the two steps.
* The normalizing algorithm uses bounded **parallel** rounds. The proof of uniqueness uses completion to the union, including the case where every copy of a contracted argument vanishes. Arbitrarily many ordinary steps are allowed in the avoidance question.
* A reader requested the explicit identity for transport of the canonical vector by normalized development. Another asked about the domains of the two full developments in the inverse argument. The text now spells these out. In particular the composite through a complementary selection lands at the **next** phase. The negative time of each selected link is obtained from the **preceding** stable selection. It is insufficient to estimate just the current step's output.
* The statement about a uniform return follows from the lift, after replacing each witnessing selection by a repeated one at the same endpoints. Simply repeating the source period is unjustified. Paths stay directed, and zero lengths and normal terms are allowed. Invalid proposed returns need no search.

## C095

Two independent readers checked [the proof](../research/claims/C095.md), especially the extension to absent entries, permutation of columns, action on each fibre, one-way inequalities and the number of surviving regions.

* A critical entry is an integer in the original domain. The extended domain allowing −∞ is used only to derive the form of an isomorphism. Truncation by a constant tuple preserves all inequalities, including across distinct blocks. A shared target cycle can be rotated to the **same term** on both paths, where one fixes the same coordinate system.
* The projection of a tuple edge uses separate uniform shifts on the two tuples. In the slack argument the extra lower bound is itself a difference inequality. Raising an upper set preserves every inequality. The start lies farther from the deleted cycles than the number of steps used.
* The group of translations has finite index in the group of changes of coordinates, by the finite permutation group. No computation of this group is required. Rational independence yields intersections of the two signed half-spaces for different rows. The one-row case only needs disjoint predecessor sets, supplied by [C088](../research/claims/C088.md) for a single finite F.
* A reader identified an imprecision in the last passage to ordinary targets. The two half-space images alone might omit cycles with nonzero within-block offsets. The corrected statement joins all but finitely many cycles to one of those images **outside** the exceptional cycles via bounded interpolation. Membership in each predecessor set is constant on those components by [C087](../research/claims/C087.md). In particular overlap of the two images would already contradict failure. Both endpoints survive.

## Limits

These proofs give no decision algorithm for conversion and no effective test of whether a sequence escapes. [C095](../research/claims/C095.md) retains the ordinary-path problem for two particular sequences. The new statements use earlier periodic projection and finite avoidance results. The earlier results do not use the new claims. Neither [Q005](../research/questions/Q005.md) nor [Q006](../research/questions/Q006.md) is decided by C094 and C095 alone.

A reader also supplied the last collision refinement of C095. I checked the sign argument using a fixed element of Γ and its bounded within-block offset. On the chosen axis the projected points are distinct in a failure. In the other direction one need not infer boundedness from a collision. The earlier finite-or-escaping dichotomy suffices.
