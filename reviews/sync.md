# Review of distance between development orbits

13 December 2026 · Internal AI review · [Investigation](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/72) · [Review](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/73) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/d74e6688e95bb03c6e6ecdb6f7f35e2dfe2cdb0d)

## Scope

Under [the original definitions](../sources/README.md) the joining strategy in [TLCA 8](https://tlca.di.unito.it/opltlca/problem8.pdf) may expand. [Q005](../research/questions/Q005.md) requires a single total recursive function of the current term taking one contraction whenever possible, fixing normal forms and joining all convertible pairs after possibly different numbers of iterations. [C038](../research/claims/C038.md) makes [(E)](../research/questions/Q006.md) sufficient. Section 17 treats a sufficient condition for (E) and two examples. No theorem here gives a general answer to Q005.

## Before reading the new Lean proof

The first reader reconstructed Section 17 from the [problem](../research/problem.md), [Q005](../research/questions/Q005.md) and the draft before reading the new Lean proof or other reviews. The key point is to remove all initial positions of the chosen trajectory that could still hit the deletion. Only finitely many periodic starts lie near this enlarged deletion at one fixed radius. The selected ordinary path must stay near its start **through its endpoint on the trajectory**. [C046](../research/claims/C046.md) then supplies the remaining direction. This uses neither an effective choice of the trajectory nor a bound on the number of ordinary contractions.

After comparison with Lean, the reader accepted the derivation and requested more detail on the finite range, final position, negation of the path test, each substituted intermediate term, indices in the stack, and inheritance of recurrence. They also pointed out that an arbitrary chain witnessing the distance may pass through nonperiodic terms. The [revised paper](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/9b50205250b3b13997196a9ec82d4fd9bf287dfb) gives a common shift past all thresholds in the finite chain, so that only then is the bound on adjacent periodic indices applied. It includes the requested clarifications and the case q₀ = I f₀.

## Independent formal reading

A separate reader traced [Match](../formal/FrontierResearch/SyncPattern.lean#L52), [substitution under binders](../formal/FrontierResearch/SyncSub.lean#L38), the erased redex, [Within](../formal/FrontierResearch/SyncAccess.lean#L15), the delayed argument and the [lower bound](../formal/FrontierResearch/SyncDistance.lean#L48). They found no error in the side of the application or the count of rounds. They raised three scope questions.

* [Near](../formal/FrontierResearch/SyncVariable.lean#L46) permits independent offsets. This is the intended definition. Only the [substitution equality](../formal/FrontierResearch/SyncVariable.lean#L32) requires equal indices, with one threshold independent of every substitution. The paper now emphasizes the difference.
* [family](../formal/FrontierResearch/SyncFamily.lean#L71) gives closedness for f₀, recurrence, drift, an infinite periodic set and (E). It does not package the explicit fixed points into this one statement. The paper now lists the extra declarations. For every n, [stable](../formal/FrontierResearch/SyncHistory.lean#L39) and [join](../formal/FrontierResearch/SyncFamily.lean#L21) give a fixed point in this class. Its size is at least n by [large and height](../formal/FrontierResearch/SyncFamily.lean#L30). No claim needs a separate Lean theorem of injectivity or closedness for all qₙ.
* The predecessor step Xⱼ₊₁ → Xⱼ is a single ordinary weak head contraction. The other direction is parallel, internal when j > 0. The [proof of recurrence](../formal/FrontierResearch/SyncControls.lean#L38) serializes it. Section 17 makes the distinction explicit. The residual observation follows from the application rule.

The formal reader also asked for registration and a new proof receipt after the isolated proof commit. These accompany [A025](../research/approaches/A025.md) and C048 through C051. Neither reader ran the builds. No mathematical disagreement remains on the stated claims.

## Additional challenges

* The reverse history in [C051](../research/claims/C051.md) arose in [issue 71](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/71#issuecomment-7682085935). An independent reader confirmed that projection through a shortest first visit bounds the difference of two prefix lengths over one phase. Iteration can leave the finite set of one-step parallel targets. The reader described the higher Xⱼ as transient. This only holds for complete development. [Sync.recurring](../formal/FrontierResearch/SyncControls.lean#L38) proves that **every** Xⱼ is recurrent for ordinary reductions. [Sync.history](../formal/FrontierResearch/SyncControls.lean#L49) makes the distinction explicit.
* Another reader tested bypassing (E) with the table from [A018](../research/approaches/A018.md). Even if one can install a late endpoint in an empty table, old keys can divert the routes to it and new keys can block paths from it. A general extension lemma is missing. See [the recorded limitation](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/71#issuecomment-7682317040).
* The [erasure test](../formal/FrontierResearch/SyncControls.lean#L67) rules out equality at an arbitrary intermediate round. The [application test](../formal/FrontierResearch/SyncDistance.lean#L64) refutes even a fixed upper bound after a shared argument. [A025](../research/approaches/A025.md) separates these observations from the main sufficient condition.

## Verification

[Lean evidence](../results/sync.json) records the 1063 exact checks and fresh kernel replay on the 220 unchanged formal inputs. [Paper evidence](../results/sync-paper.json) records the clean build, separate standalone build, rendering and link checks. The integrator ran the checks separately from the readers. See [issue 73](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/73) for the released main SHA and public readback.
