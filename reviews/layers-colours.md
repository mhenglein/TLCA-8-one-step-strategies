# Review of the two restricted developments

14 December 2026 · [Issue 111](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/111#issuecomment-7693555401) · Local base `e589d1e99de8c399549120a8f2aea7ff8c9345d0` · Internal AI review

**Outcome.** Accepted as an ordinary argument. Three independent readings examined the continuation of [C094 and C095](layers.md). The later [Lean proof](layers-proof.md) bypasses the classification, the infinite sequences, the finite projection and the explicit changes of sort. A replay of that proof does not certify this route.

## Failure gives a simultaneous return

The main danger in [C096](../research/claims/C096.md) is to assume that a grid of the two restricted developments always gives the two prescribed axes. One group may already have contributed a negative finite value to the other axis. The argument only identifies W(n,0) with Uₙ after erasing labels. To get from this point to the second sequence it continues S for n+k rounds and completes the result by mixed contractions.

The finite projection preserves maximum and successor. The full labels enter the proof that the completion cannot be where the deletion occurs. In particular a mixed step is considered with its whole preceding path, with projections long enough to return both input label vectors. A recurrent nonempty selection has a critical link by following zero contributions backwards through a repeated selection. At the projected mixed edge the two entries are finite on every selected link, whereas each critical index has exactly one finite entry. Thus the projected edge is empty.

The quantifiers matter. For each sufficiently large n choose k large enough for the second tail and outside all eventual cycles of forbidden terms and all cycles meeting the parallel image. All ordinary intermediates of the completion enter that cycle. An ordinary hit during a restricted round places its endpoint in the parallel image by inside-out serialization. Infinitely many hits of equal difference give equality of two decorated terms only **after** projection to a finite set of marks.

## Why one axis must repeat

[C097](../research/claims/C097.md) checks sort changes at function positions, under binders and after an argument is substituted. A retained change can acquire a new immediate child. The old underlying root mark is a lower bound for the replacement because both the application and variable cases pass it on. The text now spells this out. An old redex cannot switch to the opposite active colour by adding a mark. A string of changes before a lambda in function position therefore prevents a crossing contraction. Erasing all changes and extra times recovers precisely the operations of C096.

The time bound is on completed rounds, including empty rounds. The table interpretation needs equality for arbitrary arguments, including those without syntactic representatives. One partition of the opposite parameters must work simultaneously for all local arguments to a binder. The induction includes the argument in the local parameter before taking any partition. A cross-sort change uses only size, so the needed refinement is finite.

On the returned diagonal fix a pair of parts containing infinitely many multiples of the return time. Freeze one such multiple on one coordinate. The other can grow without bound. Commutation and the common return then give infinitely many bounded-size positions on just one axis. Free variables have fixed finite support and time marks have been discarded. A deterministic orbit with such a repeated labelled term is finite. This contradicts the required escape.

This proof is historical context for the uniform finite bound in [C098](../research/claims/C098.md). No termination estimate for the resulting joining strategy or decision procedure for periodic comparison follows here.
