# Review of the class with a common position

14 December 2026 · Internal AI review · [Issue 78](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/78) · [Proof](https://github.com/mhenglein/TLCA-8-one-step-strategies/commit/bac2426b255f9ef54890f4a146fb9aee7c91aec3) · [Theorem 19.1](../output/pdf/contractions.pdf#page=38) · [Source](../paper/contractions.tex)

## Scope

[Issue 68](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/68) asks whether one term in a nonrepeating class can have infinitely many periodic weak head predecessors. [C055](../research/claims/C055.md) supplies distinct fixed points as witnesses. [C056](../research/claims/C056.md) gives an avoiding path, and [C057](../research/claims/C057.md) shows that bounded distance is unnecessary. The example settles neither [finite avoidance for all classes](../research/questions/Q006.md) nor the [contraction-only question](../research/questions/Q005.md).

## Reconstruction before Lean

A fresh reader checked the source question, Q005 and Q006, then the paper before opening Lean. The reader recovered closure under full beta from the grammar for the two components. The equation d²v = e(v) leaves the two families sₙ and tₙ. Each follows weak head steps to C₀ B₀. For a finite deletion, one can instead grow both components beneath the outer abstractions. After removing the layers one reaches Bₖ Bₖ and can use Theorem 16.1. The reader also reconstructed projection through an arbitrary reduction to t₀ and the finite distance argument, then checked the classification and common position against Lean.

The reader asked for the role of recurrence and the bound on k to be explicit. Section 19.1 uses recurrence of a convertible fixed point to reach it from t₀. Section 19.2 chooses N above all forbidden sizes and k at least max(1,N), late enough for Theorem 16.1. Thus even one Bₖ keeps the second part of the detour clear.

## Separate proof review

A second reader checked the definitions and proof dependencies against the example at bac2426. The [development equations](../formal/FrontierResearch/DelayCore.lean#L69) differ from the weak head steps. The sizes of the fixed terms and the [unbounded sizes along one path](../formal/FrontierResearch/DelayDrift.lean#L37) serve distinct purposes. The former supply infinitely many predecessors and the latter preclude repetition. Omitting D₀ would break closure under the contraction of I I in C₀. The [classification](../formal/FrontierResearch/DelayCommon.lean#L32) covers exactly the fixed points in the class. It imposes no condition on paths from all convertible terms.

The [late pair](../formal/FrontierResearch/DelayDrift.lean#L55) uses a finite initial segment and the earlier exit theorem. The [detour](../formal/FrontierResearch/DelayAvoid.lean#L59) bounds the sizes along both parts. Avoidance in Lean tests edge sources. The starting point is checked separately and forbidden targets can be included among the finite exceptions.

For any convertible u there is a fixed path to t₀. Projecting prefixes through this path gives a [bound depending on u](../formal/FrontierResearch/DelayRange.lean#L76). Three centres suffice for the weak head positions from t₀. Apply the finite range lemma with the sum of the two bounds. In the [endpoint conclusion](../formal/FrontierResearch/DelayLimit.lean#L17) one must fix u and the radius before taking the finite exceptional set. [Issue 71](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/71) also permits arbitrary ordinary paths outside the deletion.

No unresolved mathematical objection. These readings are separate from the [clean replay](../results/delay.json) and [paper checks](../results/passage-paper.json).
