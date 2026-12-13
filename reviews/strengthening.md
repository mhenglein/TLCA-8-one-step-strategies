# Follow-up review of TLCA 8

13 December 2026 · [Issue 11](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/11) · [Proof revision](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/e885f8369a7c31ccdbd56b81137e246a870efa07/formal)

The reviews below are internal AI checks with separate reading tasks. They extend the [earlier review](recheck.md). No human review or publication assessment is implied.

## Source and formal definitions

A fresh reader checked the TLCA question and the CMU report against the targets, the unrestricted strategies and the restricted variants. [Source notes](../sources/README.md) give the page references. In particular, §4 asks for one existential seed per conversion class. Section 5 requires both reductions to the meeting point and allows expansions. In §3 the proposed two-input function is total even when the condition on its answer does not apply.

The old phrase about closed terms allowed the reading that the same E and C preserve closedness. The erasing expansion example alone would show only a possible bad step. [C007](../research/claims/C007.md) shows that the actual functions can leave closed terms. The reader accepted the counterexamples and the replacement graph for closed inputs. The shared meeting proof uses one certificate argument on both domains.

## Objection about computability

The reader initially objected that `pairProgram` only transports a program already given in the template presentation to a lambda realizer. It does not convert every conventional syntax-code algorithm to that presentation. This is correct. The first inspection also found unfinished numerical operations and no combined audit. Those observations concerned the work in progress.

[Issue 12](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/12) led to a direct proof. [C009](../research/claims/C009.md) uses a bijective coding with recursive constructors. The numerical proof does not depend on template conversion or any enumeration of programs. The composition arguments in `Code` form a tuple indexed by `Fin k`. Induction over a finite tree is sufficient for the compiler. No operation reads an infinite sequence or calls an oracle.

After inspecting the numeric theorem the reader asked for a direct connection to a term-valued function and inclusion in the build and receipts. The reader rechecked [EffectiveOnCodes and noTotalSelector](../formal/FrontierResearch.lean) at e885f83, the build list, the audit and [receipt](../results/strengthened.json). The reader found no remaining mathematical or quantifier objection. The formal conclusion is for the explicit coding, plus the general constructor and size hypotheses. No invariance under arbitrary recodings is claimed.

## Reconstruction from the paper

A different reader started with the question and paper before checking Lean. For [C002](../research/claims/C002.md) they reconstructed projection by two triangles and the argument at the first new key of an old route. For [C003](../research/claims/C003.md) and [C004](../research/claims/C004.md) they checked the finite-center argument, the two omitted prefixes, and the restriction to closed conversions. They found no material gap. They also checked the revised page 4 with [C008](../research/claims/C008.md) and [C009](../research/claims/C009.md). The function b is constructed first, using its input as a subtree code. Only then is R chosen to compute the composition with the proposed bound. This avoids circularity.

The reader identified three wording issues. Page 2 now specifies a beta step when invoking parallel reduction. Page 3 uses a finite stage of a growing cover for the center test. The earlier text bounded individual syntax codes instead, which also works mathematically but differs from the implemented test. Page 4 now requires a total recursive function on all natural numbers and explicitly states the size property of the chosen bijection. The reader did not run the build.

## Verification

The integrator rebuilt a clean Git clone of e885f83 without a project cache. All 107 exact inventories, including the original 43, agreed. Fresh kernel replay passed. The direct impossibility theorem and the bijection proofs use only `propext` and `Quot.sound`. The executable strategies also depend on `Classical.choice` in proofs. The [program appendix](../research/claims/C008.md) distinguishes forward correctness on defined computations from divergence reflection. No test of finitely many terms establishes an unbounded claim.

The separate infrastructure run reports `INFRASTRUCTURE_ONLY`. It tests the repository and registered experiments. The mathematical check is [formal/check.sh](../formal/check.sh).

## The two histories of a N

A further paper reader challenged the box proof at [4e8443f](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/4e8443f0f4bf0c7305e45c880bda08702c5a0ec7). We recorded their counterexample in [issue 13](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/13). If one replaced only the literal N after the step N → a N, the zero numeral would require a projection to a b. It can only produce b.

This objection is valid for that replacement rule. The existing [Mark.hole and simPath](../formal/FrontierResearch/Boxes.lean#L48) track the entire residual aʲ N. The reader inspected those declarations, `atLam`, `Mark.replace`, `shape` and `bound`, then withdrew the mathematical objection. We added both histories to [C005](../research/claims/C005.md) and page 4. The paper now states both hypotheses for arbitrary U and links the projection and bound separately. Page 1 writes out the two reduction arrows, the iterate equalities and the order of the seed quantifiers. [TreeCode.onto](../formal/FrontierResearch/TreeCode.lean) excludes malformed codes in the direct argument.

The integrator ran the following four checks against the pinned Lean modules with warnings as errors. The two examples with negation would fail if the proposed projection were possible or a box could expose an abstraction. These checks illustrate the general proof. They are separate from the 107 audited declarations. To repeat after building the library with `lake build` in `formal/`, pass this block to `lake env lean -DwarningAsError=true --stdin`.

```lean
import FrontierResearch.Diagonal

open FrontierResearch Beta Tm Boxes Diagonal

-- Both computations can end in a N, but the occurrences have different histories.
example : Multi (app (app (numeral 0) (var 0)) (N 0)) (tail 0 1) ∧
    Multi (app (app (numeral 0) (var 0)) (var 1)) (var 1) ∧
    Mark 0 (var 1) (tail 0 1) := by
  exact ⟨Strategy.trans (applyNumeral 0 _) (tailReach 1), applyNumeral 0 _, .hole⟩

example : Multi (app (app (numeral 1) (var 0)) (N 0)) (tail 0 1) ∧
    Multi (app (app (numeral 1) (var 0)) (var 1)) (app (var 0) (var 1)) ∧
    Mark 0 (app (var 0) (var 1)) (tail 0 1) := by
  exact ⟨applyNumeral 1 _, applyNumeral 1 _, .ap .atom (.hole (i := 0))⟩

-- For [0], a b cannot be reached on the projected side.
example : ¬ Multi (app (app (numeral 0) (var 0)) (var 1)) (app (var 0) (var 1)) := by
  intro h
  have e := normal (i := 1) (unique (applyNumeral 0 _) h)
  cases e

-- No reduct of a box can supply the abstraction when it is used as a function.
example (i : Nat) (u : Tm) : ¬ Multi (tail 0 i) (lam u) := by
  intro h
  obtain ⟨j,e⟩ := reduct h
  cases j <;> cases e
```
