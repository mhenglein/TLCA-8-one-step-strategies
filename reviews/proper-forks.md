# Internal checks on closed proper forks

13 December 2026 · [Issue 34](https://github.com/mhenglein/TLCA-8-one-step-strategies/issues/34) · [Proof revision 2587975](https://github.com/mhenglein/TLCA-8-one-step-strategies/tree/2587975e042bac6ade01c4cb35e93816f5ed7553/formal)

## Mathematical reading before Lean

A separate reader used the question and paper material alone. They reconstructed the constant-prefix argument on recurrent terms and the eventual constant-prefix argument after erasure. The note now specifies the common reduct of the stabilized orbit point and the requested descendant. The reader counted the two steps at each of the example terms, including the step under the binder, and asked to see the lists after self-loops are deleted. Those lists are now explicit.

The reader considered the earlier ordinary argument for the zero case of the switch too short on reduction order, erasure and duplication. The note now gives the [inductive relation and simulation](../paper/proper-forks.md#why-reduction-order-does-not-affect-the-diagonal) and states what it means to return a numeral. The integrator checked these additions against [Frame.replace, Frame.step and prefixLift](../formal/FrontierResearch/SwitchPrefix.lean). The reader did not review this added paragraph. Neither review identified a counterexample.

## Formal comparison

An independent AI reviewer compared the original statement and [Q005](../research/questions/Q005.md) with [Proper.Restricted](../formal/FrontierResearch/ProperRule.lean) and the [equivalence](../formal/FrontierResearch/ProperJoin.lean). The question concerns contractions only. The four source results place no reliance on the restricted hypothesis.

* The numerical map is total on all term codes. Only its behavior on closed arguments enters the lifting proof. [Proper.runCode](../formal/FrontierResearch/ProperLift.lean) computes the least closing prefix afresh. The proof of eventual stabilization supplies no input to the code.
* A stationary contraction and a normal form can have the same output. [Proper.legalAt](../formal/FrontierResearch/ProperRule.lean) proves legality for both cases. Repair preserves the points reached at all previous indices, allowing their indices to change.
* A path that contains self-steps does not yet witness a choice. [Proper.forced](../formal/FrontierResearch/ProperJoin.lean) skips these steps. Each genuine disagreement uses two different changing successors. The [scope tests](../formal/FrontierResearch/ProperExamples.lean) cover erasure and duplication without assuming either side of C021.
* [Proper.impliesOld](../formal/FrontierResearch/ProperBound.lean) and the two-term control prove a strictly smaller exceptional set at a fixed radius. They do not exhibit a failed orbit of an earlier program. The existence of the full guide is still unknown. In particular, having examples of legal cofinal maps and examples of proper forks does not establish that one map has every required meeting.

## Binary comparisons

The reviewer pointed out that the diagonal uses the [family predicate](../formal/FrontierResearch/SwitchDiagonal.lean) `Switch.Decider`. The note now distinguishes the Lean statement from its application to numerical tests. Here is the extra step for any total recursive binary program b on term codes, with output 1 interpreted as yes.

```lean
import FrontierResearch.ProperLimits
open FrontierResearch FrontierResearch.Eff
example (b : Nat → Nat → Nat) (hb : Recursive.Binary b) :
    Switch.Decider (fun x y => decide (b (TreeCode.encode x) (TreeCode.encode y) = 1)) :=
  fun hx hy => (hx.num.binary hy.num hb).eq (C.const _ 1)
```

The integrator checked this snippet separately with Lean 4.33.1 and warnings as errors against the incremental build of 2587975. It is an example in this review, outside the 273 named inventories. The formal radius theorem [Proper.far](../formal/FrontierResearch/ProperLimits.lean) already quantifies directly over `Recursive.Binary`. It does not imply failure of a strategy whose orbits are allowed to meet later.

## Verification

[The fresh replay](../results/proper-forks.json) covered the combined proof sources. All previous 237 axiom inventories were reproduced exactly, including those depending on the newly public scope lemma and the repackaged switch diagonal. The readers ran no independent Lean build.
