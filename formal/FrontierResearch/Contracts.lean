import FrontierResearch
import FrontierResearch.Controls
import FrontierResearch.Seed

/-! Restate the public types without the effectiveness or conversion aliases.
A vacuous promise, variable program or extra oracle cannot simply be added
to the entry point and pass these checks. -/
namespace FrontierResearch.Contracts
open Beta Cofinal Recursive

private def unary (f : Tm → Tm) :=
  ∃ F : Nat → Nat, (∃ p : Code 1, ∀ x y, run p x y ↔ y = F (x 0)) ∧
    ∀ t, F (TreeCode.encode t) = TreeCode.encode (f t)

private def binary (H : Tm → Tm → Tm) :=
  ∃ F : Nat → Nat → Nat, (∃ p : Code 2, ∀ x y, run p x y ↔ y = F (x 0) (x 1)) ∧
    ∀ t u, F (TreeCode.encode t) (TreeCode.encode u) = TreeCode.encode (H t u)

private abbrev conv := Path (fun x y => Step x y ∨ Step y x)

open Strategy Joining Enumeration in
theorem four :
    (unary A ∧ (∀ x, ((∀ y, ¬ Step x y) ∧ A x = x) ∨ Step x (A x)) ∧
      ∀ x y, Multi x y → ∃ n, Multi y (System.iterate A x n)) ∧
    (unary C ∧ (∀ x, Step x (C x) ∨ Step (C x) x) ∧
      ∀ x y, conv x y →
        ∃ m n z, System.iterate C x m = z ∧ System.iterate C y n = z ∧
          Multi x z ∧ Multi y z) ∧
    (unary E ∧ (∀ x, Step x (E x) ∨ Step (E x) x) ∧
      ∀ x, ∃ s, conv x s ∧ ∀ y, conv x y → ∃ n, System.iterate E s n = y) ∧
    (¬ ∃ H, binary H ∧ ∀ x y, conv x y → Multi x (H x y) ∧ Multi y (H x y)) :=
  tlcaEight

open ClosedVariants.Restricted in
example : unary joinStep ∧ unary enumStep := Eff.effectiveStrategies.2.2.2

open Controls Tm
-- Executable examples. A repeated redex is still a legal contraction.
#guard steps M == [M,N]
#guard steps N == [N]
#guard steps I == []
#guard TreeCode.inverse (TreeCode.encode (app I (var 1))) == app I (var 1)
-- The free variable must pass under a lambda without capture.
#guard beta (lam (var 1)) (var 0) == lam (var 1)
#guard beta (app (var 0) (var 0)) I == app I I
#guard beta (lam (var 0)) omega == I
-- Check a path of length zero and a failed extension at the same depth.
#guard (paths Strategy.syntaxCover Strategy.StepList M M).test 0
#guard !(paths Strategy.syntaxCover Strategy.StepList M N).test 0

end FrontierResearch.Contracts
