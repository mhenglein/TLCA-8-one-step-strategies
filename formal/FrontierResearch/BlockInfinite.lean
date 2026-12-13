import FrontierResearch.RayPair

/-! One class has infinitely many period-one terms. Each complete
development removes one identity from the chain and appends one. -/
namespace FrontierResearch.Block
open Beta Tm Ray Diagonal
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

def part := lam (lam (var 1 ⬝ var 1 ⬝ (var 0 ⬝ I)))
def gate := lam (part ⬝ part ⬝ (var 0 ⬝ I))
def point (n : Nat) := gate ⬝ chain (n+1)

theorem fixed (n : Nat) : star (point n) = point n := by
  change gate ⬝ (star (chain (n+1)) ⬝ I) = _
  rw [shrink n]
  rfl

theorem distinct {i j} (a : point i = point j) : i = j := by
  have h := congrArg size a
  simp only [point,size,count] at h
  omega

theorem descend (n) : Step (chain (n+1)) (chain n) := by
  induction n with
  | zero => exact .root _ _
  | succ n ih => exact .appLeft ih

theorem infiniteCore :
    (∀ i j, point i = point j → i = j) ∧
    ∀ n, star (point n) = point n ∧ Multi (point n) (point 0) := by
  refine ⟨fun _ _ => distinct,fun n => ⟨fixed n,?_⟩⟩
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact Strategy.ofPath (.cons (Ray.edge (.appRight (descend (n+1)))) (Strategy.toPath ih))

end FrontierResearch.Block
