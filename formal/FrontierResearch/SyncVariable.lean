import FrontierResearch.SyncSub

/-! A term reducing to a free variable commutes with simultaneous substitution after sufficiently many complete developments. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (develops)
open DirectedReturn

theorem Match.iterate (p : Match 0 σ x y) (n : Nat) :
    Match 0 (fun i => stage (σ i) n) (stage x n) (stage y n) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.advance (fun _ h => (Nat.not_lt_zero _ h).elim)

theorem variableOnly (p : G.Red (var i) y) : y = var i := by
  cases p with
  | nil => rfl
  | cons e _ => cases Ray.single e

theorem Match.read {σ : Nat → Tm} (p : Match k σ (Tm.var i) y) : y = σ i := by
  cases p with
  | var => rfl
  | hide b => cases b

/-- The same round works for all substitutions, even if an applied
variable in an erased branch has become a redex. -/
theorem variableProjection (h : G.Red x (var i)) :
    ∃ n, ∀ m, n ≤ m → ∀ σ, stage (subst σ x) m = stage (σ i) m := by
  obtain ⟨n,q⟩ := Seal.eventually h
  refine ⟨n,fun m e σ => ?_⟩
  have v : stage x m = var i := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [Ray.add]
    exact variableOnly (q.trans (develops _ j))
  have c := (Match.fill x 0 σ).iterate m
  rw [v] at c
  exact c.read

/-- Arbitrary offsets. Parallel distance ignores the choice of
starting phase as well as the preperiod at either end. -/
def Near (n : Nat) (x y : Tm) := ∃ i j, Context.Span n (stage x i) (stage y j)

theorem project (h : G.Red x (var i)) (σ : Nat → Tm) :
    Near 0 (subst σ x) (σ i) := by
  obtain ⟨n,p⟩ := variableProjection h
  exact ⟨n,n,by rw [p _ (Nat.le_refl n)]; exact .nil _⟩

end FrontierResearch.Sync
