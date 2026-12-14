import FrontierResearch.TransientLiteral

/-! Test a literal marker that survives, an accidental one and an open root redex. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Names (root)
local infixl:70 " ⬝ " => Tm.app

theorem permanent : Period (tag 0) 0 ∧ ¬ Vacant (tag 0) 0 (tag 0) := by
  refine ⟨(inert 0).1.fixed,fun h => ?_⟩
  obtain ⟨v,p,c⟩ := h (var 0) rfl
  cases p with
  | nil => exact Nat.lt_irrefl _ c
  | cons e _ => cases Ray.single e

theorem first (p : Period x r) (h : Vacant x k (tag 0)) : pick x k r = 0 :=
  Nat.eq_zero_of_not_pos fun q => (prior p k (size x)).2 _ q h

theorem contrast : pick V 0 0 = 0 ∧ pick (tag 0) 0 0 ≠ 0 := by
  refine ⟨first generated.1 generated.2.1,fun e => ?_⟩
  have b := chosen permanent.1 (inert 0).1.closed
  rw [e] at b
  exact permanent.2 b

def duplicate := lam (lam (var 1 ⬝ var 1 ⬝ var 2))
def sample := lam (shift 1 (duplicate ⬝ duplicate) ⬝ var 1) ⬝ var 0

theorem openRoot :
    Period sample 0 ∧ need sample = 1 ∧ root sample = true ∧ ¬ Closed sample ∧
    close 0 1 sample = fill 0 (tag 0) sample ∧ Closed (close 0 1 sample) ∧
    root (close 0 1 sample) = true ∧ Period (close 0 1 sample) 0 := by
  have p : Period sample 0 := rfl
  have c : ClosedAt 1 sample := (least _ _).mpr (by decide)
  have t : Vacant sample 1 (tag 0) := by
    intro w e
    cases literal (inert 0).1 e (by decide)
    exact ⟨_,.nil _,c⟩
  refine ⟨p,by decide,rfl,fun h => ?_,?_,scope c _,rootClose _ _ _,periodClose p _⟩
  · exact Nat.not_succ_le_zero 0 ((least _ _).mp h)
  rw [close,step,first p t]; rfl

end FrontierResearch.Transient
