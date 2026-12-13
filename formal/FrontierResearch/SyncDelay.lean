import FrontierResearch.SyncRange

/-! The identity chain is harmless in isolation. Supplying one more argument can change the final fixed point by an arbitrary distance. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (chain shrink develops)
open Clock (I)
open Context (Span)

def appendI (x : Tm) : Nat → Tm
  | 0 => x
  | n+1 => appendI x n ⬝ I

theorem openChain (n) : star (appendI (var 0) n) = appendI (var 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [appendI,other,ih]
    · rfl
    · intro b
      cases n <;> intro h <;> cases h

theorem fillChain (n) : beta (appendI (var 0) n) I = chain n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change beta (appendI (var 0) n) I ⬝ I = chain n ⬝ I
    rw [ih]

theorem gateRound (n) : stage gate (n+1) = lam (gate ⬝ appendI (var 0) (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (stage gate (n+1)) = _
    rw [ih]
    change lam (gate ⬝ (star (appendI (var 0) (n+1)) ⬝ I)) = _
    rw [openChain]
    rfl

theorem gateEnd (n) : star (stage gate (n+1) ⬝ I) = point (n+1) := by
  rw [gateRound]
  change gate ⬝ (beta (star (appendI (var 0) (n+1))) I ⬝ I) = _
  rw [openChain,fillChain]
  rfl

theorem front (n : Nat) (a : Tm) :
    stage (chain n ⬝ a) (n+1) = stage a (n+1) ∧
    stage (chain n ⬝ a ⬝ I) (n+1) = stage a (n+1) ⬝ I := by
  induction n generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have p : star (chain (n+1) ⬝ a) = chain n ⬝ star a := by
      change star (chain (n+1)) ⬝ star a = _
      rw [shrink]
    rw [Nat.add_comm (n+1) 1,Ray.add,Ray.add a,Ray.add (_ ⬝ _ ⬝ I)]
    change stage (star (chain (n+1) ⬝ a)) _ = stage (star a) _ ∧
      stage (star (chain (n+1) ⬝ a) ⬝ I) _ = stage (star a) _ ⬝ I
    rw [p]
    exact ih _

theorem caughtUp (n) : stage (chain n ⬝ gate ⬝ I) (n+2) = point (n+1) := by
  change star (stage _ (n+1)) = _
  rw [(front _ _).2,gateEnd]

end FrontierResearch.Sync
