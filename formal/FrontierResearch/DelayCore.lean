import FrontierResearch.SyncControls

/-! Two applications of a closed term R. Head reduction accumulates an identity while complete development also contracts one under the binder. -/
namespace FrontierResearch.Delay
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Clock (I)
open Diagonal (Closed ClosedAt size substClosed)
open Ray (stage chain shrink count)
open Root (Member)
open DirectedReturn
variable {l : List Tm}

def E (u : Tm) := lam (var 0 ⬝ u)
def R := lam (lam (E (var 1 ⬝ (var 2 ⬝ I) ⬝ var 1)))
def B (n : Nat) := R ⬝ chain n ⬝ R
def C (n : Nat) := lam (E (var 1 ⬝ chain (n+1) ⬝ var 1)) ⬝ R

def layers : Nat → Tm → Tm
  | 0, u => u
  | n+1, u => E (layers n u)

theorem closedChain (n) : Closed (chain n) := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih => exact ⟨ih,Nat.zero_lt_succ _⟩

theorem anyScope (p : Closed x) (n : Nat) : ClosedAt n x :=
  (Proper.least _ _).mpr (Nat.le_trans ((Proper.least _ _).mp p) (Nat.zero_le _))

theorem constSub (p : Closed x) (σ) : subst σ x = x :=
  substClosed p σ fun i b => (Nat.not_lt_zero i b).elim

theorem closedR : Closed R := by simp [Closed,ClosedAt,R,E,I]

theorem closedB (i) : Closed (B i) := ⟨⟨closedR,closedChain _⟩,closedR⟩

theorem closedC (i) : Closed (C i) :=
  ⟨⟨Nat.zero_lt_succ _,⟨⟨Nat.lt_succ_self _,anyScope (closedChain _) _⟩,Nat.lt_succ_self _⟩⟩,closedR⟩

theorem closedE (p : Closed x) : Closed (E x) := ⟨Nat.zero_lt_succ _,anyScope p _⟩

theorem closedLayers (p : Closed x) (n) : Closed (layers n x) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact closedE ih

theorem swap (p : Closed x) (y) : Head (E x ⬝ y) (y ⬝ x) := by
  have h : Head (E x ⬝ y) (y ⬝ subst (betaSub y) x) := .root _ _
  rwa [constSub p] at h

theorem headB (i) : Head (B i) (C i) := by
  have h : Head (B i) (lam (E (var 1 ⬝
      (shift 1 (shift 1 (chain i)) ⬝ I) ⬝ var 1)) ⬝ R) := .left (.root _ _)
  rwa [Numerals.shift_closed (closedChain _),Numerals.shift_closed (closedChain _)] at h

theorem headC (i) : Head (C i) (E (B (i+1))) := by
  have h : Head (C i) (E (shift 1 R ⬝
      subst (up (betaSub R)) (chain (i+1)) ⬝ shift 1 R)) := .root _ _
  rwa [Numerals.shift_closed closedR,constSub (closedChain _)] at h

theorem starB (i) : star (B (i+1)) = C i := by
  change lam (E (var 1 ⬝ (shift 1 (shift 1 (star (chain (i+1)))) ⬝ I) ⬝ var 1)) ⬝ R = _
  rw [shrink,Numerals.shift_closed (closedChain _),Numerals.shift_closed (closedChain _)]
  rfl

theorem starC (i) : star (C i) = E (B i) := by
  change E (R ⬝ subst (up (betaSub R)) (star (chain (i+1))) ⬝ R) = _
  rw [shrink,constSub (closedChain _)]
  rfl

end FrontierResearch.Delay
