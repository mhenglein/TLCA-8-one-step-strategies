import FrontierResearch.CountExamples

/-! Exact one-step product for the example from Section 14. Height
zero has function W W. Height one has function L. Every positive
height can fall by one at the root. Contracting W W adds one layer. -/
namespace FrontierResearch.Detour
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Count (W L)
open Diagonal (size)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {n m : Nat} {a b t u v : Tm} {l : List Tm}

def layer : Nat → Tm
  | 0 => W ⬝ W
  | i+1 => lam (layer i ⬝ var 0)

theorem closed (n) : Diagonal.Closed (layer n) := by
  induction n with
  | zero => exact (Proper.least _ _).mpr (by decide)
  | succ i ih => exact ⟨Diagonal.weaken ih,Nat.zero_lt_succ _⟩

theorem applyLayer (n a) : beta (layer n ⬝ var 0) a = layer n ⬝ a := by
  unfold beta
  rw [subst,Diagonal.substClosed (closed n) _ (by intros; omega)]
  rfl

theorem taller (n) : Step (layer n) (layer (n+1)) := by
  induction n with
  | zero => exact .root _ _
  | succ i ih => exact .lam (.appLeft ih)

theorem lower (n a) : Step (layer (n+1) ⬝ a) (layer n ⬝ a) := by
  rw [← applyLayer n a]
  exact .root _ _

theorem height (n) : size (layer n) = size (layer 0) + 3*n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [layer,size,ih]
    omega

theorem unique (h : layer n ⬝ a = layer m ⬝ b) : n = m ∧ a = b := by
  obtain ⟨e,rfl⟩ := Tm.app.inj h
  have g := congrArg size e
  rw [height n,height m] at g
  exact ⟨by omega,rfl⟩

theorem step : Step (layer n ⬝ a) t ↔
    t = layer (n+1) ⬝ a ∨ (∃ j, n = j+1 ∧ t = layer j ⬝ a) ∨
    ∃ b, Step a b ∧ t = layer n ⬝ b := by
  constructor
  · intro s
    induction n generalizing t a with
    | zero =>
      cases s with
      | appRight e => exact .inr (.inr ⟨_,e,rfl⟩)
      | appLeft e =>
        have h : steps (layer 0) = [layer 1] := by decide
        exact .inl (congrArg (· ⬝ a) (List.mem_singleton.mp (h ▸ (mem_steps_iff_step _ _).mpr e)))
    | succ n ih =>
      cases s with
      | appRight e => exact .inr (.inr ⟨_,e,rfl⟩)
      | root => exact .inr (.inl ⟨_,rfl,applyLayer n a⟩)
      | appLeft e =>
        cases e with
        | lam r =>
          rcases ih r with rfl|⟨j,rfl,rfl⟩|⟨b,d,_⟩
          · exact .inl rfl
          · exact .inr (.inl ⟨_,rfl,rfl⟩)
          · cases d
  rintro (rfl|⟨j,rfl,rfl⟩|⟨b,e,rfl⟩)
  · exact .appLeft (taller _)
  · exact lower _ _
  · exact .appRight e

end FrontierResearch.Detour
