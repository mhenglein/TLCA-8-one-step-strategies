import FrontierResearch.PhaseExamples
import FrontierResearch.EndProgram

/-! The fixed points of C029 exhaust the periodic part of their
class. It suffices to check parallel successors, including the
transient ones at the boundary of the ray. -/
namespace FrontierResearch.Ends.Chain
open Beta Tm Strategy Cofinal Protect Block
open Tail (G)
open Ray (stage chain shrink)
open Clock (I)
local infixl:70 " ⬝ " => Tm.app
variable {x y t : Tm} {n j : Nat}

def seed := Block.part ⬝ Block.part
def delay := lam (gate ⬝ (var 0 ⬝ I))
def middle (n : Nat) := seed ⬝ chain (n+2)

theorem identity (e : Par I t) : t = I := by
  unfold I at *
  repeat' first | rfl | cases ‹Par _ _›

theorem argument (e : Par (chain (n+1)) t) : t = chain (n+1) ∨ t = chain n := by
  induction n generalizing t with
  | zero =>
    change Par (I ⬝ I) t at e
    unfold I at e
    repeat' first | exact .inl rfl | exact .inr rfl | cases ‹Par _ _›
  | succ n ih =>
    change Par (chain (n+1) ⬝ I) t at e
    cases e with
    | app a b =>
      rw [identity b]
      rcases ih a with rfl|rfl
      · exact .inl rfl
      exact .inr rfl

theorem body (e : Par (seed ⬝ (var 0 ⬝ I)) t) :
    t = seed ⬝ (var 0 ⬝ I) ∨ t = gate ⬝ (var 0 ⬝ I) := by
  unfold seed Block.part I at e
  repeat' first | exact .inl rfl | exact .inr rfl | cases ‹Par _ _›

theorem delayTransient (j : Nat) : ¬ Periodic (delay ⬝ chain j) := by
  cases j with
  | zero => exact Phase.transient (y := point 1) rfl (fixed 1) (by decide)
  | succ j =>
    have h : star (delay ⬝ chain (j+1)) = point (j+1) := by
      change gate ⬝ (star (chain (j+1)) ⬝ I ⬝ I) = _
      rw [shrink]
      rfl
    exact Phase.transient h (fixed _) (by intro eq; cases eq)

theorem seedTransient (j : Nat) : ¬ Periodic (seed ⬝ chain (j+1)) := by
  have h : star (seed ⬝ chain (j+1)) = gate ⬝ chain j := by
    change gate ⬝ star (chain (j+1)) = _
    rw [shrink]
  intro a
  have p : Periodic (gate ⬝ chain j) := by
    rw [← h]
    obtain ⟨k,g⟩ := a
    exact ⟨k,Phase.shift g 1⟩
  cases j with
  | zero => exact Phase.transient (y := point 0) rfl (fixed 0) (by decide) p
  | succ j => exact Phase.transient h (fixed j) (by intro eq; cases eq) a

theorem neighbor (d : Periodic t) (e : Par (point n) t) :
    ∃ j, t = point j ∧ n ≤ j+1 ∧ j ≤ n+1 := by
  change Par (lam (seed ⬝ (var 0 ⬝ I)) ⬝ chain (n+1)) t at e
  cases e with
  | app a b =>
    cases a with
    | lam r =>
      rcases body r with rfl|rfl
      · rcases argument b with rfl|rfl
        · exact ⟨n,rfl,by omega,by omega⟩
        cases n with
        | zero => exact (Phase.transient (y := point 0) rfl (fixed 0) (by decide) d).elim
        | succ j => exact ⟨j,rfl,by omega,by omega⟩
      rcases argument b with rfl|rfl <;> exact (delayTransient _ d).elim
  | beta a b =>
    rcases body a with rfl|rfl
    · rcases argument b with rfl|rfl <;> exact (seedTransient _ d).elim
    rcases argument b with rfl|rfl
    · exact ⟨n+1,rfl,by omega,by omega⟩
    exact ⟨n,rfl,by omega,by omega⟩

theorem classify (e : Same G (point 0) t) (d : Periodic t) : ∃ n, t = point n := by
  have p := Phase.exactPath (x := point 0) ⟨0,fixed _⟩ d e
  apply p.snocInd (motive := fun v => ∃ n, v = point n) ⟨0,rfl⟩
  rintro u v _ ⟨n,rfl⟩ h
  obtain ⟨j,f,_⟩ := neighbor h.2.1 h.2.2
  exact ⟨_,f⟩

end FrontierResearch.Ends.Chain
