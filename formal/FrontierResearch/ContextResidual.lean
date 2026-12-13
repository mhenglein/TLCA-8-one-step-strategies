import FrontierResearch.ContextCopies

/-! A weak head step in the marked context either loses the hole, keeps one substituted copy or permits a path through large terms. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {F J : Tm → Tm}

def Input (k : Nat) (p : Tm) (F : Tm → Tm) :=
  (ClosedAt k p ∧ F = fun _ => p) ∨ One k p F

theorem Input.shift (h : Input k x F) :
    Input (k+1) (Tm.shift 1 x) (fun u => Tm.shift 1 (F u)) := by
  rcases h with ⟨c,rfl⟩|a
  · exact .inl ⟨by rw [shift_eq]; exact scopeRen _ c fun _ => Nat.succ_lt_succ,rfl⟩
  exact .inr a.shift

theorem Input.result (h : Input k x F) : Result k x F := by
  rcases h with ⟨c,rfl⟩|a
  · exact .none c
  exact .one a

theorem substitute {σ : Nat → Tm} {τ : Tm → Nat → Tm} (c : ClosedAt k x)
    (p : ∀ i, i < k → Input m (σ i) (fun v => τ v i)) :
    Result m (subst σ x) (fun v => subst (τ v) x) := by
  induction x generalizing σ τ k m with
  | var i => exact (p i c).result
  | app f a ih jh => exact .app (ih c.1 p) (jh c.2 p)
  | lam b ih =>
    refine .lam (ih (k := k+1) (σ := up σ) (τ := fun v => up (τ v)) c ?_)
    intro i e
    cases i with
    | zero => exact .inl ⟨Nat.zero_lt_succ _,rfl⟩
    | succ i => exact (p i (Nat.lt_of_succ_lt_succ e)).shift

theorem plug (c : ClosedAt (k+1) b) (h : One k a F) :
    Result k (beta b a) (fun v => beta b (F v)) := by
  refine substitute (σ := betaSub a) (τ := fun v => betaSub (F v)) c ?_
  intro i e
  cases i with
  | zero => exact .inr h
  | succ => exact .inl ⟨Nat.lt_of_succ_lt_succ e,rfl⟩

theorem One.beta (h : One (k+1) b F) (c : ClosedAt k a) :
    One k (Tm.beta b a) (fun v => Tm.beta (F v) a) := by
  refine h.sub (σ := betaSub a) ?_ rfl
  intro i e
  cases i with
  | zero => exact c
  | succ => exact Nat.lt_of_succ_lt_succ e

theorem One.residual (h : One k x F) (e : Head x y) :
    ∃ J, (∀ v, Head (F v) (J v)) ∧ Result k y J := by
  induction e generalizing F with
  | root b a =>
    cases h with
    | left j c =>
      cases j with
      | lam j => exact ⟨_,fun _ => .root _ _,.one (j.beta c)⟩
    | right c j => exact ⟨_,fun _ => .root _ _,plug c j⟩
  | left e ih =>
    cases h with
    | right c j =>
      exact ⟨_,fun _ => .left e,.one (.right (Seal.within c (.one (Ray.edge e.step))) j)⟩
    | left j c =>
      obtain ⟨J,w,d⟩ := ih j
      exact ⟨_,fun v => .left (w v),d.app (.none c)⟩

end FrontierResearch.Context
