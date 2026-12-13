import FrontierResearch.ContextExpose

/-! Linear residuals of a marked hole under substitutions. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {F J : Tm → Tm}

/-- Exactly one hole. The substitution at the hole records what has
happened to its enclosing binders. The variable k in the test term
stands for the entire substituted term. -/
inductive One : Nat → Tm → (Tm → Tm) → Prop where
  | slot (k : Nat) (σ : Nat → Tm) : One k (var k) (subst σ)
  | lam {k : Nat} {x : Tm} {F : Tm → Tm} :
      One (k+1) x F → One k (lam x) (fun u => lam (F u))
  | left {k : Nat} {x y : Tm} {F : Tm → Tm} :
      One k x F → ClosedAt k y → One k (x ⬝ y) (fun u => F u ⬝ y)
  | right {k : Nat} {x y : Tm} {F : Tm → Tm} :
      ClosedAt k x → One k y F → One k (x ⬝ y) (fun u => x ⬝ F u)

theorem One.start (k) : One k (var k) id := by
  rw [show (id : Tm → Tm) = subst var from funext fun t => (sid t).symm]
  exact .slot _ _

theorem One.ge (h : One k x F) (v) : size v ≤ size (F v) := by
  induction h with
  | slot => exact grows _ _
  | lam _ ih => exact Nat.le.step ih
  | left _ _ ih => simp only [size]; omega
  | right _ _ ih => simp only [size]; omega

theorem One.step (h : One k x F) (e : Step u v) : Step (F u) (F v) := by
  induction h with
  | slot => exact Seal.send _ e
  | lam _ ih => exact .lam ih
  | left _ _ ih => exact .appLeft ih
  | right _ _ ih => exact .appRight ih

theorem One.cover (h : One k x F) (g : n ≤ size v) : Cover n k x (F v) := by
  induction h with
  | slot => exact .slot (Nat.le_trans g (grows _ _))
  | lam _ ih => exact .lam ih
  | left _ c ih => exact .app ih (.refl c)
  | right c _ ih => exact .app (.refl c) ih

theorem scopeRen (r : Nat → Nat) (h : ClosedAt k x)
    (p : ∀ i, i < k → r i < m) : ClosedAt m (ren r x) := by
  induction x generalizing r k m with
  | var => exact p _ h
  | app _ _ ih jh => exact ⟨ih _ h.1 p,jh _ h.2 p⟩
  | lam _ ih =>
    apply ih (under r) (k := k+1) (m := m+1) h
    intro i b
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ => exact Nat.succ_lt_succ (p _ (Nat.lt_of_succ_lt_succ b))

theorem scopedUp {σ} (p : ∀ i, i < k → ClosedAt m (σ i)) :
    ∀ i, i < k+1 → ClosedAt (m+1) (up σ i) := by
  intro i a
  cases i with
  | zero => exact Nat.zero_lt_succ _
  | succ i =>
    rw [up,shift_eq]
    exact scopeRen _ (p _ (Nat.lt_of_succ_lt_succ a)) fun _ => Nat.succ_lt_succ

theorem scopeSub {σ} (h : ClosedAt k x) (p : ∀ i, i < k → ClosedAt m (σ i)) :
    ClosedAt m (subst σ x) := by
  induction x generalizing σ k m with
  | var => exact p _ h
  | app _ _ ih jh => exact ⟨ih h.1 p,jh h.2 p⟩
  | lam _ ih => exact ih (k := k+1) (m := m+1) h (scopedUp p)

theorem One.sub (h : One k x F) {σ : Nat → Tm}
    (p : ∀ i, i < k → ClosedAt m (σ i)) (w : σ k = var m) :
    One m (subst σ x) (fun v => subst σ (F v)) := by
  induction h generalizing σ m with
  | slot => simp only [subst,w,ss]; exact .slot _ _
  | left _ c ih => exact .left (ih p w) (scopeSub c p)
  | right c _ ih => exact .right (scopeSub c p) (ih p w)
  | lam _ ih =>
    exact .lam (ih (scopedUp p) (by rw [up,w,shift_eq]; rfl))

theorem One.shift (h : One k x F) :
    One (k+1) (Tm.shift 1 x) (fun v => Tm.shift 1 (F v)) := by
  have g (u : Tm) : Tm.shift 1 u = subst (fun i => var (i+1)) u := by
    rw [shift_eq,← sid u,rs,sid]
    rfl
  simp only [g]
  exact h.sub (fun _ e => Nat.succ_lt_succ e) rfl

end FrontierResearch.Context
