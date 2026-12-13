import FrontierResearch.SyncPattern

/-! A single complete development respects the test if the substitution fixes its bound variables. No condition is imposed on its free images. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

variable {σ τ ρ ξ : Nat → Tm}

theorem Match.sub (p : Match k σ x y)
    (h : ∀ i, k ≤ i → ∃ j, m ≤ j ∧ ρ i = Tm.var j)
    (g : ∀ i, Match m τ (ρ i) (subst ξ (σ i))) :
    Match m τ (subst ρ x) (subst ξ y) := by
  induction p generalizing m τ ρ ξ with
  | var => exact g _
  | app _ _ ih jh => exact .app (ih h g) (jh h g)
  | hide b => exact .hide (b.change h)
  | lam _ ih =>
    refine .lam (ih (ρ := up ρ) (ξ := up ξ) ?_ ?_)
    · intro i e
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨j,q,z⟩ := h i (Nat.le_of_succ_le_succ e)
        exact ⟨j+1,Nat.succ_le_succ q,by rw [up,z,shift_eq]; rfl⟩
    · intro i
      cases i with
      | zero => exact .var
      | succ i =>
        have f := (g i).lift
        rw [up,up,shift_eq,shift_eq,sr]
        rw [shift_eq (subst _ _),rs] at f
        simpa only [up,shift_eq] using f

theorem Match.contract (p : Match (k+1) (up σ) x y) (q : Match k σ a b) :
    Match k σ (beta x a) (beta y b) := by
  refine p.sub (ρ := betaSub a) (ξ := betaSub b) ?_ ?_
  · intro i h
    cases i with
    | zero => omega
    | succ i => exact ⟨i,Nat.le_of_succ_le_succ h,rfl⟩
  · intro i
    cases i with
    | zero => exact q
    | succ => rw [up,shift_eq,sr]; change Match _ _ _ (subst Tm.var _); rw [sid]; exact .var

def Fixes (k : Nat) (σ : Nat → Tm) := ∀ i, i < k → σ i = var i

theorem Fixes.upward (h : Fixes k σ) : Fixes (k+1) (up σ) := by
  intro i h'
  cases i with
  | zero => rfl
  | succ => rw [up,h _ (Nat.lt_of_succ_lt_succ h'),shift_eq]; rfl

def tick (σ : Nat → Tm) := fun i => star (σ i)

theorem tickUp (σ) : tick (up σ) = up (tick σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ => simp only [tick,up,shift_eq,Rotor.starRen]

theorem Match.apply (p : Match k σ f g)
    (h : Fixes k σ) (q : Match k (tick σ) (star f) (star g))
    (r : Match k (tick σ) (star a) (star b)) :
    Match k (tick σ) (star (f ⬝ a)) (star (g ⬝ b)) := by
  cases p with
  | var =>
    rename_i i
    by_cases c : k ≤ i
    · exact .hide (.first c)
    · rw [h i (by omega)] at q ⊢
      exact .app q r
  | lam e =>
    rw [star,star]
    cases q with
    | lam s => exact s.contract r
    | hide s => cases s
  | app => exact .app q r
  | hide e =>
    rw [other e.notLam]
    exact .hide (.next e.starred)

theorem Match.advance (p : Match k σ x y) (h : Fixes k σ) :
    Match k (tick σ) (star x) (star y) := by
  induction p with
  | var => exact .var
  | app e _ ih jh => exact e.apply h (ih h) (jh h)
  | lam _ ih =>
    have q := ih h.upward
    rw [tickUp] at q
    exact .lam q
  | hide e => exact .hide e.starred

end FrontierResearch.Sync
