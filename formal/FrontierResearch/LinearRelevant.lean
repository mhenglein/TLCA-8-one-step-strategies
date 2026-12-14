import FrontierResearch.LinearSuffix

/-! In the lambda-I fragment every binder is used. This persists at every reduct. -/
namespace FrontierResearch.Linear
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size Closed ClosedAt)
open Context (High)
open Forced (Normal Sole E K layers)
open Delay (anyScope constSub)
open Separator (Way Large Common)
local infixl:70 " ⬝ " => Tm.app
variable {x y z a b : Tm} {r i k : Nat}

open Separator (uses Erase)

def Relevant : Tm → Prop
  | var _ => True
  | app f a => Relevant f ∧ Relevant a
  | lam u => 0 < uses 0 u ∧ Relevant u

theorem renamed (h : 0 < uses k x) (f : Nat → Nat) : 0 < uses (f k) (ren f x) := by
  induction x generalizing k f with
  | var i =>
    by_cases p : i = k
    · simp [ren,uses,p]
    simp [uses,p] at h
  | lam b ih => exact ih h (under f)
  | app b a ih jh =>
    rw [uses] at h
    rw [ren,uses]
    by_cases d : 0 < uses k b
    · have := ih d f; omega
    have := jh (by omega : 0 < uses k a) f
    omega

theorem absent (f : Nat → Nat) (p : ∀ j, f j ≠ k) : uses k (ren f x) = 0 := by
  induction x generalizing k f with
  | var j => simp [ren,uses,p j]
  | app f a ih jh => rw [ren,uses,ih _ p,jh _ p]
  | lam b ih =>
    rw [ren,uses]
    exact ih _ (by intro j; cases j <;> simp [under,p])

theorem inSub {σ : Nat → Tm} (h : 0 < uses k x) (g : 0 < uses i (σ k)) :
    0 < uses i (subst σ x) := by
  induction x generalizing i k σ with
  | var j =>
    by_cases p : j = k
    · subst j; exact g
    simp [uses,p] at h
  | lam b ih =>
    rw [subst,uses]
    apply ih (k := k+1) h
    rw [up,shift_eq]
    exact renamed g Nat.succ
  | app b a ih jh =>
    rw [uses] at h
    rw [subst,uses]
    by_cases d : 0 < uses k b
    · have := ih d g; omega
    have := jh (by omega : 0 < uses k a) g
    omega

theorem Relevant.renaming (p : Relevant x) (f) : Relevant (ren f x) := by
  induction x generalizing f with
  | var => trivial
  | lam b ih => exact ⟨renamed p.1 (under f),ih p.2 _⟩
  | app _ _ ih jh => exact ⟨ih p.1 f,jh p.2 f⟩

theorem Relevant.sub {σ : Nat → Tm} (p : Relevant x) (h : ∀ j, Relevant (σ j)) :
    Relevant (subst σ x) := by
  induction x generalizing σ with
  | var j => exact h j
  | app b a ih jh => exact ⟨ih p.1 h,jh p.2 h⟩
  | lam b ih =>
    refine ⟨inSub (k := 0) p.1 (by change 0 < uses 0 (var 0); decide),ih p.2 ?_⟩
    intro j
    cases j with
    | zero => trivial
    | succ j => rw [up,shift_eq]; exact (h j).renaming _

theorem remains (p : Relevant x) (s : Step x y) (h : 0 < uses k x) : 0 < uses k y := by
  induction s generalizing k with
  | root b a =>
    rw [uses,uses] at h
    by_cases m : 0 < uses (k+1) b
    · exact inSub (σ := betaSub a) m (by simp [betaSub,uses])
    exact inSub (σ := betaSub a) (k := 0) p.1.1 (by change 0 < uses k a; omega)
  | lam _ ih => exact ih p.2 (k := k+1) h
  | @appLeft f _ _ _ ih =>
    rw [uses] at h
    rw [uses]
    by_cases d : 0 < uses k f
    · have := ih p.1 d; omega
    omega
  | @appRight f a _ _ ih =>
    rw [uses] at h
    rw [uses]
    by_cases d : 0 < uses k a
    · have := ih p.2 d; omega
    omega

theorem Relevant.step (p : Relevant x) (s : Step x y) : Relevant y := by
  induction s with
  | root b a =>
    apply Relevant.sub (σ := betaSub a) p.1.2
    intro i
    cases i with
    | zero => exact p.2
    | succ => trivial
  | lam e ih => exact ⟨remains p.2 e p.1,ih p.2⟩
  | appLeft _ ih => exact ⟨ih p.1,p.2⟩
  | appRight _ ih => exact ⟨p.1,ih p.2⟩

theorem Relevant.noErase (p : Relevant x) (e : Erase x y) : False := by
  induction e with
  | root t w =>
    have h := p.1.1
    exact (Nat.ne_of_gt h) (absent Nat.succ (by simp))
  | left _ ih => exact ih p.1
  | right _ ih | body _ ih => exact ih p.2

end FrontierResearch.Linear
