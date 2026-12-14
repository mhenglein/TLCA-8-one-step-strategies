import FrontierResearch.SeparatorCriterion

/-! A single contraction that loses more than three nodes must
discard its entire argument. Use a lifted term to express erasure
even below open binders. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size)
open Tail (G)
variable {x y z u v a b s t : Tm}
local infixl:70 " ⬝ " => Tm.app

def hide (x w : Tm) := lam (ren Nat.succ x) ⬝ w

inductive Erase : Tm → Tm → Prop where
  | root (x w : Tm) : Erase (hide x w) x
  | left {x y a : Tm} : Erase x y → Erase (x ⬝ a) (y ⬝ a)
  | right {x y a : Tm} : Erase x y → Erase (a ⬝ x) (a ⬝ y)
  | body {x y : Tm} : Erase x y → Erase (lam x) (lam y)

theorem Erase.step (h : Erase x y) : Step x y := by
  induction h with
  | root x w =>
    have e : beta (ren Nat.succ x) w = x := by rw [beta,sr]; exact sid x
    have p := Step.root (ren Nat.succ x) w
    rwa [e] at p
  | left _ ih => exact .appLeft ih
  | right _ ih => exact .appRight ih
  | body _ ih => exact .lam ih

theorem Erase.smaller (h : Erase x y) : size y + 3 ≤ size x := by
  induction h with
  | root x w =>
    rw [hide,size,size,Context.sizeRen]
    have := Context.positive w
    omega
  | left _ ih | right _ ih | body _ ih => rw [size,size]; omega

theorem unused {k : Nat} {σ : Nat → Tm} (h : uses k x = 0)
    (e : ∀ j, j ≠ k → σ j = var j) : subst σ x = x := by
  induction x generalizing k σ with
  | var j => exact e j (fun q => by simp [uses,q] at h)
  | app f a ih jh =>
    rw [uses,Nat.add_eq_zero_iff] at h
    rw [subst,ih h.1 e,jh h.2 e]
  | lam b ih =>
    rw [uses] at h
    rw [subst,ih h]
    intro j m
    cases j with
    | zero => rfl
    | succ j =>
      rw [up,e j (fun p => m (congrArg Nat.succ p))]
      rfl

theorem steep (r : Step x y) (h : size y + 3 < size x) : Erase x y := by
  induction r with
  | root f a =>
    rw [rootSize,size,size] at h
    have e : uses 0 f = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro p
      have j := Nat.mul_le_mul_right (size a - 1) p
      rw [Nat.one_mul] at j
      omega
    have k : ren Nat.succ (beta f a) = f := by
      rw [beta,rs]
      exact unused e (by intro j i; cases j with
        | zero => exact (i rfl).elim
        | succ => rfl)
    have g := Erase.root (beta f a) a
    rwa [hide,k] at g
  | appLeft _ ih => rw [size,size] at h; exact .left (ih (by omega))
  | appRight _ ih => rw [size,size] at h; exact .right (ih (by omega))
  | lam _ ih => rw [size,size] at h; exact .body (ih (by omega))

theorem Erase.sub (h : Erase x y) (σ : Nat → Tm) : Erase (subst σ x) (subst σ y) := by
  induction h generalizing σ with
  | root x w =>
    have e : subst (up σ) (ren Nat.succ x) = ren Nat.succ (subst σ x) := by
      rw [sr,rs]
      simp only [up,shift_eq]
    rw [hide,subst,subst,e]
    exact .root _ _
  | left _ ih => exact .left (ih _)
  | right _ ih => exact .right (ih _)
  | body _ ih => exact .body (ih _)

end FrontierResearch.Separator
