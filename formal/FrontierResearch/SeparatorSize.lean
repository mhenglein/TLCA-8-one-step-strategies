import FrontierResearch.ContextSize

/-! A strict increase is possible only when the bound variable has
several occurrences. Indices of surrounding binders cost one node. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
variable {x y : Tm}

def uses (k : Nat) : Tm → Nat
  | var i => if i = k then 1 else 0
  | lam u => uses (k+1) u
  | app u v => uses k u + uses k v

theorem substituted (x : Tm) (k m : Nat) (σ : Nat → Tm)
    (h : ∀ i, size (σ i) = 1 + (if i = k then m else 0)) :
    size (subst σ x) = size x + uses k x * m := by
  induction x generalizing k σ with
  | var i =>
    rw [subst,h,uses,size]
    split <;> simp
  | app f a l r =>
    rw [subst,size,l k σ h,r k σ h,size,uses,Nat.add_mul]
    omega
  | lam b ih =>
    have h' (i) : size (up σ i) = 1 + (if i = k+1 then m else 0) := by
      cases i with
      | zero => simp [up,size]
      | succ i => simp [up,shift_eq,Context.sizeRen,h]
    rw [subst,size,ih _ _ h',size,uses]
    omega

theorem rootSize (b a : Tm) :
    size (beta b a) = size b + uses 0 b * (size a - 1) := by
  apply substituted
  intro i
  cases i with
  | zero => simp [betaSub]; have := Context.positive a; omega
  | succ i => simp [betaSub,size]

/-- The redex is exhibited at its position, including under binders. -/
inductive Copies : Tm → Tm → Prop where
  | root (b a : Tm) : 2 ≤ uses 0 b → 2 ≤ size a →
      Copies (app (lam b) a) (beta b a)
  | left {x y a : Tm} : Copies x y → Copies (app x a) (app y a)
  | right {x y a : Tm} : Copies x y → Copies (app a x) (app a y)
  | body {x y : Tm} : Copies x y → Copies (lam x) (lam y)

theorem grows (e : Step x y) (h : size x < size y) : Copies x y := by
  induction e with
  | root b a =>
    rw [rootSize,size,size] at h
    constructor
    · apply Nat.le_of_not_gt
      intro k
      have := Nat.mul_le_mul_right (size a - 1) (show uses 0 b ≤ 1 by omega)
      rw [Nat.one_mul] at this
      omega
    · apply Nat.le_of_not_gt
      intro k
      rw [show size a - 1 = 0 by omega, Nat.mul_zero] at h
      omega
  | appLeft _ ih => rw [size,size] at h; exact .left (ih (by omega))
  | appRight _ ih => rw [size,size] at h; exact .right (ih (by omega))
  | lam _ ih => rw [size,size] at h; exact .body (ih (by omega))

end FrontierResearch.Separator
