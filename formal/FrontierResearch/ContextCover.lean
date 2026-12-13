import FrontierResearch.ContextSize

/-! A free index records a hole. Substitution may change the terms filling different copies, but cannot shrink them below the original size. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

/-- Each occurrence of free variable k stands for a term of size at least n.
The terms need not be equal, even at the same binder depth. -/
inductive Cover (n : Nat) : Nat → Tm → Tm → Prop where
  | small {i k : Nat} : i < k → Cover n k (var i) (var i)
  | slot {k : Nat} {x : Tm} : n ≤ size x → Cover n k (var k) x
  | lam {k : Nat} {x y : Tm} : Cover n (k+1) x y → Cover n k (.lam x) (.lam y)
  | app {k : Nat} {f g a b : Tm} : Cover n k f g → Cover n k a b → Cover n k (.app f a) (.app g b)

theorem Cover.refl (c : ClosedAt k x) : Cover n k x x := by
  induction x generalizing k with
  | var => exact .small c
  | app _ _ ih jh => exact .app (ih c.1) (jh c.2)
  | lam _ ih => exact .lam (ih c)

theorem Cover.plain (h : Cover n k x y) (c : ClosedAt k x) : y = x := by
  induction h with
  | small => rfl
  | slot => exact (Nat.lt_irrefl _ c).elim
  | lam _ ih => rw [ih c]
  | app _ _ ih jh => rw [ih c.1,jh c.2]

theorem Cover.short (h : Cover n k x y) (b : size y < n) : ClosedAt k x := by
  induction h with
  | small e => exact e
  | slot e => omega
  | lam _ ih => rw [size] at b; exact ih (by omega)
  | app _ _ ih jh => rw [size] at b; exact ⟨ih (by omega),jh (by omega)⟩

theorem Cover.rename (h : Cover n k x y) (r : Nat → Nat)
    (p : ∀ i, i < k → r i < r k) : Cover n (r k) (ren r x) (ren r y) := by
  induction h generalizing r with
  | small e => exact .small (p _ e)
  | slot e => exact .slot (by rw [sizeRen]; exact e)
  | app _ _ ih jh => exact .app (ih r p) (jh r p)
  | lam _ ih =>
    refine .lam (ih (under r) ?_)
    intro i b
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ => exact Nat.succ_lt_succ (p _ (Nat.lt_of_succ_lt_succ b))

theorem Cover.sub (h : Cover n k x y) {σ τ : Nat → Tm}
    (p : ∀ i, i < k → Cover n m (σ i) (τ i)) (w : σ k = var m) :
    Cover n m (subst σ x) (subst τ y) := by
  induction h generalizing σ τ m with
  | small e => exact p _ e
  | slot e => rw [subst,w]; exact .slot (Nat.le_trans e (grows _ _))
  | app _ _ ih jh => exact .app (ih p w) (jh p w)
  | lam _ ih =>
    refine .lam (ih (σ := up σ) (τ := up τ) ?_ ?_)
    · intro i b
      cases i with
      | zero => exact .small (Nat.zero_lt_succ _)
      | succ i =>
        rw [up,up,shift_eq,shift_eq]
        exact (p i (Nat.lt_of_succ_lt_succ b)).rename Nat.succ fun _ => Nat.succ_lt_succ
    · rw [up,w,shift_eq]; rfl

theorem Cover.beta (c : Cover n (k+1) x y) (d : Cover n k a b) :
    Cover n k (Tm.beta x a) (Tm.beta y b) := by
  refine c.sub (σ := betaSub a) (τ := betaSub b) ?_ rfl
  intro i e
  cases i with
  | zero => exact d
  | succ => exact .small (Nat.lt_of_succ_lt_succ e)

end FrontierResearch.Context
