import FrontierResearch.ContextCover

/-! When reducing a filled term to a small head position, one must either inspect the hole or lose it altogether. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

/-- The weak head of a term is the free variable k. -/
def Tip (k : Nat) : Tm → Prop
  | var i => i = k
  | lam _ => False
  | app f _ => Tip k f

def Exposes (k : Nat) (x : Tm) := ∃ y, Path Head x y ∧ Tip k y

theorem Tip.fresh (e : Tip k x) : ¬ ClosedAt k x := by
  induction x with
  | var i => rw [Tip] at e; subst i; exact Nat.lt_irrefl _
  | lam => exact False.elim e
  | app _ _ ih _ => intro h; exact ih e h.1

theorem innerTip (e : Inner x y) (h : Tip k y) : Tip k x := by
  induction e with
  | right => exact h
  | lam => exact False.elim h
  | left _ ih => exact ih h

theorem Exposes.pull (e : Exposes k y) (r : G.Red x y) : Exposes k x := by
  obtain ⟨z,w,h⟩ := e
  obtain ⟨a,b,i⟩ := standard (r.trans (headRed w))
  refine ⟨a,b,?_⟩
  clear w r b
  induction i with
  | nil => exact h
  | cons s _ ih => exact innerTip s (ih h)

theorem Cover.forward (p : Cover n k x y) (e : Head x z) :
    ∃ w, Head y w ∧ Cover n k z w := by
  induction e generalizing y with
  | root =>
    cases p with
    | app h a =>
      cases h with
      | lam b => exact ⟨_,.root _ _,b.beta a⟩
  | left _ ih =>
    cases p with
    | app h a =>
      obtain ⟨_,s,q⟩ := ih h
      exact ⟨_,.left s,.app q a⟩

theorem Cover.walk (p : Cover n k x y) (r : Walk m x z) :
    ∃ w, Walk m y w ∧ Cover n k z w := by
  induction r generalizing y with
  | nil => exact ⟨_,.nil _,p⟩
  | cons s _ ih =>
    obtain ⟨_,e,h⟩ := p.forward s
    obtain ⟨_,w,q⟩ := ih h
    exact ⟨_,.cons e w,q⟩

theorem Cover.reflect (p : Cover n k x y) (e : Head y z) :
    Tip k x ∨ ∃ w, Head x w ∧ Cover n k w z := by
  induction e generalizing x with
  | root =>
    cases p with
    | slot => exact .inl rfl
    | app h a =>
      cases h with
      | slot => exact .inl rfl
      | lam b => exact .inr ⟨_,.root _ _,b.beta a⟩
  | left _ ih =>
    cases p with
    | slot => exact .inl rfl
    | app h a =>
      rcases ih h with j|⟨_,s,q⟩
      · exact .inl j
      exact .inr ⟨_,.left s,.app q a⟩

theorem Cover.observe (p : Cover n k x y) (e : Path Head y z) (a : size z < n) :
    Exposes k x ∨ ∃ t, Path Head x t ∧ ClosedAt k t := by
  induction e generalizing x with
  | nil => exact .inr ⟨_,.nil _,p.short a⟩
  | cons s _ ih =>
    rcases p.reflect s with j|⟨w,r,q⟩
    · exact .inl ⟨_,.nil _,j⟩
    rcases ih q a with ⟨v,t,u⟩|⟨v,t,u⟩
    · exact .inl ⟨_,.cons r t,u⟩
    exact .inr ⟨_,.cons r t,u⟩

end FrontierResearch.Context
