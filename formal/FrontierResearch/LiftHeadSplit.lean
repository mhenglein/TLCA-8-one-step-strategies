import FrontierResearch.CountTrap

/-! Strengthen weak head factorization by keeping a parallel edge to
the specified target at every intermediate head contraction. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

def SplitTo (x y : Tm) :=
  ∃ u, Path (fun a b => Head a b ∧ Par a y) x u ∧ Inside u y

theorem SplitTo.left (p : SplitTo x y) (a' : Par a b) : SplitTo (app x a) (app y b) := by
  obtain ⟨z,r,e⟩ := p
  refine ⟨app z a,?_,.app e a'⟩
  induction r with
  | nil => exact .nil _
  | cons s _ ih => exact .cons ⟨.left s.1,.app s.2 a'⟩ (ih e)

theorem under {σ τ} (r : Inside x y) (s : ∀ i, Par (σ i) (τ i))
    (p : ∀ i, SplitTo (σ i) (τ i)) : SplitTo (subst σ x) (subst τ y) := by
  induction r with
  | var i => exact p i
  | lam e => exact ⟨_,.nil _,.lam (e.sub (upPar s))⟩
  | app _ e ih => exact ih.left (e.sub s)

theorem SplitTo.sub {σ τ} (r : SplitTo x y) (s : ∀ i, Par (σ i) (τ i))
    (p : ∀ i, SplitTo (σ i) (τ i)) : SplitTo (subst σ x) (subst τ y) := by
  obtain ⟨u,h,e⟩ := r
  obtain ⟨v,j,a⟩ := under e s p
  refine ⟨v,Path.trans (y := subst σ u) ?_ j,a⟩
  clear e a j
  induction h with
  | nil => exact .nil _
  | cons q _ ih => exact .cons ⟨q.1.sub σ,q.2.sub s⟩ ih

theorem splitTo (p : Par x y) : SplitTo x y := by
  induction p with
  | var i => exact ⟨_,.nil _,.var _⟩
  | lam p _ => exact ⟨_,.nil _,.lam p⟩
  | app _ p ih _ => exact ih.left p
  | @beta b c a d t e ih jh =>
    have s : ∀ i, Par (betaSub a i) (betaSub d i)
      | 0 => e
      | _+1 => .var _
    have h : ∀ i, SplitTo (betaSub a i) (betaSub d i)
      | 0 => jh
      | _+1 => ⟨_,.nil _,.var _⟩
    obtain ⟨u,r,k⟩ := ih.sub s h
    exact ⟨u,.cons ⟨.root _ _,.beta t e⟩ r,k⟩

end FrontierResearch.LiftHead
