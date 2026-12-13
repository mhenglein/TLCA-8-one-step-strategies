import FrontierResearch.Strategy

/-! Weak head factorization in full beta, following the substitution
method of Takahashi. A weak head step follows the left spine, without
entering a lambda. The other relation allows parallel steps in its
arguments and in the body of its leading lambda. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}

inductive Head : Tm → Tm → Prop where
  | root (b a : Tm) : Head (app (lam b) a) (beta b a)
  | left {x y a : Tm} : Head x y → Head (app x a) (app y a)

inductive Inside : Tm → Tm → Prop where
  | var (i) : Inside (var i) (var i)
  | lam {b c : Tm} : Par b c → Inside (lam b) (lam c)
  | app {f g a b : Tm} : Inside f g → Par a b → Inside (app f a) (app g b)

def Split (x y : Tm) := ∃ z, Path Head x z ∧ Inside z y

theorem Head.step (e : Head x y) : Step x y := by
  induction e with
  | root => exact .root _ _
  | left _ ih => exact .appLeft ih

theorem Head.unique (e : Head x y) (f : Head x z) : y = z := by
  induction e generalizing z with
  | root => cases f with
    | root => rfl
    | left e => cases e
  | left e ih => cases f with
    | root => cases e
    | left f => rw [ih f]

theorem Inside.par (e : Inside x y) : Par x y := by
  induction e with
  | var => exact .var _
  | lam p => exact .lam p
  | app _ p ih => exact .app ih p

theorem Head.sub (e : Head x y) (σ : Nat → Tm) : Head (subst σ x) (subst σ y) := by
  induction e with
  | root => rw [subBeta]; exact .root _ _
  | left _ ih => exact .left ih

theorem Split.left (p : Split x y) (a' : Par a b) : Split (app x a) (app y b) := by
  obtain ⟨z,r,e⟩ := p
  refine ⟨app z a,?_,.app e a'⟩
  induction r with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (.left s) (ih e)

theorem Inside.sub {σ τ} (r : Inside x y) (s : ∀ i, Par (σ i) (τ i))
    (p : ∀ i, Split (σ i) (τ i)) : Split (subst σ x) (subst τ y) := by
  induction r with
  | var i => exact p i
  | lam e => exact ⟨_,.nil _,.lam (e.sub (upPar s))⟩
  | app _ e ih => exact ih.left (e.sub s)

theorem Split.sub {σ τ} (r : Split x y) (s : ∀ i, Par (σ i) (τ i))
    (p : ∀ i, Split (σ i) (τ i)) : Split (subst σ x) (subst τ y) := by
  obtain ⟨u,h,e⟩ := r
  obtain ⟨v,j,a⟩ := e.sub s p
  refine ⟨v,Path.trans (y := subst σ u) ?_ j,a⟩
  clear e a j
  induction h with
  | nil => exact .nil _
  | cons q _ ih => exact .cons (q.sub σ) ih

theorem factor (p : Par x y) : Split x y := by
  induction p with
  | var i => exact ⟨_,.nil _,.var _⟩
  | lam p _ => exact ⟨_,.nil _,.lam p⟩
  | app _ p ih _ => exact ih.left p
  | @beta b c a d _ e ih jh =>
    have s : ∀ i, Par (betaSub a i) (betaSub d i)
      | 0 => e
      | _+1 => .var _
    have h : ∀ i, Split (betaSub a i) (betaSub d i)
      | 0 => jh
      | _+1 => ⟨_,.nil _,.var _⟩
    obtain ⟨u,r,k⟩ := ih.sub s h
    exact ⟨u,.cons (.root _ _) r,k⟩

end FrontierResearch.Count
