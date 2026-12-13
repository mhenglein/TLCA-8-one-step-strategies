import FrontierResearch.SyncRange

/-! A sufficient condition for finite avoidance using one weak head trajectory and arbitrary ordinary paths close to their own starting orbits. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Count DirectedReturn

/-- Every vertex, including the last, lies within n parallel steps
of the orbit of s, after shifting the two development indices freely. -/
def Within (n : Nat) (s x y : Tm) :=
  Path (fun a b => G.Edge a b ∧ Near n s a) x y ∧ Near n s y

def Touch (n : Nat) (x t : Tm) :=
  ∃ y, Path Head x y ∧ Within n t t y

theorem Within.avoid (p : Within n t x y)
    (b : ∀ u ∈ l, ¬ Near n t u) : Avoid l x y :=
  p.1.map fun _ _ q => ⟨q.1,fun m => b _ m q.2⟩

/-- Failure forces escape from every fixed ball on all routes from
all but finitely many periodic starts to a prescribed weak head path. -/
theorem obstruction (a : Recurrent G x) (d : Drifts x) (e : ¬ EscapeAt x)
    (c : Same G x u) (n : Nat) :
    Almost (fun t => Root.Member x t → ¬ Touch n u t) := by
  obtain ⟨l,h⟩ := Context.trapped a d e
  obtain ⟨k,b⟩ := LiftHead.prior (transport (reaches G a (sym G c)) d).1 l
  refine (far (l++k) n).imp ?_
  rintro t q p ⟨z,r,w⟩
  have f := q p.2
  obtain ⟨v,i,j⟩ := h _ p _ (w.avoid fun y m => f y (List.mem_append.mpr (.inl m)))
  have s := b z r (fun g => g _ i j)
  exact f z (List.mem_append.mpr (.inr s)) w.2

theorem sufficient (a : Recurrent G x) (d : Drifts x) (c : Same G x u)
    (n : Nat) (g : ∀ l : List Tm, ∃ t, Root.Member x t ∧ Touch n u t ∧ t ∉ l) :
    EscapeAt x := by
  apply Classical.byContradiction
  intro e
  obtain ⟨l,b⟩ := obstruction a d e c n
  obtain ⟨t,p,w,k⟩ := g l
  exact b t k p w

/-- Reduce only in the test. All intermediate terms project to
the same variable, so every position has distance zero. -/
theorem select (q : G.Red x (var i)) (σ : Nat → Tm) :
    Within 0 (subst σ x) (subst σ x) (σ i) := by
  let t := subst σ x
  have h : Near 0 t (σ i) := project q σ
  have aux : ∀ u v, G.Red u v → v = var i →
      Path (fun a b => G.Edge a b ∧ Near 0 t a) (subst σ u) (σ i) := by
    intro u v p
    induction p with
    | nil => rintro rfl; exact .nil _
    | cons e p ih =>
      rintro rfl
      exact .cons ⟨Ray.edge (Seal.send σ (Ray.single e)),
        h.trans (project (.cons e p) σ).reverse⟩ (ih rfl)
  exact ⟨aux x _ q rfl,h⟩

end FrontierResearch.Sync
