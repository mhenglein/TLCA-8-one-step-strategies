import FrontierResearch.SphereCheck

/-! The geometric interface of the proof. The cap on the observed size may
be chosen after fixing the two paths. The bound on the number of different
rows depends only on the unlabelled corner and that cap. -/
namespace FrontierResearch.Layers
open Beta Block

def nodes : Tm → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app f a => nodes f + nodes a + 1

def FewRows (w : Nat → Nat → Tm) (K D : Nat) :=
  ∃ key : Nat → Nat, (∀ i, key i < D) ∧
    ∀ i i', key i = key i' → ∀ j, min K (nodes (w i j)) = min K (nodes (w i' j))

structure Grid (w : Nat → Nat → Tm) (n : Nat) (a b : Tm) : Prop where
  hori : ∀ i j, Par (w i j) (w (i+1) j)
  vert : ∀ i j, Par (w i j) (w i (j+1))
  first : w n 0 = a
  second : w 0 n = b
  periodic : ∀ i, i ≤ n → Periodic (w i 0)

/-- Every equal-length fork ending at periodic terms has a possibly new
periodic common start and an array of commuting paths with few sizes. -/
def Grids :=
  ∃ bound : Tm → Nat → Nat, ∀ (x a b : Tm) (n K : Nat),
    Periodic x → Periodic a → Periodic b →
    a ∈ Sphere.region x n → b ∈ Sphere.region x n →
    ∃ w : Nat → Nat → Tm, Grid w n a b ∧ FewRows w K (bound (w 0 0) K)

end FrontierResearch.Layers
