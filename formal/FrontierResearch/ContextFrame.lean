import FrontierResearch.ContextSpan

/-! Fixed fragments around the two sides of a subterm reduction. The comparison between them takes a bounded number of parallel steps, independent of the filling. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j o : Nat} {l : List Tm}

variable {F J : Tm → Tm}

/-- A linear outer context from the root to depth h. The outer and inner index bounds are o and k. -/
structure Frame (o h k : Nat) (F : Tm → Tm) : Prop where
  place : ∀ {x A}, One k x A → One o (F x) (fun v => F (A v))
  lift : ∀ {n x y}, Span n x y → Span n (F x) (F y)
  depth : ∀ v, size v + h ≤ size (F v)

variable {h : Nat}

theorem Frame.start : Frame o 0 o id :=
  ⟨fun e => e,fun p => p,fun _ => Nat.le_refl _⟩

theorem Frame.one (c : Frame o h k F) : One o (F (var k)) F :=
  c.place (One.start k)

theorem Frame.lam (c : Frame o h k F) : Frame o (h+1) (k+1) (fun x => F (lam x)) :=
  ⟨fun e => c.place (.lam e),fun p => c.lift p.lam,
    fun v => by have := c.depth (Tm.lam v); rw [size] at this; omega⟩

theorem Frame.left (c : Frame o h k F) (z : ClosedAt k a) :
    Frame o (h+1) k (fun x => F (x ⬝ a)) :=
  ⟨fun e => c.place (.left e z),fun p => c.lift (p.left _),
    fun v => by have := c.depth (v ⬝ a); rw [size] at this; omega⟩

theorem Frame.right (c : Frame o h k F) (z : ClosedAt k f) :
    Frame o (h+1) k (fun x => F (f ⬝ x)) :=
  ⟨fun e => c.place (.right z e),fun p => c.lift (p.right _),
    fun v => by have := c.depth (f ⬝ v); rw [size] at this; omega⟩

def Along (n : Nat) (F J : Tm → Tm) := ∀ v, Span n (F v) (J v)

theorem Along.left (p : Along n F J) (c : Frame o h k F) (r : Span m a b) :
    Along (n+m) (fun x => F (x ⬝ a)) (fun x => J (x ⬝ b)) :=
  fun z => (c.lift (r.right z)).trans (p _)

theorem Along.right (p : Along n F J) (c : Frame o h k F) (r : Span m a b) :
    Along (n+m) (fun x => F (a ⬝ x)) (fun x => J (b ⬝ x)) :=
  fun z => (c.lift (r.left z)).trans (p _)

theorem Along.lam (p : Along n F J) :
    Along n (fun x => F (lam x)) (fun x => J (lam x)) := fun _ => p _

theorem High.lift (p : High n x y) (c : Frame o h k F) :
    High n (F x) (F y) :=
  p.mapSize F c.one.step c.one.ge

theorem Frame.deep (c : Frame o h k F) (p : G.Red u v) : High h (F u) (F v) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (c.one.step (Ray.single e)),Nat.le_trans (Nat.le_add_left _ _) (c.depth _)⟩ ih

end FrontierResearch.Context
