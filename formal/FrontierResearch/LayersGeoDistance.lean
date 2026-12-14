import FrontierResearch.LayersGrid

/-! Take the distance to a cycle, allowing rotations of both endpoints.
A last exit supplies periodic predecessors at each sufficiently large distance. -/
namespace FrontierResearch.Layers.Geo
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Sources (Many Pred)
open Boundary (image)
open Context (Span)
open Sync (Near)
variable {x y z t s u v a b : Tm} {i j n m c : Nat} {l d : List Tm}

def Bounded (x : Tm) (c : Nat) (l : List Tm) :=
  ∀ y ∈ l, Same G x y → Near c x y

structure Ring (x : Tm) (n : Nat) (y : Tm) : Prop where
  inside : y ∈ Sphere.region x n
  lower : ∀ i, Near i x y → n ≤ i

theorem spanNear (p : Span n x y) : Near n x y := ⟨0,0,p⟩

theorem around (x : Tm) (k : Nat) : Near 0 x (stage x k) :=
  ⟨k,0,.nil _⟩

theorem widen (h : Near n x y) (b : n ≤ m) : Near m x y := by
  induction b with
  | refl => exact h
  | step _ ih => exact ih.trans (.edge (par_refl y))

theorem bounded (p : Periodic x) (l : List Tm) : ∃ c, Bounded x c l := by
  induction l with
  | nil => exact ⟨0,by simp [Bounded]⟩
  | cons y l ih =>
    obtain ⟨n,h⟩ := ih
    by_cases e : Same G x y
    · obtain ⟨m,q⟩ := Context.span (reaches G p.recurs (sym G e))
      refine ⟨m+n,fun z i r => ?_⟩
      rcases List.mem_cons.mp i with rfl|j
      · exact widen (spanNear q).reverse (by omega)
      exact widen (h _ j r) (by omega)
    exact ⟨n,fun z i r => h z ((List.mem_cons.mp i).resolve_left
      (fun f => e (f ▸ r))) r⟩

theorem subset (p : Bounded x c d) (h : l ⊆ d) : Bounded x c l :=
  fun y i => p y (h i)

theorem Ring.cost (r : Ring x n y) (p : Bounded x c l) (h : Near i y z)
    (e : z ∈ l) : n ≤ c+i :=
  r.lower _ ((p _ e (tr G (down G (Sphere.reduct r.inside)) h.same)).trans h.reverse)

theorem clear (p : Bounded x c (image l)) (b : c ≤ n) (f : ¬ Near n x y)
    (e : Same G x y) : Boundary.Clear l y := by
  intro i h
  have a := around y i
  exact f (widen ((p _ h (tr G e a.same)).trans a.reverse) (by omega))

theorem lastExit (p : Bounded x c (image l)) (b : c ≤ n)
    (r : Path Phase.Adj x y) (f : ¬ Near n x y) (q : Pred l s y) :
    ∃ u, Pred l s u ∧ Near (n+1) x u ∧ ¬ Near n x u := by
  revert f q
  apply r.snocInd (motive := fun t => ¬ Near n x t → Pred l s t →
    ∃ u, Pred l s u ∧ Near (n+1) x u ∧ ¬ Near n x u)
  · exact fun g => (g (widen (around x 0) (Nat.zero_le _))).elim
  intro u v path ih adj out pred
  by_cases h : Near n x u
  · exact ⟨v,pred,h.trans (.edge adj.2.2),out⟩
  have cv := clear p b out (down G (Phase.red (path.trans (.one adj))))
  have link := Boundary.across adj cv
  exact ih h ⟨adj.1,link.1,pred.2.2.1,link.2.2.1.trans pred.2.2.2⟩

theorem spanRegion (r : Span n u v) (h : u ∈ Sphere.region x i) :
    v ∈ Sphere.region x (i+n) := by
  induction r generalizing i with
  | nil => exact h
  | @cons u w v n a _ ih =>
    rw [show i+(n+1) = i+1+n by omega]
    exact ih (Sphere.step.mpr ⟨u,h,a⟩)

/-- Rotate the start of a shortest path back to x. The new endpoint
still reaches the chosen target because its whole cycle is clear. -/
theorem onRing (px : Periodic x) (p : Bounded x c (image l)) (b : c < n)
    (e : Same G x s) (m : Many (Pred l s)) :
    ∃ a, Pred l s a ∧ Ring x n a := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨d,h⟩ := Sync.few x n
    obtain ⟨y,i,q⟩ := m d
    have r := Phase.exactPath px q.1 (tr G e (sym G q.same))
    obtain ⟨u,pred,⟨k,j,g⟩,o⟩ := lastExit p (by omega : c ≤ n) r
      (fun w => h y i q.1 w.reverse) q
    obtain ⟨k',t⟩ := Phase.Around.rev (x := x) (y := stage x k) ⟨k,rfl⟩ px
    have path := Sync.shift g k'
    rw [t,← Ray.add] at path
    have endpt := spanRegion path (Sphere.center x 0)
    rw [Nat.zero_add] at endpt
    have f := clear p (by omega : c ≤ n) o (tr G e (sym G pred.same))
    have link := Boundary.phase pred.1 f (j+k')
    refine ⟨_,⟨⟨pred.1.choose,Phase.shift pred.1.choose_spec _⟩,link.2.1,pred.2.2.1,
      link.2.2.2.trans pred.2.2.2⟩,endpt,fun i a => ?_⟩
    exact Nat.lt_of_not_ge fun w => o (widen (a.trans (around u (j+k')).reverse) (by omega))

end FrontierResearch.Layers.Geo
