import FrontierResearch.SourcesCriterion
import FrontierResearch.PeakList

/-! Only the last exit from a cycle meeting the first parallel image matters. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

def image (l : List Tm) := l.flatMap Peak.outcomes
def Clear (l : List Tm) (x : Tm) := ClearCycle (image l) x

/-- Both endpoints are checked separately from the edge sources. -/
def Linked (l : List Tm) (x y : Tm) :=
  x ∉ l ∧ y ∉ l ∧ Avoid l x y ∧ Avoid l y x

theorem inImage : y ∈ image l ↔ ∃ x ∈ l, Par x y := by
  constructor
  · intro h
    obtain ⟨u,i,p⟩ := List.mem_flatMap.mp h
    exact ⟨u,i,Peak.exactList p⟩
  · rintro ⟨u,i,p⟩
    exact List.mem_flatMap.mpr ⟨u,i,Peak.covers p⟩

/-- Contract selected redexes from the inside out. Every intermediate
source can be obtained by a parallel step from the original term. -/
abbrev Prefix (x : Tm) := Path (fun a b => G.Edge a b ∧ Par x a)

theorem lift (f : Tm → Tm) (g : ∀ a b, Step a b → Step (f a) (f b))
    (h : ∀ a, Par x a → Par v (f a)) (p : Prefix x y z) : Prefix v (f y) (f z) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨Ray.edge (g _ _ (Ray.single e.1)),h _ e.2⟩ ih

theorem prefixPath (e : Par x y) : Prefix x x y := by
  induction e with
  | var => exact .nil _
  | lam _ ih => exact lift lam (fun _ _ => Step.lam) (fun _ => Par.lam) ih
  | @app f g a b p q ih jh =>
    exact (lift (app · a) (fun _ _ => Step.appLeft)
      (fun _ r => Par.app r (par_refl _)) ih).trans
      (lift (app g) (fun _ _ => Step.appRight) (fun _ r => Par.app p r) jh)
  | @beta f g a b p q ih jh =>
    exact (lift (fun z => app (lam z) a) (fun _ _ r => .appLeft (.lam r))
      (fun _ r => Par.app (.lam r) (par_refl _)) ih).trans
      ((lift (app (lam g)) (fun _ _ => Step.appRight)
        (fun _ r => Par.app (.lam p) r) jh).trans
        (.one ⟨Ray.edge (.root _ _),Par.app (.lam p) q⟩))

theorem fromClear (a : Clear l x) (e : Par x y) : Avoid l x y :=
  (prefixPath e).map fun _ _ r => ⟨r.1,fun i => a 1 (inImage.mpr ⟨_,i,par_star r.2⟩)⟩

theorem out (p : x ∉ image l) : x ∉ l :=
  fun i => p (inImage.mpr ⟨_,i,par_refl _⟩)

theorem serial (e : Par x y) (p : y ∉ image l) : Avoid l x y :=
  (Ray.serialize e).map fun _ _ a => ⟨a.1,fun i => p (inImage.mpr ⟨_,i,a.2⟩)⟩

theorem Linked.flip (a : Linked l x y) : Linked l y x := ⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩

theorem Linked.trans (a : Linked l x y) (b : Linked l y z) : Linked l x z :=
  ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,b.2.2.2.trans a.2.2.2⟩

theorem Linked.same (a : Linked l x y) : Same G x y :=
  down G (a.2.2.1.map fun _ _ e => e.1)

theorem Clear.rotate (a : Clear l x) (i : Nat) : Clear l (stage x i) := by
  intro j
  rw [← Ray.add]
  exact a _

theorem Clear.forward (a : Clear l x) (i : Nat) : Avoid l x (stage x i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih => exact ih.trans (serial (par_star (par_refl _)) (a (i+1)))

theorem phase (p : Periodic x) (a : Clear l x) (i : Nat) : Linked l x (stage x i) := by
  obtain ⟨j,h⟩ := Phase.Around.rev (x := x) (y := stage x i) ⟨i,rfl⟩ p
  have r := (a.rotate i).forward j
  rw [h] at r
  exact ⟨out (a 0),out (a i),a.forward i,r⟩

/-- If y is clear, a suitable phase of y reaches x.
The cycle of x may meet the first image. -/
theorem across (e : Phase.Adj x y) (b : Clear l y) : Linked l x y := by
  obtain ⟨k,p⟩ := e.1
  have r : Par (stage y k) x := by
    have u : Par (stage y k) (stage x (k+1)) := par_star (e.track k).2.2
    rwa [show stage x (k+1) = x from p] at u
  exact ⟨fun i => b 0 (inImage.mpr ⟨_,i,e.2.2⟩),out (b 0),serial e.2.2 (b 0),
    (b.forward k).trans (fromClear (b.rotate k) r)⟩

/-- Rotate the last crossing to a phase actually in the first image. -/
theorem cross (e : Phase.Adj x y) (a : ¬ Clear l x) (b : Clear l y) :
    ∃ v ∈ image l, Periodic v ∧ Linked l v y := by
  obtain ⟨i,h⟩ : ∃ i, stage x i ∈ image l := by
    apply Classical.byContradiction
    exact fun j => a fun i g => j ⟨i,g⟩
  have q := e.track i
  exact ⟨stage x i,h,q.1,(across q (b.rotate i)).trans (phase e.2.1 b i).flip⟩

end FrontierResearch.Boundary
