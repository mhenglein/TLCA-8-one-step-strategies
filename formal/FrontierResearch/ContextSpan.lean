import FrontierResearch.ContextTest

/-! A bounded change of the outer frame moves across an arbitrarily chosen filling. The projected weak head prefix cannot get longer. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

/-- An exact number of parallel steps. Reflexive steps are permitted. -/
inductive Span : Nat → Tm → Tm → Prop where
  | nil (x : Tm) : Span 0 x x
  | cons {x y z : Tm} {n : Nat} :
      Par x y → Span n y z → Span (n+1) x z

theorem Span.red (p : Span n x y) : G.Red x y := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact (toPath (par_imp_multi e)).trans ih

theorem span (r : G.Red x y) : ∃ n, Span n x y := by
  induction r with
  | nil => exact ⟨_,.nil _⟩
  | cons e _ ih =>
    obtain ⟨n,p⟩ := ih
    exact ⟨_,.cons (step_imp_par (Ray.single e)) p⟩

theorem Span.left (p : Span n x y) (a) : Span n (x ⬝ a) (y ⬝ a) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.app e (par_refl _)) ih

theorem Span.right (p : Span n x y) (f) : Span n (f ⬝ x) (f ⬝ y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.app (par_refl _) e) ih

theorem Span.lam (p : Span n x y) : Span n (lam x) (lam y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (.lam e) ih

theorem Span.trans (p : Span n x y) (q : Span m y z) : Span (m+n) x z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Span.project (p : Span n x y) (r : Walk m x u) :
    ∃ i v, i ≤ m ∧ Walk i y v ∧ Span n u v := by
  induction p generalizing u m with
  | nil => exact ⟨_,_,Nat.le_refl _,r,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,_,a,g,j⟩ := ReturnHead.project r e
    obtain ⟨i,v,b,w,k⟩ := ih g
    exact ⟨_,_,Nat.le_trans b a,w,.cons j k⟩

/-- A distant target. Even boundedly short head prefixes cannot
be reached through a bounded number of final parallel steps. -/
def Remote (l : List Tm) (s t : Tm) (n : Nat) :=
  ∀ i z, i ≤ n → Walk i t z → n ≤ size z ∧
    ∀ j u, j ≤ n → Span j u z → ¬ Avoid l s u

theorem Remote.smaller (d : Remote l x t n) (e : m ≤ n) : Remote l x t m := by
  intro i z a r
  obtain ⟨b,f⟩ := d _ _ (Nat.le_trans a e) r
  exact ⟨Nat.le_trans e b,fun j u c => f j u (Nat.le_trans c e)⟩

theorem Remote.size (d : Remote l x t n) : n ≤ Diagonal.size t :=
  (d 0 t (Nat.zero_le _) (.nil _)).1

theorem Remote.missed (d : Remote l x t n) : ¬ Avoid l x t :=
  (d 0 t (Nat.zero_le _) (.nil _)).2 0 t (Nat.zero_le _) (.nil _)

end FrontierResearch.Context
