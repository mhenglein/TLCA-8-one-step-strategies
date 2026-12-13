import FrontierResearch.ContextRemote

/-! Finite deletion in a recurrent class with nonrepeating weak head paths. The uncovered direction is reaching a clear position from a periodic start. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (stage develops targets)
open Phase (wave)

open DirectedReturn

/-- The finite exceptional list is uniform across all sufficiently
late positions. It works even for different sources in this class. -/
theorem uniformAccess (a : Recurrent G x) (d : Drifts x) (l : List Tm) :
    ∃ m, Most x (fun t => ∀ s, G.Red x s → Tall m s → Avoid l s t) := by
  have c := (Proper.least x (Proper.need x)).mpr (Nat.le_refl _)
  obtain ⟨n,b⟩ := threshold l (Proper.need x)
  obtain ⟨j,h⟩ := limit l
  refine ⟨n+j,(clearMost (exceptions l (Proper.need x) n)).imp ?_⟩
  intro t k e p s r f
  have q : G.Red s t := reaches G p.recurs (tr G (sym G (down G r)) e)
  have z : Drifts t := (transport (reaches G a (sym G e)) d).1
  refine late p z (Seal.within c r) q (k p) b
    (fun _ w => Nat.le_trans (Nat.le_add_right _ _) (f _ w)) ?_
  intro y v w
  have := h _ v
  have := f _ w
  omega

theorem tallLater (d : Drifts x) (m : Nat) :
    ∃ y, Path Head x y ∧ Tall m y := by
  have c := (Proper.least x (Proper.need x)).mpr (Nat.le_refl _)
  obtain ⟨y,q,b⟩ := d (terms (Proper.need x) m)
  refine ⟨y,q,fun z w => Nat.le_of_not_gt fun h => ?_⟩
  exact b z (bounded (Seal.within c (headRed (q.trans w))) (Nat.le_of_lt h)) w

/-- A single clear head path now suffices. No finiteness condition
on internal targets or on periodic predecessors is needed. -/
theorem access (a : Recurrent G x) (d : Drifts x)
    (r : G.Red x u) (h : Miss l u) : Exit x l u := by
  obtain ⟨m,z⟩ := uniformAccess a d l
  have g := (transport (reaches G a (sym G (down G r))) d).1
  obtain ⟨y,q,b⟩ := tallLater g m
  exact ⟨fun j => h _ j (.nil _),z.imp fun t w e p =>
    (headAvoid h q).trans (w e p y (r.trans (headRed q)) b)⟩

theorem exit (a : Recurrent G x) (d : Drifts x) (l : List Tm) :
    ∃ y, Path Head x y ∧ ∀ z, Path Head y z → Exit x l z := by
  obtain ⟨y,q,g⟩ := d l
  exact ⟨y,q,fun z r => access a d (headRed (q.trans r)) (LiftHead.suffix g r)⟩

theorem trapped (a : Recurrent G x) (d : Drifts x) (b : ¬ EscapeAt x) :
    ∃ l, Traps x l := by
  apply Classical.byContradiction
  intro q
  apply b
  intro l
  apply Classical.byContradiction
  intro w
  apply q
  refine ⟨l,fun s p u r => ?_⟩
  apply Classical.byContradiction
  intro m
  have h : Miss l u := fun v i j => m ⟨v,i,j⟩
  have e : G.Red x u := (reaches G p.2.recurs p.1).trans (r.map fun _ _ e => e.1)
  have j := access a d e h
  have g : s ∉ l := by
    cases r with
    | nil => exact j.1
    | cons y _ => exact y.2
  exact w ⟨s,p.1,p.2,g,j.2.imp fun _ f v t => r.trans (f v t)⟩

end FrontierResearch.Context
