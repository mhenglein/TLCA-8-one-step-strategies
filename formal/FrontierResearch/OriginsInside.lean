import FrontierResearch.TrapCriterion

/-! Keep each edge of an internal serialization internal. Its target
is a parallel reduct of every intermediate source. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

abbrev Within (d : List Tm) := Path (fun a b => Inner a b ∧ a ∉ d)
abbrev Along (d : List Tm) := Path (fun a b => Head a b ∧ a ∉ d)
abbrev Residue (z : Tm) := Path (fun a b => Inner a b ∧ Par a z)

theorem lift (F : Tm → Tm) (s : ∀ {a b}, Step a b → Inner (F a) (F b))
    (h : ∀ {a}, Par a y → Par (F a) z) (m : Ray.Segment y x u) : Residue z (F x) (F u) := by
  induction m with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨s (Ray.single e.1),h e.2⟩ ih

theorem left (p : Residue v x y) (q : Par a b) : Residue (app v b) (app x a) (app y a) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨.left e.1,.app e.2 q⟩ ih

theorem serial (p : Inside x y) : Residue y x y := by
  induction p with
  | var => exact .nil _
  | lam e => exact lift lam Inner.lam Par.lam (Ray.serialize e)
  | app _ q ih =>
    exact (left ih q).trans (lift (app _) Inner.right (Par.app (par_refl _)) (Ray.serialize q))

theorem inside (p : Inside x y) (h : y ∉ d.flatMap targets) : Within d x y :=
  (serial p).map fun _ _ e =>
    ⟨e.1,fun i => h (List.mem_flatMap.mpr ⟨_,i,Ray.finite e.2⟩)⟩

theorem out (p : x ∉ d.flatMap targets) : x ∉ d :=
  fun h => p (List.mem_flatMap.mpr ⟨_,h,Ray.finite (par_refl x)⟩)

theorem toPhase (a : ClearCycle (d.flatMap targets) t) (i : Nat) : Avoid d t (stage t i) := by
  induction i with
  | zero => exact .nil _
  | succ i ih => exact ih.trans (ReturnHead.safe (par_star (par_refl _)) (a (i+1)))

end FrontierResearch.Origins
