import FrontierResearch.SeparatorExample
import FrontierResearch.PeakTerms

/-! Without infinite return sets, even nonempty common access can
fail after deleting just one growth step on a six-phase cycle. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}
namespace Finite
open Peak (six x₆ y₆)
abbrev phase (i : Nat) := Ray.stage six i
abbrev cut := [(phase 0,phase 1)]

def cycle := [phase 0,phase 1,phase 2,phase 3,phase 4,phase 5]

theorem within (h : x ∈ cycle) (e : G.Edge x y) : y ∈ cycle := by
  have a : ∀ v ∈ cycle, ∀ w ∈ steps v, w ∈ cycle := by decide
  exact a x h y e

theorem all (p : Periodic u) (r : Way 70 cut u (phase 1)) : u ∈ cycle := by
  have k := (Ray.develops six 1).trans (p.recurs _ (red r))
  exact k.snocInd (motive := fun v => v ∈ cycle) (.head _)
    (fun _ _ _ h e => within h e)

theorem halted (p : x ∈ cycle) (h : 70 ≤ size y) (e : G.Edge x y)
    (k : 70 ≤ size x) (i : (x,y) ∉ cut) : x = phase 5 ∧ y = phase 0 := by
  have a : ∀ v ∈ cycle, ∀ w ∈ steps v, 70 ≤ size v → 70 ≤ size w →
      (v,w) ∉ cut → v = phase 5 ∧ w = phase 0 := by decide
  exact a x p y e k h i

theorem only (p : Periodic u) (r : Way 70 cut u (phase 1)) : u = phase 1 := by
  have i := all p r
  cases r with
  | nil => rfl
  | cons e q =>
    cases q with
    | nil =>
      have a := halted i (by decide) e.1 e.2.1 e.2.2
      exact False.elim ((show phase 1 ≠ phase 0 by decide) a.2)
    | cons f g =>
      obtain ⟨_,rfl⟩ := halted i f.2.1 e.1 e.2.1 e.2.2
      have m := List.mem_singleton.mp (show _ ∈ [phase 1] from f.1)
      exact (f.2.2 (List.mem_singleton.mpr (congrArg (Prod.mk _) m))).elim

theorem disjoint : ¬ ∃ u, Periodic u ∧ Way 70 cut u (phase 5) ∧ Way 70 cut u (phase 1) := by
  rintro ⟨u,p,r,q⟩
  obtain rfl := only p q
  cases r with
  | cons e h =>
    obtain rfl := List.mem_singleton.mp (show _ ∈ [phase 2] from e.1)
    cases h with
    | cons f _ => exact (show ¬ 70 ≤ size (phase 2) by decide) f.2.1

theorem control :
    Cut 70 cut ∧ (phase 0,phase 1) ∈ cut ∧ Copies (phase 0) (phase 1) ∧
    Closed (phase 5) ∧ Periodic (phase 5) ∧ 70 < size (phase 5) ∧
    Closed (phase 1) ∧ Periodic (phase 1) ∧ 70 < size (phase 1) ∧
    Way 70 cut (phase 5) (phase 0) ∧ Way 70 cut (phase 1) (phase 1) ∧
    ¬ Way 70 cut (phase 0) (phase 1) ∧
    ¬ ∃ u, Periodic u ∧ Way 70 cut u (phase 5) ∧ Way 70 cut u (phase 1) := by
  have p : Closed six := by simp [Closed,Diagonal.ClosedAt,six,x₆,y₆]
  have r : Step (phase 0) (phase 1) := Ray.single (List.Mem.head _)
  have c : Cut 70 cut := by
    intro e i
    cases List.mem_singleton.mp i
    exact ⟨p,rfl,r,by decide⟩
  refine ⟨c,.head _,grows r (by decide),Seal.within p (Ray.develops six 5),⟨5,rfl⟩,
    by decide,Seal.within p (Ray.develops six 1),⟨5,rfl⟩,by decide,
    .one ⟨.head _,by decide,by decide⟩,.nil _,?_,disjoint⟩
  intro h
  exact (show phase 0 ≠ phase 1 by decide) (only ⟨5,rfl⟩ h)

end Finite
end FrontierResearch.Separator
