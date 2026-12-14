import FrontierResearch.ComponentObstruction
import FrontierResearch.SidesExample

/-! In the forced suffix family a projection misses all recurrent reducts, so
every matching active origin passes the pair test against the displayed origin. -/
namespace FrontierResearch.Component
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

namespace Test
open Forced
open Sides.Test (target active notLeft)

/-- The left coordinate always retains at least two layers. -/
theorem layer (p : Step (E m x) y) : ∃ z, y = E m z ∧ Step x z := by
  cases p with
  | lam e =>
    cases e with
    | appLeft r => exact ((normalV _ _).no r).elim
    | appRight r => exact ⟨_,rfl,r⟩

theorem retain (p : G.Red (E m (E m x)) y) : ∃ z, y = E m (E m z) := by
  generalize h : E m (E m x) = u at p
  induction p generalizing x with
  | nil => exact ⟨x,h.symm⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨w,rfl,s⟩ := layer (Ray.single e)
    obtain ⟨z,rfl,_⟩ := layer s
    exact ih (x := z) rfl

theorem misses (m) : ¬ Hit ([hit m].map left) (target m) := by
  rintro ⟨u,e,p,r⟩
  have d : u = E m (B m) := List.mem_singleton.mp e
  subst u
  obtain ⟨z,h⟩ := retain (reaches G r p)
  cases (app.inj (lam.inj h)).2

theorem enclosed (m) : Enclosed ([hit m].map right) (K m) := by
  have n (y) (p : G.Red (K m) y) : y = K m := by
    cases p with
    | nil => rfl
    | cons e => exact ((normalK m).no (Ray.single e)).elim
  refine ⟨⟨K m,refl G _,fun y p => ?_⟩,fun u h r => ?_⟩
  · rw [n y p]
    exact .nil _
  rw [n u (reaches G r (sym G h))]
  exact .head _

/-- Failure of the left test does not separate this origin from any
matching active application for the given deletion. -/
theorem joins (m) (q : Active (hit m) [hit m] (g ⬝ b))
    (i : Same G (target m) g) (j : Same G (K m) b) :
    (¬ Works [hit m] (target m) (K m) left) ∧
    Joint (hit m) [hit m] (point m 1 (m+1)) (g ⬝ b) :=
  ⟨notLeft m,Classical.byContradiction fun k => misses m (hits (active m) q i j k).1⟩

end Test

end FrontierResearch.Component
