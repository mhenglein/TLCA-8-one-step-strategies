import FrontierResearch.OriginsPair
import FrontierResearch.TrapExample

/-! Every point of the displayed family is active even after deleting
the singleton trap. The deleted pair itself cannot be active. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

namespace Example
open Trap (B C point headB headC closedB closedC)
open Delay (layers E swap closedLayers)
open Diagonal (size)
local infixl:70 " ⬝ " => Tm.app

abbrev cut := [B ⬝ B]

theorem clear (x y) : E x ⬝ y ∉ cut := by
  intro i
  cases List.mem_singleton.mp i

theorem peel (n) : Along cut (point (n+1)) (point n) := by
  exact .cons ⟨swap (closedLayers closedC (n+1)) _,clear _ _⟩
    (.one ⟨swap (closedLayers closedB (n+1)) _,clear _ _⟩)

theorem growLeft (r : G.Red x y) (a) : Within cut (E x ⬝ a) (E y ⬝ a) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨.left (.lam (.appRight (Ray.single e))),clear _ _⟩ ih

theorem growRight (r : G.Red x y) (a) : Within cut (E a ⬝ x) (E a ⬝ y) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨.right (Ray.single e),clear _ _⟩ ih

theorem grow (n) : Within cut (point n) (point (n+1)) := by
  have p := Delay.under ((headRed (.one headC)).trans (Delay.inside (headRed (.one headB)))) n
  have q := Delay.under (headRed (.cons headB (.one headC))) (n+1)
  rw [Delay.nextLayer] at p q
  exact (growLeft p _).trans (growRight q _)

theorem round (n k) : Round cut (point n) (point (n+k)) := by
  have both (i) : Within cut (point n) (point (n+i)) ∧ Along cut (point (n+i)) (point n) := by
    induction i with
    | zero => exact ⟨.nil _,.nil _⟩
    | succ i ih => exact ⟨ih.1.trans (grow _),(peel _).trans ih.2⟩
  exact ⟨clear _ _,clear _ _,(both k).1,0,.nil _,(both k).2⟩

theorem active (n) : Active (point 0) cut (point n) := by
  intro l
  obtain ⟨k,h⟩ := Context.limit l
  refine ⟨_,Trap.member (n+k),fun i => ?_,round n k⟩
  have b := h _ i
  rw [point,size,Delay.layersSize] at b
  omega

theorem control :
    Traps (point 0) cut ∧ Pair (point 0) ∧ Active (point 0) cut (point 0) ∧
    Active (point 0) cut (point 1) ∧ ¬ Active (point 0) cut (B ⬝ B) := by
  refine ⟨Trap.singleTrap,required Trap.escape,active 0,active 1,fun h => ?_⟩
  obtain ⟨_,_,_,p⟩ := h []
  exact p.1 (.head _)

end Example

end FrontierResearch.Origins
