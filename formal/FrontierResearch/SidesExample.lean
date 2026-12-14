import FrontierResearch.SidesSeparation
import FrontierResearch.ForcedExample

/-! The forced suffix family requires a choice of side. Expanding just the
right child of the test input gives a successful matching input. -/
namespace FrontierResearch.Sides
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

namespace Test
open Forced
open Origins (Within Along)

theorem clear (m x) : E m (E m x) ⬝ K m ∉ [hit m] := by
  intro h
  have e := (app.inj (lam.inj (app.inj (List.mem_singleton.mp h)).1)).2
  cases e

theorem underTwo (m) (p : G.Red x y) :
    Within [hit m] (E m (E m x) ⬝ K m) (E m (E m y) ⬝ K m) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨.left (.lam (.appRight (.lam (.appRight (Ray.single e))))),clear _ _⟩ ih

theorem grow (m n) : G.Red (U m (m+1)) (layers m n (U m (m+1))) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have e := develops (layers m n (U m (m+1))) (m+3)
    rw [reachesLayer (Nat.le_succ (m+1))] at e
    exact ih.trans e

theorem back (m n) : Along [hit m] (point m (n+1) (m+1)) (point m 1 (m+1)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    exact .cons ⟨peelE m (closedLayers (closedU _ _) m (n+2)),clear _ _⟩
      (((runQ _ _ _).map fun _ _ e => ⟨e.1,fun h => e.2.2 (List.mem_singleton.mp h)⟩).trans ih)

theorem active (m) : Active (hit m) [hit m] (point m 1 (m+1)) := by
  intro l
  obtain ⟨n,g⟩ := Context.limit l
  refine ⟨_,Forced.member (m:=m) (Nat.le_succ (m+1)) (n+1),fun i => ?_,
    clear _ _,clear _ _,underTwo m (grow m n),0,.nil _,back m n⟩
  have a := g _ i
  have b := large m (n+1) (m+1)
  omega

def target (m) := E m (E m (U m (m+1)))

theorem notLeft (m) : ¬ Works [hit m] (target m) (K m) left := by
  intro h
  have p := h _ _ (down G (grow m 2)) (refl G (K m))
  have q : U m (m+1) ∉ [hit m].map left := by
    intro i
    cases List.mem_singleton.mp i
  exact (forced m (m+1)).blocks (t := point m 1 (m+1)) ⟨_,_,rfl⟩
    (fun i => clear _ _ (List.mem_singleton.mpr i)) (p q)

theorem rightWorks (m) : Works [hit m] (target m) (K m) right :=
  (oneSide (active m)).resolve_left (notLeft m)

theorem restored (m) :
    Avoid [hit m] (U m (m+1) ⬝ (Clock.I ⬝ K m)) (point m 1 (m+1)) := by
  have h : Step (Clock.I ⬝ K m) (K m) := .root (var 0) _
  apply rightWorks m _ _ (down G (grow m 2)) (down G (.one (Ray.edge h)))
  intro i
  have e : Clock.I ⬝ K m = K m := List.mem_singleton.mp i
  cases m <;> cases e

end Test

end FrontierResearch.Sides
