import FrontierResearch.ComponentObstruction

/-! Choose the depth and finite exclusions before the center. One exclusion
keeps the center fresh and one provides safe returns for application endpoints. -/
namespace FrontierResearch.Balls
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Component (Family Divided Enclosed First Second Both Hit)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

/-- The same center serves every parallel successor which is an
application. The component classes of a successor may have changed. -/
def Around (l : List Tm) (z u v : Tm) (n : Nat) :=
  ∀ y b, Span n (u ⬝ v) (y ⬝ b) →
    Component.Returns l z y b ∧ (y ∉ l.map left ∨ b ∉ l.map right)

theorem center (h : Active x l (f ⬝ a))
    (i : Hit (l.map left) f) (j : Hit (l.map right) a) (extra : List Tm) (n : Nat) :
    ∃ u v, u ⬝ v ∉ extra ∧ Both l f a u v ∧ Around l (f ⬝ a) u v n := by
  obtain ⟨r,_,e,p⟩ := i
  obtain ⟨s,_,d,t⟩ := j
  obtain ⟨k,hr⟩ := catchUp (sym G e)
  obtain ⟨m,hs⟩ := catchUp (sym G d)
  let b := k+m
  obtain ⟨o,c⟩ := Context.clearMost
    (Sides.excluded (l ++ extra) b ++ Sides.excluded l (n+b))
  obtain ⟨y,q,free,trip⟩ := h o
  obtain ⟨g,v,rfl,hf,ha⟩ := Context.parts (trip.2.2.1.map fun _ _ z => z.1)
  have safe := c _ free q.2
  have span := Sides.together g v b
  obtain ⟨go,back,out⟩ := Sides.finish q.2
    (fun j i => safe j (List.mem_append.mpr (.inl i))) span
  have weaken {w z} (a : Avoid (l ++ extra) w z) : Avoid l w z :=
    a.map fun _ _ h => ⟨h.1,fun u => h.2 (List.mem_append.mpr (.inl u))⟩
  refine ⟨stage g b,stage v b,?_,⟨sym G (down G (hf.trans (develops _ _))),
    sym G (down G (ha.trans (develops _ _))),hereditary G p (hr b (Nat.le_add_right _ _) _ hf),
    hereditary G t (hs b (Nat.le_add_left _ _) _ ha),
    trip.toTarget.trans (weaken go),(weaken back).trans trip.toOrigin⟩,?_⟩
  · intro a
    have z := List.mem_append.mpr (Or.inr (a := _ ∈ l) a)
    exact out.elim (fun i => Root.awayL i _ z) (fun i => Root.awayR i _ z)
  intro w a path
  obtain ⟨go,back,side⟩ := Sides.finish q.2
    (fun j i => safe j (List.mem_append.mpr (.inr i))) (span.trans path)
  exact ⟨⟨trip.toTarget.trans go,back.trans trip.toOrigin⟩,side⟩

end FrontierResearch.Balls
