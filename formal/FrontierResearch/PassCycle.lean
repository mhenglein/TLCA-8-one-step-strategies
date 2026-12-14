import FrontierResearch.PassDescent

/-! A two-state example. The variable is the entire argument every other step. The intervening step contracts the root. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal (size ClosedAt Closed)
open Seal (put fill binder unchanged)
open Ray (stage develops)
open Root (Member)
variable {l : List Tm}

namespace Cycle

def Z := lam (lam (var 0 ⬝ var 1 ⬝ var 0))
def first := Z ⬝ var 0 ⬝ Z
def second := lam (var 0 ⬝ var 1 ⬝ var 0) ⬝ Z

theorem forward : Head first second := .left (.root _ _)
theorem backward : Head second first := .root _ _

theorem two (r : G.Red first y) : y = first ∨ y = second := by
  apply r.snocInd (motive := fun z => z = first ∨ z = second) (.inl rfl)
  rintro _ y _ (rfl|rfl) e
  · exact .inr (List.mem_singleton.mp (show y ∈ [second] from
      (mem_steps_iff_step _ _).mpr (Ray.single e)))
  exact .inl (List.mem_singleton.mp (show y ∈ [first] from
    (mem_steps_iff_step _ _).mpr (Ray.single e)))

theorem finite : ¬ Infinite first := by
  apply finiteReducts (l := [first,second])
  intro y r
  simpa using two r

theorem linear : Linear 0 first := by
  have z : Closed Z := ⟨⟨by unfold ClosedAt; decide,by unfold ClosedAt; decide⟩,by unfold ClosedAt; decide⟩
  intro y r
  rcases two r with rfl|rfl
  · exact ⟨_,.left (.right z (One.start _)) z⟩
  exact ⟨_,.left (.lam (.left (.right (by unfold ClosedAt; decide) (One.start _)) (by unfold ClosedAt; decide))) z⟩

theorem often : Often 0 first := by
  intro y r
  have v : Visit 0 first := .left (.root _)
  rcases two (headRed r) with rfl|rfl
  · exact ⟨_,.nil _,v⟩
  exact ⟨_,.one backward,v⟩

theorem period : Member first first ∧ Member first second :=
  ⟨⟨refl G _,1,rfl⟩,down G (headRed (.one forward)),1,rfl⟩

theorem fullCycle (a) :
    Head (fill 0 a first) (fill 0 a second) ∧ Head (fill 0 a second) (fill 0 a first) ∧
    star (fill 0 a first) = fill 0 (star a) second ∧
    star (fill 0 a second) = fill 0 (star a) first := by
  refine ⟨forward.sub _,backward.sub _,?_,?_⟩
  · exact round (.inl (independent linear often (.nil _))) a
  exact round (.inl (independent linear often (land period.2))) a

end Cycle
end FrontierResearch.Passage
