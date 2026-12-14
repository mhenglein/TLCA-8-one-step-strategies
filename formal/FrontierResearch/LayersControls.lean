import FrontierResearch.LayersSearch
import FrontierResearch.SphereExamples

/-! Controls at both boundaries of the search and in an infinite class.
The zero answer is interpreted using the supplied return test. -/
namespace FrontierResearch.Layers
open Beta Block Search

theorem chain (k n : Nat) : first (Block.point 0) k n = 2 := by
  obtain ⟨p,q⟩ := Search.least (Block.point 0) k n (Sphere.stays 0 (k+1))
  obtain ⟨a,b⟩ := Sphere.control k n
  exact Nat.le_antisymm
    (Nat.le_of_not_gt fun e => Bool.noConfusion (a.symm.trans (q _ e)))
    (Nat.le_of_not_gt fun e => Bool.noConfusion (p.symm.trans (b _ e)))

theorem variableCase : first (.var 0) 0 0 = 0 := by
  have h : Period (.var 0) 0 := rfl
  exact Nat.eq_zero_of_not_pos fun p =>
    Bool.noConfusion (Sphere.empty.symm.trans ((Search.least _ 0 0 h).2 0 p))

theorem wrongPeriod (n : Nat) :
    first (.app Clock.I Clock.I) 0 n = 0 ∧
      ∀ d, Sphere.check (.app Clock.I Clock.I) 0 n d = false :=
  ⟨invalid _ _ _ (by unfold Period; decide), Sphere.rejected n⟩

theorem normalStep {x : Tm} (p : ∀ y, ¬ Step x y) : joinStep x = x :=
  ((legal x).resolve_right (p _)).2

theorem uniqueStep {x y : Tm} (p : Step x y) (q : ∀ z, Step x z → z = y) :
    joinStep x = y :=
  q _ ((legal x).resolve_left fun h => h.1 _ p)

#guard first (.var 0) 0 0 == 0
#guard first (.app Clock.I Clock.I) 0 3 == 0

end FrontierResearch.Layers
