import FrontierResearch.PeakTerms

/-! Taking the smallest or largest size seen on each cycle as
height can disconnect the sublevel graph of a single class. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}

theorem maxCut : Cut (Bounded 159) (pair six 0 1) := by
  intro y e _ h
  have m := Peak.covers e
  rw [sixList] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact (Nat.not_le_of_gt (show 159 < size (stage (pair six 0 2) 5) by decide) (h 5)).elim
  · exact (Nat.not_le_of_gt (show 159 < size (stage (pair six 1 1) 0) by decide) (h 0)).elim
  exact ⟨1,rfl⟩

theorem maxFailure : Failure (Bounded 159) := by
  have a := fixedSix 0 1
  have b := fixedSix 0 3
  refine ⟨_,_,⟨5,a⟩,⟨5,b⟩,allBounded a (by decide),allBounded b (by decide),
    connected _ _ _ _ _,maxCut.separates boundedStable ⟨_,a⟩ ⟨_,b⟩ ?_⟩
  rintro ⟨i,r⟩
  obtain ⟨j,m,h⟩ := hit a i
  have diff : ∀ j ∈ List.range 6, stage (pair six 0 1) j ≠ pair six 0 3 := by decide
  exact diff j m (h.symm.trans r)

theorem minCut : Cut (Small 184) (pair eight 0 4) := by
  intro y e _ h
  have m := Peak.covers e
  rw [eightList] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact (neverSmall (n := 184) (fixedEight 0 5) (by decide) h).elim
  · exact (neverSmall (n := 184) (fixedEight 1 4) (by decide) h).elim
  exact ⟨1,rfl⟩

theorem minFailure : Failure (Small 184) := by
  have a := fixedEight 0 4
  have b := fixedEight 0 0
  exact ⟨_,_,⟨7,a⟩,⟨7,b⟩,⟨0,by decide⟩,⟨4,by decide⟩,connected _ _ _ _ _,
    minCut.separates smallStable ⟨_,a⟩ ⟨_,b⟩ (outside a (by decide))⟩

end FrontierResearch.Peak
