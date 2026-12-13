import FrontierResearch.PeakCarried

/-! The same terms work for every score separating two pairs of
six-cycles. In particular, both sum and mean give a strict barrier. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}
variable {f : Nat → Nat → Prop}

theorem stays (q : Tm) :
    ∃ i, Cost f (stage (stay A q) i) → Around (atPhase 5) (stage (stay A q) i) :=
  ⟨2,fun _ => ⟨2,(stayStep A q closeA).symm⟩⟩

theorem shifts (q : Tm) (n : ¬ f 1191 6) :
    ∃ i, Cost f (stage (stay D q) i) → Around (atPhase 5) (stage (stay D q) i) := by
  refine ⟨2,fun h => ?_⟩
  have e : stage (stay D q) 2 = stage (atPhase 0) 2 := stayStep _ _ (closedStar closeA)
  rw [e,cost (leastZero.move 2),rotate leastZero.1] at h
  exact (n h).elim

theorem advances (q : Tm) (n : ¬ f 1179 6) :
    ∃ i, Cost f (stage (move A q) i) → Around (atPhase 5) (stage (move A q) i) := by
  refine ⟨1,fun h => ?_⟩
  change Cost f (star (move A q)) at h
  rw [moveA,cost (leastFour.move 2),rotate leastFour.1] at h
  exact (n h).elim

theorem both (q : Tm) :
    ∃ i, Cost f (stage (move D q) i) → Around (atPhase 5) (stage (move D q) i) :=
  ⟨1,fun _ => ⟨2,(moveD q).symm⟩⟩

theorem costCut (a : ¬ f 1191 6) (b : ¬ f 1179 6) : Cut (Cost f) (atPhase 5) := by
  apply afterCut costStable
  intro y e
  have h := Peak.covers e
  rw [allEight] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stays _
  · exact stays _
  · exact shifts _ a
  · exact shifts _ a
  · exact advances _ b
  · exact advances _ b
  · exact both _
  exact both _

theorem failure (a : ¬ f 1191 6) (b : ¬ f 1179 6) (h : f 1164 6) (g : f 1176 6) :
    Failure (Cost f) := by
  have i := leastFive.1
  have j := leastThree.1
  exact ⟨_,_,⟨_,i⟩,⟨_,j⟩,(cost leastFive).mpr g,(cost leastThree).mpr h,connect _ _,
    (costCut a b).separates costStable ⟨_,i⟩ ⟨_,j⟩ (outside i (by decide))⟩

theorem sumFailure : Failure (Cost (fun s _ => s ≤ 1176)) :=
  failure (by decide) (by decide) (by decide) (by decide)

theorem meanFailure : Failure (Cost (fun s p => s ≤ 196*p)) :=
  failure (by decide) (by decide) (by decide) (by decide)

end FrontierResearch.Peak
