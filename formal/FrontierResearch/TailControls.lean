import FrontierResearch.TailProgram
import FrontierResearch.StrictExamples

/-! A two-cycle shows why starting at the key alone is not enough.
No hypothesis about the existence of a solution is used. -/
namespace FrontierResearch.Tail.Controls
open Beta Cofinal Strategy Enumeration Strict Eff StrictExamples

def swap (t : Tm) := if t = X then Y else if t = Y then X else A t

theorem effective : EffectiveStrategy swap := by
  apply effective_iff.mpr
  have i := C.id Tm
  exact ((i.eq (C.const _ X)).cond (C.const _ Y)
    ((i.eq (C.const _ Y)).cond (C.const _ X) (effective_iff.mp effectiveStrategies.1))).congr
    fun t => by simp [swap]

theorem legal : Legal swap := by
  intro t
  unfold swap
  split
  · subst t; exact .inr xy
  split
  · subst t
    exact .inr ((mem_steps_iff_step _ _).mp (by rw [four.2.1]; exact .tail _ (.head _)))
  exact oneStep t

theorem catches : Catches swap := by
  intro x y h
  obtain ⟨n,r⟩ := Strategy.cofinal h
  have alt (i) : System.iterate swap x i = System.iterate A x i ∨
      System.iterate swap x i ∈ cone := by
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      rcases ih with e|m
      · rw [System.iterate,System.iterate,← e]
        unfold swap
        split
        · exact .inr (by simp [cone])
        split
        · exact .inr (by simp [cone])
        exact .inl rfl
      right
      exact toCone m (orbitRed legal _ 1)
  refine ⟨n,?_⟩
  rcases alt n with e|m
  · exact e.symm ▸ r
  obtain ⟨z,yz,tz⟩ := joined ((graph.reverse (converted h)).trans
    (converted (orbitRed legal x n)))
  exact Strategy.trans yz (Strategy.trans (returns (toCone m tz)) (fromX m))

def h : Guide := ⟨swap,legal,catches⟩

theorem two : atN h X 1 = Y ∧ atN h Y 1 = X ∧ atN h X 2 = X ∧ atN h Y 2 = Y :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem weak : ∀ e ∈ locks, Route locks e.1 (atN h e.1 2) := by
  intro e m
  simp [locks] at m
  rcases m with rfl|rfl <;> exact .nil _

theorem trapped {u z} (a : Fixed locks u u) (e : Route locks u z) : z = u := by
  apply e.snocInd (motive := fun t => t = u) rfl
  rintro _ _ _ rfl k
  exact (k.2 _ a).symm

theorem strong : ¬ Good h locks := by
  intro g
  have m : Intersect h.f X Y := ⟨1,0,two.1⟩
  obtain ⟨w,xw,yw⟩ := converge h g m
  have a : w = X := trapped (by simp [Fixed,locks]) xw
  have b : w = Y := trapped (by simp [Fixed,locks]) yw
  exact (by decide : X ≠ Y) (a.symm.trans b)

/-- The same locks pass ordinary safety and the key-only check. -/
theorem contrast : G.Valid locks ∧ G.Safe locks ∧
    (∀ e ∈ locks, Route locks e.1 (atN h e.1 2)) ∧ ¬ Good h locks :=
  ⟨StrictExamples.valid,StrictExamples.safe,weak,strong⟩

theorem goodLoop : Good h [(X,Y),(Y,X)] := by
  intro e m
  simp at m
  refine ⟨0,fun i k => ?_⟩
  obtain rfl : i = 0 := by omega
  rcases m with rfl|rfl
  · exact .one (show G.Allows [(X,Y),(Y,X)] X Y from
      ⟨(mem_steps_iff_step _ _).mpr xy,by simp [Fixed]⟩)
  exact .one (show G.Allows [(X,Y),(Y,X)] Y X from
    ⟨by change X ∈ steps Y; rw [four.2.1]; exact .tail _ (.head _),by simp [Fixed]; grind⟩)

end FrontierResearch.Tail.Controls
