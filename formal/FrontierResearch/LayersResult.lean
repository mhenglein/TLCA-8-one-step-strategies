import FrontierResearch.LayersBuild
import FrontierResearch.LayersGeo

/-! A total computable joining strategy using single contractions only.
The avoidance proof justifies termination. It supplies no search data. -/
namespace FrontierResearch.Layers
open Beta Cofinal Strategy Protect Block Enumeration Eff Strict
open Tail (G)

theorem avoidance : Ends.EscapeCondition := ofGrids grids

theorem accepts : Sphere.Accepts := Sphere.exactCheck.mp avoidance

theorem layers (x : Tm) (k n : Nat) (p : Period x k) :
    ∃ a, ∀ d, a ≤ d → Sphere.check x k n d = true :=
  Sphere.full p (Sphere.criterion.mp avoidance x k p n)

theorem joining : ProtectBeta.Goal := Ends.sufficient avoidance

/-- Rebuild the same finite schedule from the current term at every call. -/
def joinStep : Tm → Tm := StrictSchedule.pick G syntaxCover (Ends.rule avoidance)

theorem effective : EffectiveStrategy joinStep := by
  have ok : StrictSchedule.Checks (Ends.rule avoidance) :=
    ⟨Ends.testCode,fun _ _ => C.const _ false⟩
  exact effective_iff.mpr
    (StrictSchedule.pickCode _ ok Tail.dev Covered.termsCover (C.id Tm))

theorem legal : Legal joinStep := by
  intro x
  rcases StrictSchedule.legal G syntaxCover (Ends.rule avoidance) x with ⟨e,t⟩|e
  · change steps x = [] at e
    exact .inl ⟨fun y hy => List.not_mem_nil (e ▸ (mem_steps_iff_step _ _).mpr hy),t⟩
  · exact .inr (Ray.single e)

theorem meets (x y : Tm) (h : Converts x y) : Intersect joinStep x y := by
  obtain ⟨w,u,v⟩ := joined h
  have m : G.Meets G.Edge x y := ⟨w,toPath u,toPath v⟩
  obtain ⟨_,_,r,s⟩ :=
    (StrictSchedule.served G syntaxCover (Ends.rule avoidance) m).resolve_right id
  obtain ⟨i,e⟩ := StrictSchedule.hits G syntaxCover (Ends.rule avoidance) r
  obtain ⟨j,f⟩ := StrictSchedule.hits G syntaxCover (Ends.rule avoidance) s
  exact ⟨i,j,e.trans f.symm⟩

theorem cofinal : Catches joinStep := Strict.necessary legal meets

/-- State the numerical program, exact one-step legality and the two
iteration equalities together, without the goal or strategy aliases. -/
theorem contractOnly :
    (∃ F : Nat → Nat, (∃ p : Recursive.Code 1, ∀ x y,
      Recursive.run p x y ↔ y = F (x 0)) ∧
      ∀ t, F (TreeCode.encode t) = TreeCode.encode (joinStep t)) ∧
    (∀ x, ((∀ y, ¬ Step x y) ∧ joinStep x = x) ∨ Step x (joinStep x)) ∧
    (∀ x y, Multi x y → ∃ n, Multi y (System.iterate joinStep x n)) ∧
    (∀ x y, Path (fun u v => Step u v ∨ Step v u) x y →
      ∃ i j z, System.iterate joinStep x i = z ∧ System.iterate joinStep y j = z ∧
        Multi x z ∧ Multi y z) := by
  refine ⟨effective,legal,cofinal,fun x y e => ?_⟩
  obtain ⟨i,j,h⟩ := meets x y e
  exact ⟨i,j,_,h,rfl,h ▸ orbitRed legal x i,orbitRed legal y j⟩

end FrontierResearch.Layers
