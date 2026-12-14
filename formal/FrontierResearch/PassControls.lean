import FrontierResearch.PassCriterion

/-! One passage is insufficient. Without uniqueness a second occurrence can already be applied. A periodic point can also have a transient weak head prefix. -/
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

open Clock (I)
def applied := var 0 ⬝ I
def brief := lam applied ⬝ var 0

theorem done (e : Step applied y) : False :=
  List.not_mem_nil (show y ∈ [] from (mem_steps_iff_step _ _).mpr e)

theorem lost : ¬ Slot 0 applied := by
  intro h
  exact ((Regular.parts (show Regular 0 applied from .inl h)).2.2) rfl

theorem onceOnly :
    Linear 0 brief ∧ Visit 0 brief ∧ ¬ Often 0 brief ∧ Head brief applied ∧
    ¬ Slot 0 applied ∧ Step (fill 0 I applied) I ∧
    (∀ t, ¬ Step applied t) ∧ (∀ t, ¬ Step I t) := by
  have e : Head brief applied := .root _ _
  refine ⟨?_,.root _,?_,e,lost,.root _ _,fun _ => done,fun y h =>
    List.not_mem_nil (show y ∈ [] from (mem_steps_iff_step _ _).mpr h)⟩
  · intro y r
    have u : y = brief ∨ y = applied := by
      apply r.snocInd (motive := fun z => z = brief ∨ z = applied) (.inl rfl)
      rintro _ v _ (rfl|rfl) j
      · exact .inr (List.mem_singleton.mp (show v ∈ [applied] from
          (mem_steps_iff_step _ _).mpr (Ray.single j)))
      exact (done (Ray.single j)).elim
    rcases u with rfl|rfl
    · exact ⟨_,.right ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩ (One.start _)⟩
    exact ⟨_,.left (One.start _) (Nat.zero_lt_succ _)⟩
  intro h
  obtain ⟨u,p,g⟩ := h _ (.one e)
  obtain ⟨v,j⟩ := g.next
  cases p with
  | nil => exact done j.step
  | cons d _ => exact done d.step

theorem twice : Often 0 (Cycle.first ⬝ applied) ∧ ¬ Linear 0 (Cycle.first ⬝ applied) ∧
    ¬ Slot 0 (Cycle.first ⬝ applied) := by
  have l : ¬ ClosedAt 0 Cycle.first := (show Visit 0 Cycle.first from .left (.root _)).openTerm
  have r : ¬ ClosedAt 0 applied := fun h => Nat.lt_irrefl _ h.1
  refine ⟨?_,fun h => ?_,fun p => ?_⟩
  · intro y a
    have f : y = Cycle.first ⬝ applied ∨ y = Cycle.second ⬝ applied := by
      apply a.snocInd (motive := fun z =>
        z = Cycle.first ⬝ applied ∨ z = Cycle.second ⬝ applied) (.inl rfl)
      rintro _ _ _ (rfl|rfl) e
      · exact .inr (e.unique (.left Cycle.forward))
      exact .inl (e.unique (.left Cycle.backward))
    rcases f with rfl|rfl
    · exact ⟨_,.nil _,.left (.left (.root _))⟩
    exact ⟨_,.one (.left Cycle.backward),.left (.left (.root _))⟩
  · exact (h _ (.nil _)).parts.elim (fun i => r i.2) (fun i => l i.1)
  cases p with
  | left _ _ c => exact r c
  | right c _ => exact l c

theorem transient :
    Periodic (I ⬝ Clock.H) ∧ Head (I ⬝ Clock.H) Clock.H ∧
    (∀ y, Path Head Clock.H y → y ≠ I ⬝ Clock.H) := by
  refine ⟨⟨0,rfl⟩,.root _ _,fun y r => ?_⟩
  have h : y = Clock.H ∨ y = I ⬝ Clock.G ∨ y = Clock.G := by
    apply r.snocInd (motive := fun z => z = Clock.H ∨ z = I ⬝ Clock.G ∨ z = Clock.G) (.inl rfl)
    rintro _ _ _ (rfl|rfl|rfl) e
    · exact .inr (.inl (e.unique (.root _ _)))
    · exact .inr (.inr (e.unique (.root _ _)))
    exact .inl (e.unique (.left (.root _ _)))
  rcases h with rfl|rfl|rfl <;> decide

end FrontierResearch.Passage
