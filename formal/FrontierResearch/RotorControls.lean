import FrontierResearch.RotorResult
import FrontierResearch.ProperExamples
import FrontierResearch.OriginLimit

/-! Both answers occur on actual images. The second pair tests
unequal variable indices under the new binders. -/
namespace FrontierResearch.Rotor
open Beta Tm Strategy Proper Diagonal Block

/-- A step may lose the only marker, create two copies, or move
one under a new binder. Recurrence prevents the first loss. -/
theorem slots :
    let i := Clock.I
    let s := mark i
    Step (app (lam i) s) i ∧
    Step (app (lam (app (var 0) (var 0))) s) (app s s) ∧
    Step (app (lam (lam (var 1))) s) (lam (app (var 1) i)) ∧
    ¬ DirectedBeta.RecurrentTerm (app (lam i) s) := by
  have e : Step (app (lam Clock.I) (mark Clock.I)) Clock.I := .root _ _
  refine ⟨e,.root _ _,.root _ _,fun h => ?_⟩
  obtain ⟨_,bad,_⟩ := Diagonal.unLam (h _ (.tail (.refl _) e))
  contradiction

theorem twoSlots :
    Static (wrapAll Examples.a 0 1) ∧ Static (wrapAll Examples.b 0 1) ∧
    Converts (wrapAll Examples.a 0 1) (wrapAll Examples.b 0 1) := by
  have a := Examples.closed.1
  have b := Examples.closed.2
  exact ⟨valid _ ((least _ _).mp a) rfl,valid _ ((least _ _).mp b) rfl,
    (closeConv 1).mpr (preserve _ (Enumeration.converted (.tail (.refl _) Examples.left)))⟩

theorem openIndices :
    Static (wrapAll (var 0) 3 5) ∧ Static (wrapAll (var 1) 3 5) ∧
    ¬ Converts (wrapAll (var 0) 3 5) (wrapAll (var 1) 3 5) := by
  obtain ⟨a,b,e⟩ := reduction (x := var 0) (y := var 1) (k := 1) (l := 2) rfl rfl
  refine ⟨a,b,fun h => ?_⟩
  have p := Proper.reaches (y := var 1) ((DirectedBeta.certificate _).mpr (.refl _)) (e.mp h)
  have z {i j : Nat} (m : Multi (var i) (var j)) : i = j := by
    suffices ∀ t, Multi (var i) t → t = var i from (Tm.var.inj (this _ m)).symm
    intro t u
    induction u with
    | refl => rfl
    | tail _ d ih => rw [ih] at d; cases d
  exact Nat.zero_ne_one (z p)

theorem manySlots :
    Static (wrapAll Peak.six 0 47) ∧ Static (wrapAll Peak.eight 0 47) := by
  obtain ⟨r,s⟩ := synchronize (x := Peak.six) (y := Peak.eight) (k := 5) (l := 7) rfl rfl
  exact ⟨valid _ (by decide) r,valid _ (by decide) s⟩

end FrontierResearch.Rotor
