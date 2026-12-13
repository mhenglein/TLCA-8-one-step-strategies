import FrontierResearch.StrictProgram
import FrontierResearch.AbstractExamples
import FrontierResearch.Contractions

/-! Positive examples and the exact failure of universal extendibility in beta. -/
namespace FrontierResearch.StrictExamples
open Cofinal Escape Strict StrictSchedule Strategy Rewriting Beta Diagonal Boxes

theorem downward : ∃ f, Total f ∧ Directed descend f := by
  refine simple (fun x => .inr ⟨0,zero x,?_⟩) ⟨descent.effective,Eff.C.const _ 0⟩
    Eff.Covered.nums descent.onto
  intro u h
  cases h with
  | nil => rfl
  | cons e _ => exact (List.not_mem_nil e).elim

/-- The fixed closed term from the diagonal argument satisfies escape. -/
theorem escapesB : Escapes betaSystem B := by
  intro u r
  obtain ⟨a,rfl,h⟩ := unLam (ofPath r)
  obtain ⟨i,rfl⟩ := Boxes.reduct (i := 0) (k := 0) h
  have next : Step (tail 0 i) (tail 0 (i+1)) :=
    (mem_steps_iff_step _ _).mp (by rw [only]; exact List.mem_cons_self)
  refine ⟨_,toPath (.tail (.refl _) (.lam next)),?_⟩
  intro back
  obtain ⟨w,e,j⟩ := unLam (ofPath back)
  have eq := Tm.lam.inj e
  subst w
  have absurd := ClosedVariants.growsAlong j (tailReach (i+1))
  change 1 + size (tail 0 i) + 1 ≤ size (tail 0 i) at absurd
  omega

def locks : Table Tm := [(X,X),(Y,Y)]

theorem valid : betaSystem.Valid locks := by
  have x : betaSystem.Edge X X := by
    change X ∈ steps X
    rw [four.1]
    exact List.mem_cons_self
  have y : betaSystem.Edge Y Y := by
    change Y ∈ steps Y
    rw [four.2.1]
    exact List.mem_cons_self
  intro u v h
  simp [Fixed,locks] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨x,by simp [Fixed,locks]; grind⟩
  · exact ⟨y,by simp [Fixed,locks]; grind⟩

theorem safe : betaSystem.Safe locks := by
  intro u v h
  have m : u ∈ cone := by
    simp [Fixed,locks] at h
    simp [cone]
    grind
  have d : Multi u (betaSystem.dev u) := ofPath (betaSystem.develops u)
  exact ⟨u,.nil _,toPath (Strategy.trans (returns (toCone m d)) (fromX m))⟩

theorem locked {q : Table Tm} {x z} (v : betaSystem.Valid q) (e : Fixed q x x)
    (p : Path (Fixed q) x z) : z = x := by
  apply p.snocInd (motive := fun t => t = x) rfl
  rintro _ _ _ rfl h
  exact (v _ _ e).2 _ h

/-- This rules out applying the universal safe-table extension theorem to
beta. It leaves open constructions that maintain a stronger invariant. -/
theorem blocked : ¬ Pairable betaSystem := by
  intro h
  have m : betaSystem.Meets betaSystem.Edge X Y :=
    ⟨Y,toPath (.tail (.refl _) xy),.nil _⟩
  obtain ⟨q,k,v,_,z,u,w⟩ := h valid safe m
  have a : z = X := locked v (k (by simp [locks])) u
  have b : z = Y := locked v (k (by simp [locks])) w
  exact (by decide : X ≠ Y) (a.symm.trans b)

end FrontierResearch.StrictExamples
