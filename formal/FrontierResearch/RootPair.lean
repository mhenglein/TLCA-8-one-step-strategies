import FrontierResearch.ClockRange

/-! A single root contraction preserves the whole conversion class while
changing both component classes. Even the endpoints are closed, untagged
proper forks fixed by complete development. -/
namespace FrontierResearch.Root
open Beta Tm DirectedBeta Enumeration
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

-- Each extra unused binder delays exposure of I by one round.
def D₁ := lam I
def D₂ := lam D₁
def D₃ := lam D₂
def V := lam (lam (lam (var 2 ⬝ I ⬝ I ⬝ I ⬝ (var 0 ⬝ (var 1 ⬝ var 2 ⬝ var 1)))))
def T := V ⬝ D₃ ⬝ V
def Z := lam (D₂ ⬝ I ⬝ I ⬝ (var 0 ⬝ T))
def A := star Z
def F := lam (I ⬝ (var 0 ⬝ Z))
def X := F ⬝ A
def Y := I ⬝ (A ⬝ Z)

/-- In the second round, the head in b D₃ b is still a variable
when we develop under the binder. Substitution restores T. -/
theorem delay :
    star (star T) = Z ∧ star A = F ∧ star F = lam (var 0 ⬝ A) ∧
    star (A ⬝ Z) = Y ∧ star X = X ∧ star Y = Y :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem root : Step X Y := .root _ _

theorem forks : Proper.Fork X ∧ Proper.Fork Y := by
  have a : Step X (lam (var 0 ⬝ Z) ⬝ A) := .appLeft (.lam (.root _ _))
  have b : Step Y (A ⬝ Z) := .root _ _
  have c : Step Y (I ⬝ (D₁ ⬝ I ⬝ (Z ⬝ star T))) := .appRight (.root _ _)
  exact ⟨⟨_,_,⟨root,by decide⟩,⟨a,by decide⟩,by decide⟩,
    ⟨_,_,⟨b,by decide⟩,⟨c,by decide⟩,by decide⟩⟩

/-- The body of the developed function keeps its head application. -/
theorem left : ¬ Converts F I := by
  intro h
  have p : Converts F (lam (var 0 ⬝ A)) :=
    converted (par_imp_multi (par_star (par_refl F)))
  have r : RecurrentTerm I := (certificate _).mpr (.refl _)
  obtain ⟨_,e,m⟩ := Diagonal.unLam (Proper.reaches r ((graph.reverse p).trans h))
  have head {t} (u : Multi (var 0 ⬝ A) t) : ∃ z, t = var 0 ⬝ z := by
    induction u with
    | refl => exact ⟨_,rfl⟩
    | tail _ s ih =>
      obtain ⟨_,rfl⟩ := ih
      cases s with
      | appLeft k => cases k
      | appRight => exact ⟨_,rfl⟩
  obtain ⟨_,rfl⟩ := head m
  cases e

/-- A lambda cannot reach the recurrent application Y. -/
theorem right : ¬ Converts A (A ⬝ Z) := by
  intro h
  have p : Converts (A ⬝ Z) Y :=
    converted (par_imp_multi (par_star (par_refl (A ⬝ Z))))
  have r : RecurrentTerm Y := (certificate _).mpr (.refl _)
  obtain ⟨_,e,_⟩ := Diagonal.unLam (Proper.reaches r (h.trans p))
  cases e

theorem counterexample :
    Proper.Pair X Y ∧ star X = X ∧ star Y = Y ∧
    ¬ Clock.Tagged X ∧ ¬ Clock.Tagged Y ∧ Step X Y ∧ Converts X Y ∧
    ¬ Converts F I ∧ ¬ Converts A (A ⬝ Z) := by
  have x : RecurrentTerm X := (certificate _).mpr (.refl _)
  have y : RecurrentTerm Y := (certificate _).mpr (.refl _)
  letI := ClosedVariants.Restricted.closedDec 0 X
  letI := ClosedVariants.Restricted.closedDec 0 Y
  exact ⟨⟨by decide,by decide,x,y,forks.1,forks.2,by decide⟩,rfl,rfl,
    Clock.outside x,Clock.outside y,root,converted (.tail (.refl _) root),left,right⟩

end FrontierResearch.Root
