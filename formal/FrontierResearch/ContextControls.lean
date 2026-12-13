import FrontierResearch.ContextObstruction

/-! Test capture under a binder, loss of avoidance for small duplicated terms and the two different infinite families. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Clock (I)

/-- A hole below a binder takes the argument supplied by the context. -/
theorem applied : let F := fun t => (lam t) ⬝ I
    Trace F (fun t => beta t I) 1 ∧ Looks (fun t => beta t I) ∧
    beta (var 0) I = I ∧ beta (var 1) I = var 0 := by
  refine ⟨fun v => ⟨.cons (.root _ _) (.nil _),.one ⟨.root _ _,?_⟩⟩,
    fun e => e.sub _,rfl,rfl⟩
  simp only [size]
  omega

/-- The size requirement applies to the copies at both ends. -/
theorem duplicate : Bypass (fun v => v ⬝ v) := by
  refine ⟨fun u => by rw [size]; omega,?_⟩
  intro n u v a b p
  exact (byLeft p a).trans (byRight p b)

def twice := I ⬝ I
def mixed := [I ⬝ twice,twice ⬝ I]

theorem smallCopies : G.Red (twice ⬝ twice) I ∧ ¬ Avoid mixed (twice ⬝ twice) I := by
  have r : Step twice I := .root _ _
  refine ⟨.cons (Ray.edge (.appLeft r)) (.cons (Ray.edge (.appRight r))
    (.one (Ray.edge r))),?_⟩
  intro h
  cases h with
  | cons e p =>
    have b : steps (twice ⬝ twice) = mixed := by decide
    have g : I ∉ mixed := by decide
    have f := (mem_steps_iff_step _ _).mpr (Ray.single e.1)
    rw [b] at f
    cases p with
    | nil => exact g f
    | cons q _ => exact q.2 f

theorem product : let z := point 0 ⬝ point 0
    Infinite z ∧ Wide z ∧ Drifts z ∧ ∀ l, ∃ y, Path Head z y ∧
      ∀ w, Path Head y w → Exit z l w := by
  have a := ReturnHead.product
  have c := (Root.pair ReturnHead.stable (Chain.member 0) (Chain.member 0)).2.recurs
  exact ⟨a.1,a.2.1,a.2.2.1,exit c a.2.2.1⟩

/-- Finite prefixes by themselves do not prevent escape. -/
theorem layers : let z := L ⬝ point 0
    Infinite z ∧ Limited z ∧ ¬ Drifts z ∧ EscapeAt z := by
  have e := Detour.family
  exact ⟨e.1,(finiteHead e.2.2.1).limited wide.2.1.recurs (refl G _),e.2.2⟩

end FrontierResearch.Context
