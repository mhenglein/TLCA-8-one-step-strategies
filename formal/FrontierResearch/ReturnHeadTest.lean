import FrontierResearch.ReturnHeadProduct

/-! Remaining tests for finite avoidance. One must still consider
repetition of weak head positions, or infinitely many periodic weak
head predecessors of a fixed reduct. Neither is a disproof. -/
namespace FrontierResearch.ReturnHead
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage targets develops)
open LiftHead (Walk)
variable {x y z t u v : Tm} {n i k : Nat} {l : List Tm}

open DirectedReturn Diagonal

def Remaining (x : Tm) :=
  (∃ u, G.Red x u ∧ Closed u ∧ Recurrent G u ∧ Wide u) ∧
  (Drifts x → ∃ v, G.Red x v ∧ Many v) ∧
  ∀ a, ¬ Same G x (app L a)

theorem necessary (c : Closed x) (p : Periodic x) (d : Infinite x)
    (b : ¬ EscapeAt x) : Remaining x := by
  refine ⟨?_,?_,fun a e => b (Root.earlier (Detour.escapeAt (Root.more d e)) e)⟩
  · apply Classical.byContradiction
    intro no
    exact b (LiftHead.escapeAt d (fun u r g =>
      no ⟨u,r,Seal.within c r,hereditary G p.recurs r,g⟩))
  · intro h
    apply Classical.byContradiction
    intro no
    exact b (escapeAt d h p.recurs (fun v r g => no ⟨v,r,g⟩))

theorem criterion : EscapeCondition ↔
    ∀ b a, let x := app (lam b) a
           Closed x → Periodic x → Infinite x → Remaining x → EscapeAt x := by
  refine ⟨fun h _ _ _ _ d _ => h _ d,fun h => Seal.criterion.mpr ?_⟩
  intro b a c p d
  apply Classical.byContradiction
  exact fun n => n (h b a c p d (necessary c p d n))

theorem obstruction (n : ¬ ProtectBeta.Goal) :
    ∃ b a, let x := app (lam b) a
           Closed x ∧ Periodic x ∧ Infinite x ∧ Remaining x ∧ ¬ EscapeAt x := by
  obtain ⟨b,a,h,p,d,k⟩ := Seal.obstruction n
  exact ⟨b,a,h,p,d,necessary h p d k,k⟩

end FrontierResearch.ReturnHead
