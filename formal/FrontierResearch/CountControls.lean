import FrontierResearch.CountExamples

/-! A nonrepeating weak head path need not enter the recurrent
component. The obstruction already occurs with a periodic root redex
and infinitely many periodic targets in the class. -/
namespace FrontierResearch.Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

open Diagonal DirectedReturn
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

def R := lam (lam (var 1 ⬝ var 1 ⬝ (I ⬝ var 0)))
def K := lam (R ⬝ R ⬝ (I ⬝ var 0))

theorem cycle (a) : ¬ Drifts (L ⬝ a) := by
  intro d
  obtain ⟨u,r,h⟩ := d [L ⬝ a,W ⬝ W ⬝ a]
  have m : u = L ⬝ a ∨ u = W ⬝ W ⬝ a := by
    apply r.snocInd (motive := fun t => t = L ⬝ a ∨ t = W ⬝ W ⬝ a) (.inl rfl)
    rintro _ _ _ (rfl|rfl) e
    · exact .inr (e.unique (.root _ _))
    exact .inl (e.unique (.left (.root _ _)))
  exact h _ (by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact m) (.nil _)

theorem growHead (a) : Unbounded (R ⬝ R ⬝ a) := by
  have g (n : Nat) : ∃ t, Path Head (R ⬝ R ⬝ a) (R ⬝ R ⬝ t) ∧ n ≤ size t := by
    induction n with
    | zero => exact ⟨_,.nil _,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t,p,k⟩ := ih
      have s : Head (R ⬝ R ⬝ t) (K ⬝ t) := .left (.root _ _)
      exact ⟨I ⬝ t,p.trans (.cons s (.one (.root _ _))),by rw [size]; omega⟩
  intro l
  have b : ∃ n, ∀ t ∈ l, size t ≤ n := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons x l ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨n+size x,fun t m => ?_⟩
      rcases List.mem_cons.mp m with rfl|i
      · omega
      exact Nat.le_trans (h t i) (by omega)
  obtain ⟨n,h⟩ := b
  obtain ⟨t,p,k⟩ := g n
  refine ⟨_,p,fun i => ?_⟩
  have d := h _ i
  rw [size] at d
  omega

theorem erase (a) : G.Red (R ⬝ R ⬝ a) (L ⬝ a) := by
  have e : Step R W := .lam (.lam (.appRight (.root _ _)))
  exact .cons (Ray.edge (.appLeft (.appLeft e))) (.cons (Ray.edge (.appLeft (.appRight e)))
    (.one (Ray.edge (.appLeft (.root _ _)))))

theorem transient (a) (r : Path Head (R ⬝ R ⬝ a) u) : ¬ Recurrent G u := by
  intro q
  have b := tr G (sym G (down G (erase a))) (down G (headRed r))
  exact cycle a (transport (reaches G q b) (drift (forward (growHead a) r))).1

theorem control :
    ∃ s t, Closed s ∧ Drifts s ∧ G.Red s t ∧ Periodic t ∧ Infinite t ∧ ¬ Drifts t ∧
      ∀ v, Path Head s v → ¬ Recurrent G v := by
  refine ⟨_,_,(Proper.least (R ⬝ R ⬝ point 0) _).mpr (by decide),drift (growHead _),
    erase _,wide.2.1,?_,cycle _,fun _ => transient _⟩
  intro l
  obtain ⟨t,r,p,k⟩ := wide.2.2 l
  exact ⟨t,down G (insideRed r),p,k⟩

end FrontierResearch.Count
