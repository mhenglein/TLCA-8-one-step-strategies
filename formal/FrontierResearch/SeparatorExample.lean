import FrontierResearch.SeparatorCriterion
import FrontierResearch.ForcedExample

/-! A forced growth step with genuinely infinite returns above its
source. A common predecessor can avoid the entire forced suffix. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}
namespace Example
open Forced (U B E K hit layers point closedU closedK closedLayers)
local infixl:70 " ⬝ " => Tm.app

abbrev start := U 0 0 ⬝ K 0
abbrev finish := hit 0
abbrev stack (i : Nat) := point 0 i 2
abbrev cut := [(start,finish)]

theorem crossing : Rise 35 start finish :=
  ⟨⟨closedU _ _,closedK _⟩,rfl,.appLeft (Forced.final 0).head.step,by decide⟩

theorem cutOK : Cut 35 cut := by
  intro e i
  cases List.mem_singleton.mp i
  exact crossing

theorem forced : ¬ Way 35 cut start finish := by
  intro r
  cases r with
  | cons e _ =>
    have j := ((Forced.final 0).left (Forced.normalK 0)).only (Ray.single e.1)
    exact e.2.2 (List.mem_singleton.mpr (congrArg (Prod.mk start) j))

theorem grow (i) : High 36 (stack i) (stack (i+1)) := by
  have lift (k) : High 30 (layers 0 (k+1) (B 0)) (layers 0 (k+2) (B 0)) := by
    induction k with
    | zero =>
      have a := (Forced.earlier 0 1).head.step
      have b := (Forced.earlier 0 0).head.step
      have c := (Forced.final 0).head.step
      exact .cons ⟨Ray.edge (.lam (.appRight a)),by decide⟩
        (.cons ⟨Ray.edge (.lam (.appRight b)),by decide⟩
          (.one ⟨Ray.edge (.lam (.appRight c)),by decide⟩))
    | succ k ih =>
      exact ih.mapSize (E 0) (fun h => .lam (.appRight h)) (fun _ => by rw [E,size,size]; omega)
  suffices ∀ a b, High 30 a b → High 36 (a ⬝ K 0) (b ⬝ K 0) from this _ _ (lift i)
  intro a b p
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons ⟨Ray.edge (.appLeft (Ray.single e.1)),by
      rw [size,show size (K 0) = 5 by rfl]; have := e.2; omega⟩ ih

theorem back (i) : High 36 (stack (i+1)) (stack i) := by
  have k := (Forced.bounds 0 (i+1) (B 0)).2
  have h : 36 ≤ size (layers 0 (i+1) (B 0)) := Nat.le_trans (by decide) k
  exact Forced.peel (closedLayers (closedU 0 2) 0 (i+1)) h 0 1

theorem live (i) : Large 35 (stack i) := by
  have k := (Forced.bounds 0 (i+1) (B 0)).2
  refine ⟨⟨closedLayers (closedU _ _) _ _,closedK _⟩,
    (Forced.member (m := 0) (Nat.le_refl 2) i).2,?_,fun l => ?_⟩
  · have b : 36 ≤ size (layers 0 (i+1) (B 0)) := Nat.le_trans (by decide) k
    change 35 < size (layers 0 (i+1) (B 0) ⬝ K 0)
    rw [size]; omega
  obtain ⟨n,b⟩ := Context.limit l
  have r (j) : High 36 (stack i) (stack (i+j)) ∧ High 36 (stack (i+j)) (stack i) := by
    induction j with
    | zero => exact ⟨.nil _,.nil _⟩
    | succ j ih => exact ⟨ih.1.trans (grow _),(back _).trans ih.2⟩
  exact ⟨stack (i+n),fun m => Nat.not_lt_of_ge
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt (Forced.large 0 (i+n) 2))) (b _ m),
    (Forced.member (m := 0) (Nat.le_refl 2) (i+n)).2,r n⟩

theorem enter : Way 35 cut finish start := by
  have r : High 36 finish start :=
    (Forced.peel (closedU 0 2) (by decide) 0 1).trans
      (.cons ⟨Ray.edge (.appLeft (Forced.earlier 0 1).head.step),by decide⟩
        (.one ⟨Ray.edge (.appLeft (Forced.earlier 0 0).head.step),by decide⟩))
  exact strictPath cutOK r

theorem control :
    Cut 35 cut ∧ (start,finish) ∈ cut ∧ Copies start finish ∧
    Large 35 (stack 1) ∧ Large 35 finish ∧ stack 1 ≠ finish ∧
    Way 35 cut (stack 1) start ∧ Way 35 cut finish finish ∧
    ¬ Way 35 cut start finish ∧ Common 35 cut (stack 1) finish := by
  have r := strictPath cutOK (back 0)
  exact ⟨cutOK,.head _,grows crossing.2.2.1 (by decide),live 1,live 0,by decide,
    r.trans enter,.nil _,forced,largePath cutOK (live 1) r⟩

end Example
end FrontierResearch.Separator
