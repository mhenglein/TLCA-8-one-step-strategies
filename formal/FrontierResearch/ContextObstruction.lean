import FrontierResearch.ContextPrefix

/-! A failure forces a finite weak head prefix at every member of the class, including nonrecurrent ancestors. The bound depends on that member. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open DirectedReturn

theorem Sources.limited (a : Recurrent G x) (h : Sources x) (r : Same G x u) :
    Limited u := by
  obtain ⟨m,f⟩ := h
  let P := fun z n => G.Red x z → ∃ i v, i ≤ n ∧ Walk i u v ∧ Path Inner v z
  have b (z) : ∃ n, P z n := by
    by_cases e : G.Red x z
    · obtain ⟨v,w,j⟩ := standard ((reaches G a (sym G r)).trans e)
      obtain ⟨i,q⟩ := ReturnHead.length w
      exact ⟨i,fun _ => ⟨_,_,Nat.le_refl _,q,j⟩⟩
    exact ⟨0,fun g => (e g).elim⟩
  have g (z i j) (e : i ≤ j) (k : P z i) : P z j := by
    intro q
    obtain ⟨_,_,d,w,h⟩ := k q
    exact ⟨_,_,Nat.le_trans d e,w,h⟩
  obtain ⟨n,q⟩ := overList m P g b
  refine ⟨n,fun t e => ?_⟩
  obtain ⟨z,l,c,j⟩ := f t ⟨tr G r e.1,e.2⟩
  obtain ⟨i,v,d,w,o⟩ := q _ l c
  exact ⟨i,v,d,w,o.trans j⟩

theorem necessary (a : Recurrent G x) (b : ¬ EscapeAt x) :
    (∀ u, Same G x u → Limited u) ∧ (Drifts x → ∃ l, Traps x l) := by
  have h := fun d => trapped a d b
  refine ⟨?_,h⟩
  have c : Sources x := by
    by_cases d : Drifts x
    · obtain ⟨l,e⟩ := h d
      exact collected a d e.caught
    exact finiteHead d
  exact fun _ r => c.limited a r

def Test (x : Tm) := ReturnHead.Remaining x ∧
  (∀ u, Same G x u → Limited u) ∧ (Drifts x → ∃ l, Traps x l)

theorem criterion : EscapeCondition ↔
    ∀ b a, let x := (lam b) ⬝ a
           Closed x → Periodic x → Infinite x → Test x → EscapeAt x := by
  refine ⟨fun h _ _ _ _ d _ => h _ d,fun h => ReturnHead.criterion.mpr ?_⟩
  intro b a _ c p d t
  apply Classical.byContradiction
  exact fun n => n (h b a c p d ⟨t,necessary p.recurs n⟩)

theorem obstruction (n : ¬ ProtectBeta.Goal) :
    ∃ b a, let x := (lam b) ⬝ a
           Closed x ∧ Periodic x ∧ Infinite x ∧ Test x ∧ ¬ EscapeAt x := by
  obtain ⟨b,a,c,p,d,r,k⟩ := ReturnHead.obstruction n
  exact ⟨b,a,c,p,d,⟨r,necessary p.recurs k⟩,k⟩

end FrontierResearch.Context
