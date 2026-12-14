import FrontierResearch.SeparatorLevel

/-! Return to arbitrary finite deletions. Only the reverse direction
uses the reduction to caught classes with a closed member. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Diagonal (size Closed)
open Sources (Many)
open Count (Caught)
open Ends.Root (Member)
open Context (High)
variable {x y z u v a b s t : Tm} {n : Nat} {d : List (Tm × Tm)}
open Origins (Active Pair)
variable {l : List Tm}

theorem select (m : Most x (Large n)) (a : Active x l z) :
    ∃ s, Same G x s ∧ Large n s ∧ Avoid l s z := by
  obtain ⟨j,h⟩ := m
  obtain ⟨s,g,i,r⟩ := a j
  exact ⟨s,g.1,h _ i g.1 g.2,r.toOrigin⟩

theorem pairs (h : Test) (c : Closed x) (a : Caught x) : Pair x := by
  intro l z w p q
  obtain ⟨n,k⟩ := Context.limit l
  have m := typical c a n
  obtain ⟨s,e,g,r⟩ := select m p
  obtain ⟨t,f,b,j⟩ := select m q
  obtain ⟨u,i,v,o,y⟩ := levels h c a n s t e f g b l
  have avoid {u v} (h : Way n [] u v) : Avoid l u v :=
    h.map fun _ _ step => ⟨step.1,fun d => Nat.not_lt_of_le step.2.1 (k _ d)⟩
  exact ⟨u,⟨tr G e (sym G (down G (red o))),v⟩,i,
    (avoid o).trans r,(avoid y).trans j⟩

theorem escape (h : Test) : EscapeCondition := by
  apply Origins.criterion.mpr
  rintro _ _ c _ _ ⟨_,t⟩
  exact pairs h c t.caught

theorem criterion : EscapeCondition ↔ Test := ⟨required,escape⟩

theorem sufficient (h : Test) : ProtectBeta.Goal :=
  Ends.sufficient (escape h)

end FrontierResearch.Separator
