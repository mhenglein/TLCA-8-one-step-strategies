import FrontierResearch.EndChainTail
import FrontierResearch.StrictExamples

/-! Controls for both the table invariant and the geometric premise.
A negative answer would need a finite obstruction in some other class. -/
namespace FrontierResearch.Ends
open Beta Strategy Cofinal Protect Tail Block
open Ray (stage targets Repeats develops)

variable {p q : Table Tm} {x y z u v w t : Tm} {n k : Nat}
open Strict

theorem possible (e : Same G (Block.point 0) x) (h : G.Valid p) (s : G.Safe p)
    (a : Ready p) (b : Same G x y) : Solved p x y := by
  apply infiniteCase (Chain.condition e) h s a b
  intro l
  obtain ⟨t,i,d,n⟩ := Chain.infinite l
  exact ⟨t,tr G (sym G e) i,d,n⟩

theorem inhabited :
    ∃ p, G.Valid p ∧ G.Safe p ∧ Ready p ∧ (∃ v, Fixed p (Block.point 0) v) ∧
      Share (Fixed p) (Block.point 0) (Block.point 1) := by
  obtain ⟨p,b,a,m⟩ := possible (p := []) (refl G _) (by simp [System.Valid,Fixed])
    (by simp [System.Safe,Fixed]) (by simp [Ready]) (Chain.member 1).1
  have j : Chain.middle 0 ∈ G.next (Block.point 0) := Ray.edge (Chain.up 0).1
  exact ⟨p,b.2.1,b.2.2.1,a,b.2.2.2.1.resolve_left
    (fun e => List.not_mem_nil (e ▸ j)),m⟩

theorem rejected :
    G.Valid StrictExamples.locks ∧ G.Safe StrictExamples.locks ∧ ¬ Ready StrictExamples.locks := by
  refine ⟨StrictExamples.valid,StrictExamples.safe,?_⟩
  intro a
  obtain ⟨z,r,s⟩ := meet a (down G (.one (Ray.edge xy)))
  have loop {u v} (f : Fixed StrictExamples.locks u u) (h : Route StrictExamples.locks u v) :
      u = v := by
    apply h.snocInd (motive := fun t => u = t) rfl
    rintro _ _ _ rfl e
    exact e.2 _ f
  have i : X = z := loop (by simp [Fixed,StrictExamples.locks]) r
  have j : Y = z := loop (by simp [Fixed,StrictExamples.locks]) s
  exact (by decide : X ≠ Y) (i.trans j.symm)

theorem obstruction (no : ¬ ProtectBeta.Goal) :
    ∃ x, Infinite x ∧ ¬ Same G (Block.point 0) x ∧
      ∃ l : List Tm, ∀ s, Same G x s → Periodic s → s ∉ l →
        ∀ m : List Tm, ∃ t, Same G x t ∧ Periodic t ∧ t ∉ m ∧ ¬ Avoid l s t := by
  apply Classical.byContradiction
  intro absent
  apply no
  apply sufficient
  intro x h l
  by_cases e : Same G (Block.point 0) x
  · exact Chain.condition e l
  apply Classical.byContradiction
  intro bad
  apply absent
  refine ⟨x,h,e,l,fun s i d k m => ?_⟩
  apply Classical.byContradiction
  intro none
  exact bad ⟨s,i,d,k,m,fun t j u v => Classical.byContradiction fun b =>
    none ⟨t,u,v,j,b⟩⟩

end FrontierResearch.Ends
