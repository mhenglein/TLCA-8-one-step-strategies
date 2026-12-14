import FrontierResearch.BoundaryCover

/-! A single candidate suffices. The pair test can allow any periodic common source. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

def AllAt (x : Tm) :=
  ∀ l, Touch x l → ∃ s, Same G x s ∧ Candidate l s ∧
    ∀ t, Same G x t → Candidate l t → Avoid l s t

theorem Live.many (h : Live l v) : Many (Pred l v) := by
  intro d
  obtain ⟨t,i,p,a,b,_,r⟩ := h d
  exact ⟨t,i,p,b,a,r⟩

theorem Candidate.out (a : Candidate l x) : x ∉ l := by
  obtain ⟨_,_,_,r⟩ := a.2.2 []
  exact r.1

/-- Choose a representative before seeing the target, which need not
itself be periodic or lie in the parallel image. -/
theorem simultaneous (h : EscapeAt x) (k : Touch x l) :
    ∃ s, Same G x s ∧ Candidate l s ∧
      ∀ z, Same G x z → Many (Pred l z) → Pred l z s := by
  obtain ⟨u,e,p,f,s,j,r⟩ := Ends.choose h l (typical k)
  refine ⟨s,tr G e (sym G r.same),j,fun t a b => ?_⟩
  have m := Sources.hit p f a b
  exact ⟨j.2.1,j.out,m.2.2.1,r.2.2.1.trans m.2.2.2⟩

theorem oneSource (h : EscapeAt x) : AllAt x := by
  intro l k
  obtain ⟨s,e,p,f⟩ := simultaneous h k
  exact ⟨s,e,p,fun t a b => (f t a b.2.2.many).2.2.2⟩

theorem ofAll (g : Infinite x) (h : AllAt x) : EscapeAt x := by
  intro l
  by_cases k : Touch x l
  · obtain ⟨s,e,a,f⟩ := h l k
    obtain ⟨d,j⟩ := typical k
    refine ⟨s,e,a.2.1,a.out,d,fun t i b p => ?_⟩
    obtain ⟨v,q,r⟩ := j t i b p
    exact (f v (tr G b (sym G r.same)) q).trans r.2.2.1
  obtain ⟨s,e,p,_⟩ := g []
  exact ⟨s,e,p,out (clearOfMiss k ⟨e,p⟩ 0),[],
    fun _ _ b q => (miss k ⟨e,p⟩ ⟨b,q⟩).2.2.1⟩

theorem localCriterion (g : Infinite x) : EscapeAt x ↔ AllAt x :=
  ⟨oneSource,ofAll g⟩

end FrontierResearch.Boundary
