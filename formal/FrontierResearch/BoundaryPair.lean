import FrontierResearch.BoundaryCriterion

/-! Pairwise access suffices class by class, without an assumption about weak head paths. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

def Eligible (x : Tm) (l : List Tm) (v : Tm) := Same G x v ∧ Candidate l v

def PairAt (x : Tm) := ∀ l s t, Eligible x l s → Eligible x l t →
  ∃ u, Pred l s u ∧ Pred l t u

theorem required (h : EscapeAt x) : PairAt x := by
  intro d s t a b
  obtain ⟨u,_,p,r⟩ := h d
  exact ⟨u,Sources.hit p r a.1 a.2.2.2.many,Sources.hit p r b.1 b.2.2.2.many⟩

theorem Eligible.touch (a : Eligible x l s) : Touch x l :=
  ⟨s,⟨a.1,a.2.2.1⟩,a.2.1⟩

theorem Eligible.refine (a : Eligible x l s) (d : List Tm) :
    ∃ v, Eligible x (l ++ d) v ∧ Avoid l v s := by
  have k : Touch x (l ++ d) := by
    obtain ⟨u,m,i⟩ := a.touch
    obtain ⟨w,j,p⟩ := inImage.mp i
    exact ⟨u,m,inImage.mpr ⟨w,List.mem_append.mpr (.inl j),p⟩⟩
  obtain ⟨b,f⟩ := typical k
  obtain ⟨t,i,p⟩ := a.2.2.2.many b
  have e := tr G a.1 (sym G p.same)
  obtain ⟨v,c,r⟩ := f t i e p.1
  exact ⟨v,⟨tr G e (sym G r.same),c⟩,(Origins.relax r.2.2.1).trans p.2.2.2⟩

/-- Test after excluding the old exceptions. The common source
is then represented by an eligible point of the original image. -/
theorem combine (h : PairAt x) (a : Eligible x l s) (b : Eligible x l t) :
    ∃ v, Eligible x l v ∧ Avoid l v s ∧ Avoid l v t := by
  obtain ⟨d,f⟩ := typical a.touch
  obtain ⟨u,p,r⟩ := a.refine d
  obtain ⟨w,q,k⟩ := b.refine d
  obtain ⟨y,m,j⟩ := h _ _ _ p q
  have e := tr G p.1 (sym G m.same)
  obtain ⟨v,c,g⟩ := f y (fun i => m.2.1 (List.mem_append.mpr (.inr i))) e m.1
  exact ⟨v,⟨tr G e (sym G g.same),c⟩,g.2.2.1.trans ((Origins.relax m.2.2.2).trans r),
    g.2.2.1.trans ((Origins.relax j.2.2.2).trans k)⟩

theorem collect (h : PairAt x) (a : Eligible x l s) (d : List Tm) :
    ∃ v, Eligible x l v ∧ ∀ u ∈ d, Eligible x l u → Avoid l v u := by
  induction d with
  | nil => exact ⟨_,a,by simp⟩
  | cons u d ih =>
    obtain ⟨v,p,f⟩ := ih
    by_cases b : Eligible x l u
    · obtain ⟨w,c,r,q⟩ := combine h p b
      refine ⟨w,c,fun z i e => ?_⟩
      rcases List.mem_cons.mp i with rfl|j
      · exact q
      exact r.trans (f z j e)
    exact ⟨v,p,fun z i e => f z ((List.mem_cons.mp i).resolve_left (fun j => b (j ▸ e))) e⟩

theorem allOfPairs (g : Infinite x) (h : PairAt x) : AllAt x := by
  intro l k
  obtain ⟨d,f⟩ := typical k
  obtain ⟨t,e,p,i⟩ := g d
  obtain ⟨s,c,r⟩ := f t i e p
  have a : Eligible x l s := ⟨tr G e (sym G r.same),c⟩
  obtain ⟨v,b,q⟩ := collect h a (image l)
  exact ⟨v,b.1,b.2,fun u m j => q u j.1 ⟨m,j⟩⟩

theorem pairCriterion (g : Infinite x) : EscapeAt x ↔ PairAt x :=
  ⟨required,fun h => ofAll g (allOfPairs g h)⟩

theorem criterion : EscapeCondition ↔ ∀ x, PairAt x := by
  refine ⟨?_,fun h x g => (pairCriterion g).mpr (h x)⟩
  intro h x l s t a b
  have g : Infinite x := by
    intro d
    obtain ⟨v,i,p⟩ := a.2.2.2.many d
    exact ⟨v,tr G a.1 (sym G p.same),p.1,i⟩
  exact required (h x g) l s t a b

theorem strategy (h : ∀ x, PairAt x) : ProtectBeta.Goal :=
  Ends.sufficient (criterion.mpr h)

end FrontierResearch.Boundary
