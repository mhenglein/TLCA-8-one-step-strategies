import FrontierResearch.NamesChoice

/-! Every class with a finite report gets a name. If the input
test fires too late, descend strictly to an earlier finite report. -/
namespace FrontierResearch.Names
open Beta Tm Strategy Cofinal Protect Block Eff Anchors
open Tail (G dev)
open Ray (stage targets develops)
open Ends (Infinite EscapeAt)
open Ends.Root (Member Stable)

variable {x y z u v t g f b : Tm} {A : Tm → Prop} {l m : List Tm} {i j : Nat}

variable {d : Recognizer A}

theorem earlier (h : (d.check t).test i = true) (n : ¬ Early d t) :
    ∃ j, j < i ∧ ∃ s, t ∈ s ∧ Report s j := by
  apply Classical.byContradiction
  intro no
  exact n ⟨i,h,fun j e s m q a => no ⟨j,List.mem_range.mp e,s,a,m,q⟩⟩

theorem fromReport (a : Roots A) (d : Recognizer A) (i) (h : Report l i)
    (m : x ∈ l) (r : root x = true) : Listed (Merge d) x := by
  induction i using Nat.strongRecOn generalizing l x with
  | ind i ih =>
    by_cases b : ∃ v ∈ l, ∃ j ∈ List.range (i+1), (d.check v).test j = true
    · obtain ⟨v,k,j,w,y⟩ := b
      have e := (members h m v).mp k
      by_cases o : Early d v
      · exact ⟨v,e.1,e.2,.inl o⟩
      obtain ⟨n,g,s,z,f⟩ := earlier y o
      have le := List.mem_range.mp w
      obtain ⟨u,t,p,b⟩ := ih n (by omega) f z (a v ((d.check v).sound j y)).2
      exact ⟨u,tr G e.1 t,p,b⟩
    obtain ⟨t,p⟩ := smallest m r
    obtain ⟨s,q⟩ := (members h m t).mp p.1
    exact ⟨t,s,q,.inr ⟨i,l,h,p,fun v k j u =>
      Bool.eq_false_iff.mpr fun w => b ⟨v,k,j,u,w⟩⟩⟩

def Complete (A : Tm → Prop) :=
  ∀ x, Periodic x → root x = true → ¬ EscapeAt x → Listed A x

theorem mergedComplete (a : Roots A) (d : Recognizer A) (g : Initial A) :
    Complete (Merge d) := by
  intro x p r f
  by_cases u : Infinite x
  · obtain ⟨t,s,q,v⟩ := g x p r u f
    obtain ⟨k,h⟩ := (d.check t).full v
    refine ⟨t,s,q,.inl ⟨k,h _ (Nat.le_refl _),?_⟩⟩
    intro j _ l m c i
    obtain ⟨w,e,b,n⟩ := u l
    exact n ((members ⟨m,c⟩ i w).mpr ⟨tr G (sym G s) e,b⟩)
  obtain ⟨i,l,m,h⟩ := report p u
  exact fromReport a d i h m r

end FrontierResearch.Names
