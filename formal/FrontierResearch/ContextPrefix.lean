import FrontierResearch.ContextAccess

/-! A finite set of internal sources for periodic targets, obtained from the last possible visits in the cycle lifting argument. -/
namespace FrontierResearch.Context
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open LiftHead (Walk)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Ray (stage develops targets)
open Phase (wave)

open DirectedReturn LiftHead

def Limited (x : Tm) :=
  ∃ n, ∀ t, Root.Member x t → ∃ i z, i ≤ n ∧ Walk i x z ∧ Path Inner z t

theorem gather (l : List Tm) (P : Tm → Tm → Prop)
    (h : ∀ v, ∃ m : List Tm, ∀ z, P v z → z ∈ m) :
    ∃ m : List Tm, ∀ v ∈ l, ∀ z, P v z → z ∈ m := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x l ih =>
    obtain ⟨k,b⟩ := h x
    obtain ⟨m,o⟩ := ih
    refine ⟨k++m,fun v a z e => List.mem_append.mpr ?_⟩
    rcases List.mem_cons.mp a with rfl|i
    · exact .inl (b _ e)
    exact .inr (o _ i _ e)

def Sources (x : Tm) :=
  ∃ m : List Tm, ∀ t, Root.Member x t →
    ∃ z ∈ m, G.Red x z ∧ Path Inner z t

theorem finiteHead (d : ¬ Drifts x) : Sources x := by
  have h : ∃ l : List Tm, ∀ u, Path Head x u → u ∈ l := by
    apply Classical.byContradiction
    intro e
    apply d
    apply drift
    intro l
    apply Classical.byContradiction
    intro q
    exact e ⟨l,fun u w => Classical.byContradiction fun g => q ⟨u,w,g⟩⟩
  obtain ⟨l,f⟩ := h
  refine ⟨l,fun t j => ?_⟩
  obtain ⟨z,r,k⟩ := standard (reaches G j.2.recurs j.1)
  exact ⟨z,f _ r,headRed r,k⟩

theorem collected (a : Recurrent G x) (d : Drifts x) (h : Caught x) : Sources x := by
  obtain ⟨l,j⟩ := h
  let P := fun v z => G.Red x v ∧ Path Head v z ∧ ¬ Miss l z
  have g : ∀ v, ∃ m : List Tm, ∀ z, P v z → z ∈ m := by
    intro v
    by_cases e : G.Red x v
    · obtain ⟨m,b⟩ := prior (transport (reaches G a (sym G (down G e))) d).1 l
      exact ⟨m,fun _ s => b _ s.2.1 s.2.2⟩
    exact ⟨[],fun _ s => (e s.1).elim⟩
  obtain ⟨m,b⟩ := gather (l.flatMap targets) P g
  refine ⟨m,?_⟩
  rintro t ⟨u,k,p⟩
  have r := reaches G (show Periodic t from ⟨k,p⟩).recurs u
  have f (i) : Drifts (stage t i) :=
    (transport (reaches G a (sym G (down G (r.trans (develops t i))))) d).1
  have o (i) : ¬ Miss l (stage t i) := by
    intro q
    obtain ⟨_,w,y⟩ := j _ ⟨tr G u (down G (develops t i)),k,Phase.shift p i⟩
    exact q _ w y
  obtain ⟨s,w,e,z,⟨v,c,y⟩,m',q⟩ := crossing p r f o
  have v' := e.trans (toPath (par_imp_multi c))
  exact ⟨z,b v (List.mem_flatMap.mpr ⟨s,w,Ray.finite c⟩) z ⟨v',y,m'⟩,
    v'.trans (headRed y),q⟩

end FrontierResearch.Context
