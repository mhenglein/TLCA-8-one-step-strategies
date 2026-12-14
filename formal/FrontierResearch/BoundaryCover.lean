import FrontierResearch.BoundaryStep

/-! A finite list for every class with a periodic phase in the first image. -/
namespace FrontierResearch.Boundary
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Context (ClearCycle)
open Sources (Many Pred)
open Ends.Root (Member)
variable {x y z w t s u v : Tm} {n : Nat} {l : List Tm}

/-- Some periodic phase of this class lies in the first image.
No test for periodicity of arbitrary inputs is assumed. -/
def Touch (x : Tm) (l : List Tm) := ∃ t, Member x t ∧ t ∈ image l

def Represented (l : List Tm) (t : Tm) :=
  ∃ v ∈ image l, Periodic v ∧ Linked l v t

theorem lastExit (r : Path Phase.Adj s t) (a : Clear l s → Represented l s)
    (b : Clear l t) : Represented l t := by
  induction r with
  | nil => exact a b
  | @cons u v _ e _ ih =>
    apply ih _ b
    intro h
    by_cases p : Clear l u
    · obtain ⟨w,i,q,k⟩ := a p
      exact ⟨w,i,q,k.trans (across e h)⟩
    exact cross e p h

theorem cover (h : Touch x l) (m : Member x t) (b : Clear l t) : Represented l t := by
  obtain ⟨s,k,i⟩ := h
  have r := Phase.exactPath k.2 m.2 (tr G (sym G k.1) m.1)
  exact lastExit r (fun a => (a 0 i).elim) b

theorem clearOfMiss (h : ¬ Touch x l) (m : Member x t) : Clear l t := by
  obtain ⟨k,p⟩ := m.2
  intro i j
  exact h ⟨_,⟨tr G m.1 (down G (Ray.develops _ i)),k,Phase.shift p i⟩,j⟩

theorem miss (h : ¬ Touch x l) (a : Member x s) (b : Member x t) : Linked l s t := by
  have r := Phase.exactPath a.2 b.2 (tr G (sym G a.1) b.1)
  induction r with
  | nil => exact phase a.2 (clearOfMiss h a) 0
  | @cons u v _ e _ ih =>
    have m : Member x v :=
      ⟨tr G a.1 (down G (toPath (par_imp_multi e.2.2))),e.2.1⟩
    exact (across e (clearOfMiss h m)).trans (ih m b)

def Live (l : List Tm) (v : Tm) := Many (fun t => Periodic t ∧ Linked l v t)

def Candidate (l : List Tm) (v : Tm) :=
  v ∈ image l ∧ Periodic v ∧ Live l v

theorem discard (l : List Tm) (v : Tm) :
    Almost (fun t => Periodic t → Linked l v t → Live l v) := by
  by_cases h : Live l v
  · exact ⟨[],fun _ _ _ _ => h⟩
  apply Classical.byContradiction
  intro k
  apply h
  intro d
  apply Classical.byContradiction
  intro j
  exact k ⟨d,fun t i p r => (j ⟨t,i,p,r⟩).elim⟩

/-- Discard finitely many phases and finitely many finite return sets.
The list of exceptions is chosen before the periodic target. -/
theorem typical (h : Touch x l) :
    Most x (fun t => ∃ v, Candidate l v ∧ Linked l v t) := by
  obtain ⟨b,p⟩ := Context.clearMost (image l)
  obtain ⟨d,q⟩ := Almost.all (l := image l)
    (P := fun v t => Periodic t → Linked l v t → Live l v) (fun v _ => discard l v)
  refine ⟨b++d,fun t i e a => ?_⟩
  obtain ⟨v,j,f,k⟩ := cover h ⟨e,a⟩ (p t (fun g => i (List.mem_append.mpr (.inl g))) a)
  have u := q t (fun g => i (List.mem_append.mpr (.inr g))) v j a k
  exact ⟨v,⟨j,f,u⟩,k⟩

end FrontierResearch.Boundary
