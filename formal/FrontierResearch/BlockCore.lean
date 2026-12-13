import FrontierResearch.BlockBounds

/-! A finite list can certify that it contains every periodic term
of a class, even if ordinary reduction has infinitely many outcomes. -/
namespace FrontierResearch.Block
open Beta Strategy Cofinal Protect Tail DirectedReturn
open Ray (stage Repeats targets develops)
variable {p q : Table Tm} {x y u v w z t : Tm} {k : Nat}

def ClosedList (l : List Tm) :=
  (∀ u ∈ l, star u ∈ l) ∧ (∀ u ∈ l, ∀ v, Par u v → ∃ i, stage v i ∈ l)

theorem project {l : List Tm} (c : ClosedList l) (r : G.Red x y) (m : x ∈ l) :
    ∃ i, stage y i ∈ l := by
  apply r.snocInd (motive := fun y => ∃ i, stage y i ∈ l) ⟨0,m⟩
  rintro u v _ ⟨i,j⟩ h
  obtain ⟨k,e⟩ := c.2 _ j _ (Ray.tracks (step_imp_par (Ray.single h)) i)
  exact ⟨i+k,by rw [Ray.add]; exact e⟩

theorem exhaustive {l : List Tm} (c : ClosedList l) (m : x ∈ l)
    (e : Same G x y) (r : Periodic y) : y ∈ l := by
  obtain ⟨i,h⟩ := project c (reaches G r.recurs e) m
  obtain ⟨k,u⟩ := r
  have returnTo (n) : ∃ j, n ≤ j ∧ stage y j = y := by
    induction n with
    | zero => exact ⟨0,by omega,rfl⟩
    | succ n ih =>
      obtain ⟨j,a,f⟩ := ih
      exact ⟨j+(k+1),by omega,(cycle u j).trans f⟩
  obtain ⟨j,a,f⟩ := returnTo i
  have g : stage y j ∈ l := by
    clear f
    induction a with
    | refl => exact h
    | step _ ih => exact c.1 _ ih
  rwa [f] at g

def FiniteCore (x : Tm) := ∃ l : List Tm, ∀ t, t ∈ l ↔ Same G x t ∧ Periodic t

theorem certify (f : FiniteCore x) :
    ∃ l, ClosedList l ∧ ∀ t, t ∈ l ↔ Same G x t ∧ Periodic t := by
  obtain ⟨l,h⟩ := f
  refine ⟨l,⟨?_,?_⟩,h⟩
  · intro u m
    obtain ⟨e,k,r⟩ := (h u).mp m
    refine (h _).mpr ⟨tr G e (down G (G.develops u)),k,?_⟩
    have j := cycle r 1
    rw [Ray.add u 1] at j
    exact j
  intro u m v a
  obtain ⟨e,k,r⟩ := (h u).mp m
  have d := down G (toPath (par_imp_multi a))
  obtain ⟨i,j,b⟩ := transfer d (Periodic.repeats ⟨k,r⟩)
  rw [Ray.add] at b
  exact ⟨i,(h _).mpr ⟨tr G (tr G e d) (down G (develops v i)),j,b⟩⟩

end FrontierResearch.Block
