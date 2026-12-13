import FrontierResearch.Closed

/-! Equivalent cofinality test and simultaneous meetings. -/
namespace FrontierResearch
open Beta Tm Strategy Cofinal Enumeration

/-- One target per term is equivalent to catching every reduct. -/
theorem oneTarget (f : Tm → Tm) :
    (∀ x y, Multi x y → ∃ n, Multi y (System.iterate f x n)) ↔
    (∀ x, ∃ n, Multi (star x) (System.iterate f x n)) := by
  constructor
  · exact fun co x => co x _ (ofPath (betaSystem.develops x))
  · intro dev x y xy
    induction xy with
    | refl => exact ⟨0,.refl _⟩
    | @tail v t _ vt ih =>
      obtain ⟨n,vw⟩ := ih
      obtain ⟨k,h⟩ := dev (System.iterate f x n)
      refine ⟨n+k,?_⟩
      rw [RedirectCore.iterate_add]
      exact Strategy.trans (Strategy.project (step_imp_par vt) vw) h

open Joining

/-- The same strategy serves any nonempty finite family of convertible terms.
Each input may need a different number of steps. -/
theorem Joining.Domain.finite {f P} (D : Joining.Domain f P) (x : Tm) (ys : List Tm)
    (hx : P x) (h : ∀ y ∈ ys, P y ∧ Converts x y) :
    ∃ z, P z ∧ ∀ y ∈ x :: ys, Visits (redirected f) y z ∧ Multi y z := by
  induction ys with
  | nil =>
    refine ⟨x,hx,?_⟩
    intro y hy
    rw [List.mem_singleton.mp hy]
    exact ⟨⟨0,rfl⟩,.refl _⟩
  | cons a ys ih =>
    obtain ⟨w,hw,old⟩ := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    have xw := (old x List.mem_cons_self).2
    obtain ⟨ha,xa⟩ := h a List.mem_cons_self
    have wa := (graph.reverse (converted xw)).trans xa
    obtain ⟨z,⟨m,wz⟩,⟨n,az⟩,r,s⟩ := Joining.meet D hw ha wa
    refine ⟨z,D.reduce hw r,?_⟩
    intro y hy
    by_cases eq : y = a
    · subst y
      exact ⟨⟨n,az⟩,s⟩
    have mem : y ∈ x :: ys := by
      simp only [List.mem_cons] at hy ⊢
      exact hy.imp_right (fun u => u.resolve_left eq)
    obtain ⟨⟨k,yk⟩,yw⟩ := old y mem
    exact ⟨⟨k+m,by rw [RedirectCore.iterate_add,yk,wz]⟩,Strategy.trans yw r⟩

theorem finiteMeeting (x : Tm) (ys : List Tm) (h : ∀ y ∈ ys, Converts x y) :
    ∃ z, ∀ y ∈ x :: ys, Visits C y z ∧ Multi y z := by
  obtain ⟨z,_,r⟩ := allTerms.finite x ys trivial (fun y m => ⟨trivial,h y m⟩)
  exact ⟨z,r⟩

open Diagonal ClosedVariants.Restricted

theorem closedFiniteMeeting (x : Tm) (ys : List Tm)
    (hx : Closed x) (h : ∀ y ∈ ys, Closed y ∧ Converts x y) :
    ∃ z, Closed z ∧ ∀ y ∈ x :: ys, Visits joinStep y z ∧ Multi y z :=
  domain.finite x ys hx h

end FrontierResearch
