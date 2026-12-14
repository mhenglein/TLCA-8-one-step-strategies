import FrontierResearch.BallsBoundary
import FrontierResearch.SourcesTogether
import FrontierResearch.OriginsExample

/-! Two tests with actual beta terms. With a singleton deletion one periodic
source reaches every term of an infinite family. With a different deletion
two convertible surviving targets have disjoint singleton predecessor sets. -/
namespace FrontierResearch.Sources
open Beta Tm Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage targets)
open Ends.Root (Member)
open Origins (Active)
open Context (Span ClearCycle spread)
variable {x y z w t s : Tm} {n : Nat} {l d : List Tm}

open Origins.Example (cut) in
theorem common (d : List Tm) (n : Nat) :
    ∃ s, Member (Trap.point 0) s ∧ SafeBall (cut ++ d) n s ∧
      ∀ i, Many (Pred cut (Trap.point i)) ∧ Pred cut (Trap.point i) s := by
  obtain ⟨s,a,b,c⟩ := simultaneous Trap.escape cut d n
  refine ⟨s,a,b,fun i => ?_⟩
  obtain ⟨e,p⟩ := active (Origins.Example.active i)
  exact ⟨p,c _ e p⟩

namespace Test
open Balls.Tower

def deleted := [H false,H true]
def Four (x : Tm) := x ∈ cut ∨ x ∈ deleted

theorem phase (i) : star (P i) = H i := by cases i <;> rfl
theorem phaseH (i) : star (H i) = P (!i) := by cases i <;> rfl
theorem missing (i) : H i ∈ deleted := by cases i <;> simp [deleted]
theorem survives (i) : P i ∉ deleted := by cases i <;> decide

theorem advance (h : Four x) : Four (star x) := by
  simp [Four,cut,deleted] at h
  rcases h with (rfl|rfl)|(rfl|rfl)
  · exact .inr ((phase false).symm ▸ missing false)
  · exact .inr ((phase true).symm ▸ missing true)
  · exact .inl ((phaseH false).symm ▸ inside true)
  · exact .inl ((phaseH true).symm ▸ inside false)

theorem complete (h : Same G x (P false)) (p : Periodic x) : Four x := by
  have two : Four (stage x 2) := by
    rcases bounded h p.recurs with a|a
    · exact advance (x := star x) (.inl a)
    · exact .inl a
  have later (j) : Four (stage (stage x 2) j) := by
    induction j with
    | zero => exact two
    | succ j a => exact advance a
  obtain ⟨k,r⟩ := p
  have e := Phase.back r 2
  rw [show 2*(k+1) = 2 + 2*k by omega,Ray.add] at e
  exact e ▸ later (2*k)

theorem linked (i) : Same G (P i) (P false) := by
  cases i
  · exact refl G _
  · exact down G ((twice true) ▸ Ray.develops (P true) 2)

theorem stop (i) (p : Avoid deleted (P i) z) (h : z ∉ deleted) : P i = z := by
  cases p with
  | nil => rfl
  | cons e q =>
    have a := Ray.single e.1
    have b : steps (P i) = [H i] := by cases i <;> rfl
    rw [← mem_steps_iff_step,b,List.mem_singleton] at a
    rw [a] at q
    cases q with
    | nil => exact (h (missing i)).elim
    | cons k => exact (k.2 (missing i)).elim

theorem singleton (i) : Pred deleted (P i) t ↔ t = P i := by
  constructor
  · intro r
    have a := (complete (tr G r.same (linked i)) r.1).resolve_right r.2.1
    simp [cut] at a
    rcases a with rfl|rfl
    · exact stop false r.2.2.2 r.2.2.1
    · exact stop true r.2.2.2 r.2.2.1
  rintro rfl
  exact ⟨periodic i,survives i,survives i,.nil _⟩

theorem disjoint : ¬ ∃ t, Pred deleted (P false) t ∧ Pred deleted (P true) t := by
  rintro ⟨t,p,q⟩
  have e := ((singleton false).mp p).symm.trans ((singleton true).mp q)
  exact (show P false ≠ P true by decide) e

end Test

end FrontierResearch.Sources
