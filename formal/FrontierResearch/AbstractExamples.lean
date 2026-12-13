import FrontierResearch.AbstractMeeting
import FrontierResearch.Positive

/-! Two instances and a missing-hypothesis check. -/
namespace FrontierResearch.Rewriting
open Cofinal Eff Beta Strategy Enumeration

def lambdaSpace : Space Tm :=
  ⟨steps,syntaxCover,TreeCode.onto,syntaxOps.steps,Covered.termsCover⟩

theorem lambdaFresh : lambdaSpace.Fresh := by
  have e (x y : Tm) : lambdaSpace.graph.edge x y ↔ graph.edge x y :=
    or_congr (mem_steps_iff_step x y) (mem_steps_iff_step y x)
  intro n
  exact ⟨wrap n,fun x => ⟨(mem_steps_iff_step _ _).mpr (unwrap n x),wide _ _⟩,
    fun x y h => (e _ _).mpr (wrapped n ((e x y).mp h))⟩

theorem lambdaChurch : lambdaSpace.Church := by
  intro x y p
  obtain ⟨z,a,b⟩ := joined (p.map fun i j h =>
    (or_congr (mem_steps_iff_step i j) (mem_steps_iff_step j i)).mp h)
  exact ⟨z,toPath a,toPath b⟩

theorem lambdaMeeting : ∃ f, Total f ∧
    (∀ x, lambdaSpace.graph.edge x (f x)) ∧ lambdaSpace.Meets f :=
  lambdaSpace.joining lambdaChurch lambdaFresh

/-- Each number contracts to any strictly smaller number. -/
def descent : Space Nat :=
  ⟨List.range,Covered.naturals,fun n => ⟨n,rfl⟩,(C.id Nat).range,Covered.nums⟩

theorem descentFresh : descent.Fresh := by
  intro n
  refine ⟨fun x => x+n+1,?_,?_⟩
  · intro x
    exact ⟨List.mem_range.mpr (by dsimp; omega),show n < x+n+1 by omega⟩
  · intro x y e
    rcases e with h|h
    · have p : y < x := List.mem_range.mp h
      exact .inl (List.mem_range.mpr (by dsimp; omega))
    · have p : x < y := List.mem_range.mp h
      exact .inr (List.mem_range.mpr (by dsimp; omega))

theorem zero (n : Nat) : descent.Red n 0 := by
  cases n with
  | zero => exact .nil _
  | succ n => exact .one (List.mem_range.mpr (Nat.zero_lt_succ n))

theorem descentMeeting : ∃ f, Total f ∧
    (∀ x, descent.graph.edge x (f x)) ∧ descent.Meets f :=
  descent.joining (by intro x y _; exact ⟨0,zero _,zero _⟩) descentFresh

theorem descentEnumeration : ∃ f, Total f ∧
    (∀ x, descent.graph.edge x (f x)) ∧ descent.Enumerates f :=
  descent.enumeration descentFresh

def descend : System Nat where
  next := List.range
  dev _ := 0
  develops := zero
  project _ y _ _ _ := zero y

theorem descentCofinal : ∃ f, Total f ∧
    (∀ x, (descend.next x = [] ∧ f x = x) ∨ descend.Edge x (f x)) ∧
    ∀ x y, descend.Red x y → ∃ n, descend.Red y (System.iterate f x n) :=
  cofinal descend Covered.naturals descent.onto ⟨descent.effective,C.const _ 0⟩ Covered.nums

/-- Confluence alone cannot force even a single conversion step. -/
def empty : Space Nat :=
  ⟨fun _ => [],Covered.naturals,descent.onto,C.const _ [],Covered.nums⟩

theorem noEdge : empty.Church ∧ ¬ empty.Fresh ∧
    ¬ ∃ f : Nat → Nat, ∀ x, empty.graph.edge x (f x) := by
  have impossible {x y} : ¬ empty.graph.edge x y := by
    rintro (h|h) <;> exact List.not_mem_nil h
  refine ⟨?_,?_,?_⟩
  · intro x y p
    cases p with
    | nil => exact ⟨_,.nil _,.nil _⟩
    | cons e _ => exact (impossible e).elim
  · intro fresh
    obtain ⟨_,h,_⟩ := fresh 0
    exact List.not_mem_nil (h 0).1
  · rintro ⟨f,e⟩
    exact impossible (e 0)

end FrontierResearch.Rewriting
