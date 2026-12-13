import FrontierResearch.Strategy
import FrontierResearch.Residual

namespace FrontierResearch.Controls
open Beta Strategy Cofinal

def I := Tm.lam (.var 0)
def omega := Residual.erase Residual.loop
def M := Tm.app omega (.app I I)
def N := Tm.app omega I

theorem choices : Step M M ∧ Step M N ∧ (∀ y, Step N y → y = N) := by
  refine ⟨.appLeft Residual.selfStep.2,.appRight (.root _ _),?_⟩
  intro y h
  have e : steps N = [N] := by decide
  exact List.mem_singleton.mp (e ▸ ((mem_steps_iff_step _ _).mpr h) : y ∈ [N])

theorem stuck {y} (h : Multi N y) : y = N := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact choices.2.2 _ (ih ▸ e)

/-- A legal repeated step loses the other reduct. -/
theorem badLoop (f : Tm → Tm) (h : f M = M) :
    ¬ ∃ n, Multi N (System.iterate f M n) := by
  have loop (n) : System.iterate f M n = M := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [System.iterate,ih,h]
  rintro ⟨n,e⟩
  exact (by decide : M ≠ N) ((loop n).symm.trans (stuck e))

theorem takesExit : A M = N := by
  have e : steps M = [M,N] := by decide
  rcases oneStep M with ⟨h,_⟩ | h
  · exact (h _ choices.1).elim
  have m := (mem_steps_iff_step _ _).mpr h
  rw [e] at m
  rcases List.mem_cons.mp m with a | b
  · exact (badLoop A a (cofinal (.tail (.refl M) choices.2.1))).elim
  · exact List.mem_singleton.mp b

/-- An executable control with the same two choices, small enough to run. -/
def toy : System Bool where
  next x := if x then [true,false] else []
  dev _ := false
  develops x := by cases x; exact .nil _; exact .cons (by simp) (.nil _)
  project _ y _ _ _ := by cases y; exact .nil _; exact .cons (by simp) (.nil _)

def two : Cover Bool :=
  ⟨fun _ => [true,false],by intro b; exact ⟨0,fun _ _ => by cases b <;> simp⟩⟩

#guard toy.chooseStep two true == false
#guard toy.chooseStep two false == false

end FrontierResearch.Controls
