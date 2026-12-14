import FrontierResearch.TransientFibre

/-! Select the first marker whose accidental copies can all disappear. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Controls (omega)

theorem loop : Inert omega := by
  refine ⟨⟨⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩,
    ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩⟩,(fun _ h => by cases h),rfl,fun t e => ?_⟩
  exact List.mem_singleton.mp (show t ∈ [omega] from (mem_steps_iff_step _ _).mpr e)

def stack : Nat → Tm
  | 0 => omega
  | n+1 => app omega (stack n)

theorem stacked (n) : Inert (stack n) ∧ n < size (stack n) := by
  induction n with
  | zero => exact ⟨loop,by decide⟩
  | succ n ih =>
    refine ⟨⟨⟨loop.closed,ih.1.closed⟩,(fun _ e => by cases e),
      congrArg (app omega) ih.1.fixed,?_⟩,?_⟩
    · intro t e
      cases e with
      | appLeft e => rw [loop.still _ e]; rfl
      | appRight e => rw [ih.1.still _ e]; rfl
    · rw [stack,size]; have := ih.2; omega

def tag (n : Nat) := stack (n+1)

theorem inert (n) : Inert (tag n) ∧ n < size (tag n) :=
  ⟨(stacked _).1,Nat.lt_trans (Nat.lt_succ_self _) (stacked _).2⟩

def check (x : Tm) (k r n : Nat) :=
  (lifts k x).all fun w => !(decide (fill k (tag n) w = x)) ||
    decide (need (stage w (bound x k r)) ≤ k)

theorem checked (p : Period x r) : check x k r n = true ↔ Vacant x k (tag n) := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq]
  refine ⟨fun b w e => (cutoff (inert n).1 p e).mpr ?_,fun b w _ => ?_⟩
  · exact (least _ _).mpr ((b w (covered (inert n).1 e)).resolve_left (fun g => g e))
  by_cases e : fill k (tag n) w = x
  · exact .inr ((least _ _).mp ((cutoff (inert n).1 p e).mp (b _ e)))
  exact .inl e

def index (x : Tm) (k r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := index x k r n
    if check x k r i then i else n+1

theorem prior (p : Period x r) (k n : Nat) :
    (index x k r n = n ∨ Vacant x k (tag (index x k r n))) ∧
    ∀ j < index x k r n, ¬ Vacant x k (tag j) := by
  induction n with
  | zero => exact ⟨.inl rfl,fun _ a => (Nat.not_lt_zero _ a).elim⟩
  | succ n ih =>
    rw [index]
    split
    · rename_i e
      exact ⟨.inr ((checked p).mp e),ih.2⟩
    rename_i e
    have a := mt (checked p).mpr e
    have b := ih.1.resolve_right a
    exact ⟨.inl rfl,fun j h => by
      rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with c|c
      · rwa [c,← b]
      exact ih.2 j (by omega)⟩

def pick (x : Tm) (k r : Nat) := index x k r (size x)

theorem chosen (p : Period x r) (c : ClosedAt k x) : Vacant x k (tag (pick x k r)) := by
  rcases (prior p k (size x)).1 with h|h
  · rw [pick,h]
    intro w e
    have b := short (inert (size x)).1 (x := w) (k := k) (by rw [e]; exact (inert _).2)
    exact ⟨w,.nil _,(e.symm.trans b) ▸ c⟩
  exact h

end FrontierResearch.Transient
