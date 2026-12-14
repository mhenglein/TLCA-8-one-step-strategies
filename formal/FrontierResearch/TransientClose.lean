import FrontierResearch.TransientStep

/-! Close the highest free variable first. Use the same return time throughout. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Names (root)

def close (r : Nat) : Nat → Tm → Tm
  | 0, x => x
  | k+1, x => close r k (step k r x)

theorem scope (c : ClosedAt k x) (r) : Closed (close r k x) := by
  induction k generalizing x with
  | zero => exact c
  | succ k ih => exact ih (smaller (inert _).1 c)

theorem rootClose (r k x) : root (close r k x) = root x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact (ih _).trans (rootFill _ _ _)

theorem periodClose (p : Period x r) (k) : Period (close r k x) r := by
  induction k generalizing x with
  | zero => exact p
  | succ k ih => exact ih (periodStep p k)

theorem equivalent {s : Nat} (p : Period x r) (c : ClosedAt k x)
    (q : Period y s) (e : Same G x y) :
    Same G (close r k x) (close s k y) ∧ (close r k x = close s k y → x = y) := by
  induction k generalizing x y with
  | zero => exact ⟨e,id⟩
  | succ k ih =>
    obtain ⟨a,d⟩ := ih (periodStep p k) (smaller (inert _).1 c) (periodStep q k)
      (commonStep p c q e)
    exact ⟨a,fun b => equalStep p c q e (d b)⟩

theorem transfers (p : Period x r) (c : ClosedAt k x) (a : Infinite x) (b : ¬ EscapeAt x) :
    Infinite (close r k x) ∧ ¬ EscapeAt (close r k x) := by
  induction k generalizing x with
  | zero => exact ⟨a,b⟩
  | succ k ih =>
    have h := stepTest p c
    exact ih (periodStep p k) (smaller h.inert c) (infinite h a) (fun g => b (reflect h g))

theorem onto (p : Period x r) (c : ClosedAt k x) (a : Member (close r k x) y) :
    ∃ t, Member x t ∧ ∀ i, Period t i → close i k t = y := by
  induction k generalizing x with
  | zero => exact ⟨_,a,fun _ _ => rfl⟩
  | succ k ih =>
    have h := stepTest p c
    obtain ⟨u,d,f⟩ := ih (periodStep p k) (smaller h.inert c) a
    obtain ⟨t,b,e⟩ := preimage h d
    refine ⟨t,b,fun i q => ?_⟩
    have z : u = step k i t := by
      unfold step
      rw [← pickEq p q b.1 c]
      exact e
    rw [close,← z]
    exact f i (z.symm ▸ periodStep q k)

end FrontierResearch.Transient
