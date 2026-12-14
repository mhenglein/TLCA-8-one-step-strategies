import FrontierResearch.LayersResult
import FrontierResearch.SphereCode

/-! A total search on arbitrary triples. The second input represents
the positive period k+1. Invalid period proposals stop at zero. -/
namespace FrontierResearch.Layers.Search
open Beta Block Eff Ray

def stop (x : Tm) (k n d : Nat) :=
  !(decide (stage x (k+1) = x)) || Sphere.check x k n d

theorem eventually (x : Tm) (k n : Nat) : ∃ a, ∀ d, a ≤ d → stop x k n d = true := by
  by_cases h : stage x (k+1) = x
  · obtain ⟨a,v⟩ := layers x k n h
    exact ⟨a,fun d e => Bool.or_eq_true_iff.mpr (.inr (v d e))⟩
  · exact ⟨0,fun d _ => by simp [stop,h]⟩

def scan (x : Tm) (k n : Nat) (d : Nat) : Nat :=
  if stop x k n d then d else scan x k n (d+1)
termination_by Classical.choose (eventually x k n) - d
decreasing_by
  have a : d < Classical.choose (eventually x k n) := by
    apply Nat.lt_of_not_ge
    intro e
    exact (by assumption : ¬ stop x k n d = true) (Classical.choose_spec (eventually x k n) d e)
  omega

theorem spec (x : Tm) (k n d : Nat) :
    stop x k n (scan x k n d) = true ∧
    ∀ i, d ≤ i → i < scan x k n d → stop x k n i = false := by
  induction d using scan.induct x k n with
  | case1 d e =>
    rw [scan.eq_1,if_pos e]
    exact ⟨e,fun _ _ _ => by omega⟩
  | case2 d e ih =>
    rw [scan.eq_1,if_neg e]
    refine ⟨ih.1,fun i h u => ?_⟩
    rcases Nat.eq_or_lt_of_le h with a|a
    · subst i; exact Bool.eq_false_iff.mpr e
    · exact ih.2 i a u

def first (x : Tm) (k n : Nat) := scan x k n 0

theorem least (x : Tm) (k n : Nat) (h : Period x k) :
    Sphere.check x k n (first x k n) = true ∧
      ∀ i, i < first x k n → Sphere.check x k n i = false := by
  have u := spec x k n 0
  unfold Period at h
  simpa [first,stop,h] using u

theorem invalid (x : Tm) (k n : Nat) (h : ¬ Period x k) : first x k n = 0 := by
  unfold Period at h
  rw [first,scan.eq_1]
  simp [stop,h]

abbrev Input := Tm × Nat × Nat

def result (z : Input) := first z.1 z.2.1 z.2.2

theorem computed : C (code (α := Input)) result := by
  have h := C.id Input
  refine C.least (p := fun (z : Input) i => stop z.1 z.2.1 z.2.2 i) ?_
    (fun z => (spec z.1 z.2.1 z.2.2 0).1)
    (fun z i => (spec z.1 z.2.1 z.2.2 0).2 i (Nat.zero_le _))
  have s := h.fst.carry Nat
  have k := h.snd.fst.carry Nat
  exact (Phase.returnsCode s k).not.or
    (Sphere.checkCode s k (h.snd.snd.carry Nat) (C.arg _ Nat))

theorem total : ∃ p : Recursive.Code 1, (∀ n, ∃ v, Recursive.run p (fun _ => n) v) ∧
    ∀ z : Input, Recursive.run p (fun _ => code z) (result z) := by
  obtain ⟨p,e⟩ := computed
  refine ⟨p,fun n => ?_,e⟩
  obtain ⟨i,j,rfl⟩ := TreeCode.pairOnto n
  obtain ⟨x,rfl⟩ := TreeCode.onto i
  obtain ⟨k,r,rfl⟩ := TreeCode.pairOnto j
  exact ⟨_,e (x,k,r)⟩

end FrontierResearch.Layers.Search
