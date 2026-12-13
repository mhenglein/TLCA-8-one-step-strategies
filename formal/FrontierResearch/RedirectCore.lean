import FrontierResearch.Strategy

/-!
  A finite-prefix lemma for an enumeration orbit.

  `Enumerates e` says that some orbit of `e` covers the common-reduct class of
  every input.  Once `x` occurs on that orbit, only the finite prefix before
  `x` can be missed by the orbit starting at `x`.  `suffix` packages the
  useful rank form: every class member whose rank is larger than that finite
  prefix is reached from `x`.
-/

namespace FrontierResearch.RedirectCore

open Beta Cofinal

abbrev Conv (x y : Tm) := ∃ z, Multi x z ∧ Multi y z

abbrev Orbit (e : Tm → Tm) (x y : Tm) :=
  ∃ n, System.iterate e x n = y

def Enumerates (e : Tm → Tm) : Prop :=
  ∀ x, ∃ s, Conv x s ∧ ∀ y, Conv x y → Orbit e s y

def prefixBound (rank : Tm → Nat) (e : Tm → Tm) (s : Tm) : Nat → Nat
  | 0 => 0
  | n + 1 => max (prefixBound rank e s n)
      (rank (System.iterate e s n))

theorem prefixBound_spec (rank : Tm → Nat) (e : Tm → Tm) (s : Tm) :
    ∀ {n k}, k < n → rank (System.iterate e s k) ≤ prefixBound rank e s n := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
      · exact Nat.le_trans (ih hkn) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _

theorem iterate_add (e : Tm → Tm) (s : Tm) (m n : Nat) :
    System.iterate e s (m + n) =
      System.iterate e (System.iterate e s m) n := by
  induction n with
  | zero => simp [System.iterate]
  | succ n ih =>
      simp [System.iterate, ih]

/-- Once x occurs at index k, every member missed by its orbit occurs
strictly before k. The predicate can describe a whole class or a closed part. -/
theorem suffixFor (e : Tm → Tm) (rank : Tm → Nat) {x : Tm} {P : Tm → Prop}
    (hx : P x) (enum : ∃ s, ∀ y, P y → Orbit e s y) :
    ∃ b, ∀ y, P y → b < rank y → Orbit e x y := by
  obtain ⟨s,hreach⟩ := enum
  obtain ⟨k,hk⟩ := hreach x hx
  refine ⟨prefixBound rank e s k, ?_⟩
  intro y hxy hy
  obtain ⟨n, hn⟩ := hreach y hxy
  have hkn : k ≤ n := by
    apply Nat.le_of_not_gt
    intro hnk
    have hbound := prefixBound_spec rank e s hnk
    rw [hn] at hbound
    exact (Nat.not_lt_of_ge hbound) hy
  refine ⟨n - k, ?_⟩
  rw [← hk, ← iterate_add, Nat.add_sub_of_le hkn, hn]

theorem suffix (e : Tm → Tm) (rank : Tm → Nat)
    (enum : Enumerates e) (x : Tm) :
    ∃ b, ∀ y, Conv x y → b < rank y → Orbit e x y := by
  obtain ⟨s,_,h⟩ := enum x
  exact suffixFor e rank (P := Conv x) ⟨x,.refl _,.refl _⟩ ⟨s,h⟩

end FrontierResearch.RedirectCore
