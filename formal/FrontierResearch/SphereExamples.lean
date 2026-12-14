import FrontierResearch.SphereCode

/-! Controls on a whole infinite class. The least successful stage at its
first point is two for every inner radius and every positive return time. -/
namespace FrontierResearch.Sphere
open Beta Cofinal Strategy Protect Block Ends
open Tail (G)
open Ray (stage)
open Boundary (image inImage)
variable {x y t u v s : Tm} {n m k : Nat}

open Ends.Chain

theorem stays (n k : Nat) : stage (point n) k = point n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change star (stage (point n) k) = _
    rw [ih,fixed]

theorem chainRange (j n : Nat) : point j ∈ region (point 0) n ↔ j ≤ n := by
  induction n generalizing j with
  | zero =>
    constructor
    · intro h
      exact Nat.le_of_eq (distinct (List.mem_singleton.mp h))
    · intro h
      have : j = 0 := by omega
      subst j
      exact center _ _
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨u,i,r⟩ := step.mp h
      obtain ⟨a,f⟩ := Phase.eventual
        (Block.transfer (down G (reduct i)) (member 0).2.repeats)
      have b := track i a
      have c := Ray.tracks r a
      rw [stays] at b c
      obtain ⟨m,e⟩ := classify (down G (reduct b)) (f a (Nat.le_refl _))
      rw [e] at b c
      exact Nat.le_trans (edges.mp c).2 (Nat.succ_le_succ ((ih m).mp b))
    · intro h
      by_cases q : j = n+1
      · subst j
        exact step.mpr ⟨_,(ih n).mpr (Nat.le_refl _),adjacent n⟩
      exact grow (Nat.le_succ _) ((ih j).mpr (by omega))

theorem chainLayer : t ∈ layer (point 0) k n ↔ t = point (n+1) := by
  rw [exactLayer (show Period (point 0) k from stays _ _)]
  constructor
  · rintro ⟨i,o,p⟩
    obtain ⟨j,rfl⟩ := classify (down G (reduct i)) p
    rw [chainRange] at i o
    rw [show j = n+1 by omega]
  · rintro rfl
    exact ⟨(chainRange _ _).mpr (by omega),fun b => (by
      have := (chainRange _ _).mp b
      omega),(member _).2⟩

theorem two : trial (point 0) k n (n+1) 2 = true := by
  have i : point (n+1) ∉ region (point 0) n := fun r =>
    Nat.not_succ_le_self _ ((chainRange _ _).mp r)
  have o : middle (n+1) ∉ region (point 0) n := by
    intro r
    have h := step.mpr ⟨_,r,step_imp_par (up (n+1)).2⟩
    have := (chainRange _ _).mp h
    omega
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨_,chainLayer.mpr rfl,decide_eq_true ?_⟩))
  intro t a
  rw [chainLayer.mp a]
  exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr
    ⟨_,List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨_,List.mem_singleton.mpr rfl,optionStep.mpr ⟨Ray.edge (up _).1,i⟩⟩)),
      optionStep.mpr ⟨Ray.edge (up _).2,o⟩⟩))

theorem nonincrease {i j : Nat} (h : Step (point i) (point j)) : j ≤ i := by
  generalize e : point j = t at h
  unfold point at h e
  cases h with
  | root =>
    change Tm.app gate _ = Tm.app seed _ at e
    cases e
  | appLeft =>
    have a := congrArg Diagonal.size (Tm.app.inj e).2
    simp only [Ray.count] at a
    omega
  | appRight h =>
    rw [← (Tm.app.inj e).2] at h
    rcases argument (step_imp_par h) with f|f <;>
      have a := congrArg Diagonal.size f <;> simp only [Ray.count] at a <;> omega

theorem control (k n : Nat) :
    check (point 0) k n 2 = true ∧ ∀ d, d < 2 → check (point 0) k n d = false := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true (stays _ _),List.any_eq_true.mpr
    ⟨0,List.mem_range.mpr (by omega),two⟩⟩,fun d hd => Bool.eq_false_iff.mpr ?_⟩
  intro a
  obtain ⟨j,_,h⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp a).2
  let m := n+j+1
  have b : point (m+1) ∈ layer (point 0) k m := chainLayer.mpr rfl
  rcases Bool.or_eq_true_iff.mp h with e|r
  · exact List.not_mem_nil (of_decide_eq_true e ▸ b)
  obtain ⟨s,i,z⟩ := List.any_eq_true.mp r
  have u := longer (show d ≤ 1 by omega) ((of_decide_eq_true z) b)
  rw [chainLayer.mp i] at u
  rcases List.mem_append.mp u with e|e
  · have := distinct (List.mem_singleton.mp e)
    unfold m at *
    omega
  obtain ⟨v,r,q⟩ := List.mem_flatMap.mp e
  rw [List.mem_singleton.mp r] at q
  have := nonincrease (Ray.single (optionStep.mp q).1)
  unfold m at *
  omega

theorem empty : check (Tm.var 0) 0 0 0 = true := by decide
theorem rejected (n d : Nat) : check (Tm.app Clock.I Clock.I) 0 n d = false := by
  have h : stage (Tm.app Clock.I Clock.I) 1 ≠ Tm.app Clock.I Clock.I := by decide
  exact Bool.and_eq_false_iff.mpr (.inl (decide_eq_false h))

end FrontierResearch.Sphere
