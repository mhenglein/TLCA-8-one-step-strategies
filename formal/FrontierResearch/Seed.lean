import FrontierResearch.MeetingTime

/-! The start of a covering orbit exists but cannot be uniformly selected.
Only the closed inputs are needed for the negative argument. -/
namespace FrontierResearch
open Beta Diagonal Strategy Cofinal Enumeration RedirectCore Eff

/-- A decision on closed inputs would make the search for an actual
common reduct safe to launch. Open inputs and negative replies skip it. -/
theorem noDecisionAtB (judge : Tm → Bool) (eff : C code judge)
    (correct : ∀ x, Closed x → (judge x = true ↔ Converts x B)) : False := by
  letI : ∀ x, Decidable (ClosedAt 0 x) := ClosedVariants.Restricted.closedDec 0
  let ok (x : Tm) := @decide _ (ClosedVariants.Restricted.closedDec 0 x) && judge x
  have yes (x) (h : ok x = true) : Converts x B :=
    (correct x (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)).mp (Bool.and_eq_true_iff.mp h).2
  let test (x z : Tm) := (paths syntaxCover StepList x z).both (paths syntaxCover StepList B z)
  have ex (x) (h : ok x = true) : ∃ z, Path StepList x z ∧ Path StepList B z := by
    obtain ⟨z,u,v⟩ := joined (yes x h)
    exact ⟨z,toPath u,toPath v⟩
  let out (x : Tm) :=
    if h : ok x = true then (Probe.seek syntaxCover (test x) (ex x h)).val else x
  have prog : C code out := by
    have ck : C code ok := (syntaxOps.closed).and eff
    apply ck.casesBool
    · let D := {x // ok x = true}
      have hx := (C.id Tm).reindex (fun x : D => x.val)
      have z := C.arg (extra (fun x : D => code x.val) Nat) Tm
      have n := (C.arg (fun x : D => code x.val) Nat).carry Tm
      have p := (syntaxOps.path ((hx.carry Nat).carry Tm) z n).and
        (syntaxOps.path (C.const _ B) z n)
      refine (C.findSeek Covered.termsCover (fun x : D => test x.val)
        (fun x => ex x.val x.property) p).congr ?_
      intro x
      unfold out
      rw [dif_pos x.property]
    · refine ((C.id Tm).reindex Subtype.val).congr ?_
      intro x
      unfold out
      rw [dif_neg (by simp [x.property])]
  obtain ⟨x,c,j,w⟩ := TreeCode.noBound _ prog.tmSize.onTrees
  have okx : ok x = true := Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true c,(correct x c).mpr (joinConversion j)⟩
  have p := (Probe.seek syntaxCover (test x) (ex x okx)).property
  have bad := w _ (ofPath p.1) (ofPath p.2)
  rw [TreeCode.inverse_encode] at bad
  unfold out at bad
  rw [dif_pos okx] at bad
  exact (Nat.lt_irrefl _ bad)

namespace Seed

/-- Every orbit returning to its initial value stays in a finite prefix. -/
theorem periodic (f : Tm → Tm) (s : Tm) {k : Nat} (hk : 0 < k)
    (loop : System.iterate f s k = s) (n : Nat) :
    rank (System.iterate f s n) ≤ prefixBound rank f s k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < k
    · exact prefixBound_spec _ _ _ h
    have eq : System.iterate f s n = System.iterate f s (n-k) := by
      calc
        _ = System.iterate f s (k+(n-k)) := congrArg _ (by omega)
        _ = _ := by rw [iterate_add,loop]
    rw [eq]
    exact ih _ (by omega)

/-- P can describe the whole term set or the closed subdomain. -/
def Covers (P : Tm → Prop) (f : Tm → Tm) (x s : Tm) :=
  P s ∧ Converts x s ∧ ∀ y, P y → Converts x y → Orbit f s y

theorem unique {P : Tm → Prop} (inc : ∀ x, Closed x → P x)
    {f : Tm → Tm} {x s t : Tm} (cx : Closed x)
    (a : Covers P f x s) (b : Covers P f x t) : s = t := by
  obtain ⟨m,h⟩ := a.2.2 _ b.1 b.2.1
  obtain ⟨n,j⟩ := b.2.2 _ a.1 a.2.1
  by_cases z : m = 0
  · subst m; exact h
  have loop : System.iterate f s (m+n) = s := by rw [iterate_add,h,j]
  let d := prefixBound rank f s (m+n)
  have closed := (ClosedVariants.Restricted.closedWrap d x).mpr cx
  obtain ⟨i,e⟩ := a.2.2 _ (inc _ closed) (.cons (.inr (unwrap d x)) (.nil _))
  have small := periodic f s (by omega) loop i
  rw [e] at small
  exact (Nat.not_lt_of_ge small (wide _ _)).elim

theorem noFinder {P : Tm → Prop} (inc : ∀ x, Closed x → P x)
    (f s : Tm → Tm) (hs : EffectiveStrategy s)
    (cover : ∀ x, Closed x → Covers P f x (s x)) : False := by
  have cp := effective_iff.mp hs
  apply noDecisionAtB (fun x => decide (s x = s B)) (cp.eq (C.const _ (s B)))
  intro x cx
  rw [decide_eq_true_eq]
  have left := cover x cx
  have right := cover B closedB
  constructor
  · intro e
    have l := left.2.1
    rw [e] at l
    exact l.trans (graph.reverse right.2.1)
  · intro e
    exact unique inc cx left ⟨right.1,e.trans right.2.1,
      fun y py xy => right.2.2 _ py ((graph.reverse e).trans xy)⟩

/-- Both constructions have seeds. No total recursive program can supply
them, even when its correctness is required only on closed inputs. -/
theorem full :
    (∀ x, ∃ s, Covers (fun _ => True) E x s) ∧
    ¬ ∃ s, EffectiveStrategy s ∧ ∀ x, Closed x → Covers (fun _ => True) E x (s x) := by
  constructor
  · intro x
    obtain ⟨s,h,e⟩ := enumerates x
    exact ⟨s,trivial,h,fun _ _ => e _⟩
  · rintro ⟨s,h,c⟩
    exact noFinder (P := fun _ => True) (fun _ _ => trivial) _ _ h c

open ClosedVariants.Restricted in
theorem restricted :
    (∀ x, Closed x → ∃ s, Covers Closed enumStep x s) ∧
    ¬ ∃ s, EffectiveStrategy s ∧ ∀ x, Closed x → Covers Closed enumStep x (s x) := by
  refine ⟨enumeration.2,?_⟩
  rintro ⟨s,h,c⟩
  exact noFinder (P := Closed) (fun _ a => a) _ _ h c

/-- A finite two-point target can have two different covering seeds. -/
theorem finiteControl :
    ∃ (P : Tm → Prop) (f : Tm → Tm) (x y : Tm), x ≠ y ∧ Covers P f x x ∧ Covers P f x y := by
  let x := Tm.lam (Tm.var 0)
  let y := Tm.app x x
  let f (z) := if z = x then y else x
  have step : Step y x := .root _ _
  have eq : Converts x y := .one (.inr step)
  refine ⟨fun z => z = x ∨ z = y,f,x,y,by decide,⟨.inl rfl,.nil _,?_⟩,⟨.inr rfl,eq,?_⟩⟩
  · rintro z (rfl|rfl) _
    · exact ⟨0,rfl⟩
    · exact ⟨1,by simp [System.iterate,f]⟩
  · rintro z (rfl|rfl) _
    · exact ⟨1,by simp [System.iterate,f,x,y]⟩
    · exact ⟨0,rfl⟩

end Seed
end FrontierResearch
