import FrontierResearch.Below

/-! Structural recursion with a binder depth. An abstraction decreases the
term code by at least one, even as the depth increases by one. -/
namespace FrontierResearch.Eff.C
open Beta Tm
variable {σ α : Type} [Numbered α] {a : σ → Nat}

theorem binder (F : σ → Nat → Tm → α)
    (v : ∀ {δ : Type} {b : δ → Nat} (r : δ → σ) {k j : δ → Nat},
      C b (fun i => a (r i)) → C b k → C b j → C b (fun i => F (r i) (k i) (var (j i))))
    (l : ∀ {δ : Type} {b : δ → Nat} (r : δ → σ) {k : δ → Nat} {u : δ → Tm},
      C b (fun i => a (r i)) → C b k → C b u → C b (fun i => F (r i) (k i+1) (u i)) →
      C b (fun i => F (r i) (k i) (lam (u i))))
    (p : ∀ {δ : Type} {b : δ → Nat} (r : δ → σ) {k : δ → Nat} {u w : δ → Tm},
      C b (fun i => a (r i)) → C b k → C b u → C b w →
      C b (fun i => F (r i) (k i) (u i)) → C b (fun i => F (r i) (k i) (w i)) →
      C b (fun i => F (r i) (k i) (app (u i) (w i))))
    {k : σ → Nat} {t : σ → Tm} (hk : C a k) (ht : C a t) :
    C a (fun i => F i (k i) (t i)) := by
  refine below pairOnto (fun i z => F i z.2 z.1) ?_ (ht.pair hk)
  intro δ b r z h hz e
  apply hz.fst.casesTm
  · intro τ s j hj eq
    exact (v (fun i => r (s i)) (h.reindex s) (hz.snd.reindex s) hj).congr
      fun i => by rw [eq i]
  · intro τ s u hu eq
    have d := hz.snd.reindex s
    have w := e s (input _) (hu.pair d.succ) (by
      intro i
      apply child (t := (z (s i)).1) (i := (z (s i)).2) _ (Nat.le_refl _)
      rw [eq i]
      change code (u i) < 3*code (u i)+1
      omega)
    exact (l (fun i => r (s i)) (h.reindex s) d hu w).congr fun i => by rw [eq i]
  · intro τ s u w hu hw eq
    have d := hz.snd.reindex s
    have pair (i : τ) : code (u i) + code (w i) < code (z (s i)).1 := by
      rw [eq i]
      change code (u i) + code (w i) < 3*TreeCode.pair (code (u i)) (code (w i))+2
      have := TreeCode.pairLarge (code (u i)) (code (w i))
      omega
    have left := e s (input _) (hu.pair d) (by
      intro i
      apply child (t := (z (s i)).1) (i := (z (s i)).2) _ (Nat.le_succ _)
      have := pair i
      omega)
    have right := e s (input _) (hw.pair d) (by
      intro i
      apply child (t := (z (s i)).1) (i := (z (s i)).2) _ (Nat.le_succ _)
      have := pair i
      omega)
    exact (p (fun i => r (s i)) (h.reindex s) d hu hw left right).congr fun i => by rw [eq i]

end FrontierResearch.Eff.C
