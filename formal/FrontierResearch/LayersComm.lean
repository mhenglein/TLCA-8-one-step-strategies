import FrontierResearch.LayersCommSub

/-! A round can expose a lambda only with the opposite budget zero.
Existing redexes of that opposite side can then be developed before
or after the round. -/
namespace FrontierResearch.Layers
namespace Comm

variable {c : Bool} {d q : Mark} {b f a t : Timed}

def one (q : Mark) := q.l = 0 ∨ q.r = 0

theorem disjoint (h : one q) (e : 0 < q.budget c) : zero (!c) q := by
  cases c with
  | true => exact h.resolve_left (Nat.ne_of_gt e)
  | false => exact h.resolve_right (Nat.ne_of_gt e)

theorem one_mix (d q : Mark) (h : one q) : one (d.mix q) := by
  rcases h with h|h
  · exact .inl (mix_zero (c := true) d h)
  · exact .inr (mix_zero (c := false) d h)

theorem one_of_zero (h : zero c q) : one q := by
  cases c with
  | true => exact .inl h
  | false => exact .inr h

theorem redex_of_zero (h : quiet c t) : t.redex one := by
  cases t with
  | lam q b => exact one_of_zero (q := q) (c := c) h
  | _ => trivial

theorem app_split (d : Mark) (f a : Timed) :
    split (.app d f a) ↔ f.redex one ∧ split f ∧ split a := Iff.rfl

theorem split_ren (h : split t) (r : Nat → Nat) : split (LT.ren r t) := by
  induction t generalizing r with
  | var => trivial
  | lam q t ih => exact ih h _
  | app d f a ih jh =>
    obtain ⟨u,v,w⟩ := (app_split _ _ _).mp h
    exact ⟨redex_ren r u, ih v r, jh w r⟩

theorem split_bump (q : Mark) (h : split t) :
    split (LT.bump Mark.mix q t) := by
  cases t <;> exact h

def good (σ : LT.Sub Mark) := ∀ i u, σ i = .inr u → split u

theorem good_up {σ : LT.Sub Mark} (h : good σ) : good (LT.up σ) := by
  intro i u e
  cases i with
  | zero => contradiction
  | succ j =>
    rw [LT.up] at e
    cases r : σ j with
    | inl k => rw [r] at e; contradiction
    | inr v =>
      rw [r] at e
      cases e
      exact split_ren (h _ _ r) _

theorem split_sub {σ : LT.Sub Mark} (s : good σ) (g : guarded one σ)
    (h : split t) : split (LT.sub Mark.mix σ t) := by
  induction t generalizing σ with
  | var q i =>
    rw [LT.sub]
    cases e : σ i with
    | inl => trivial
    | inr v => exact split_bump q (s _ _ e)
  | lam q t ih => exact ih (good_up s) (guarded_up g) h
  | app d f a ih jh =>
    obtain ⟨u,v,w⟩ := (app_split _ _ _).mp h
    exact ⟨redex_sub one_mix g u, ih s g v, jh s g w⟩

theorem split_contract (d : Mark) (h : zero c q) (p : split b) (e : split a) :
    split (LT.contract Mark.mix Mark.next d q b a) := by
  let σ := LT.top (LT.bump Mark.mix q.next a)
  have s : good σ := by
    intro i u r
    cases i with
    | zero => cases r; exact split_bump q.next e
    | succ => contradiction
  have g : guarded one σ := by
    intro i u r
    cases i with
    | zero => cases r; exact redex_of_zero (bump_zero (next_zero h) a)
    | succ => contradiction
  exact split_bump _ (split_sub s g p)

/-- Opposite redexes are never newly enabled at the function link. -/
theorem quiet_round (h : split t) (e : quiet (!c) t) :
    quiet (!c) (round c t) := by
  cases t with
  | var | lam => exact e
  | app d f a =>
    rcases classify c f with p|⟨q,b,rfl,p⟩
    · rw [wait p]
      trivial
    · have u : one q := ((app_split _ _ _).mp h).1
      rw [fire p, LT.contract]
      exact bump_zero (mix_zero d (next_zero (disjoint u p))) _

theorem redex_round (c : Bool) (h : split t) (e : t.redex one) :
    (round c t).redex one := by
  cases t with
  | var | lam => exact e
  | app => exact redex_of_zero (quiet_round (c := c) h trivial)

theorem body_commutes (q : Mark) (b : Timed)
    (e : round true (round false (.lam q b)) = round false (round true (.lam q b))) :
    round true (round false b) = round false (round true b) :=
  (LT.lam.inj e).2

theorem at_root (d : Mark) (p : 0 < q.budget c) (r : zero (!c) q)
    (i : round c (round (!c) b) = round (!c) (round c b))
    (j : round c (round (!c) a) = round (!c) (round c a)) :
    round c (round (!c) (.app d (.lam q b) a)) =
      round (!c) (round c (.app d (.lam q b) a)) := by
  have v : quiet (!c) (.lam q b) := r
  rw [wait v, lam, fire p, fire p, round_contract r, i, j]

end Comm

open Comm in
/-- One development preserves the disjointness of budgets at redexes. -/
theorem split_round {t : Timed} (c : Bool) (h : split t) : split (round c t) := by
  induction t with
  | var => trivial
  | lam q t ih => exact ih h
  | app d f a ih jh =>
    obtain ⟨u,v,w⟩ := (app_split _ _ _).mp h
    rcases classify c f with p|⟨q,b,rfl,p⟩
    · rw [wait p]
      exact ⟨redex_round c v u, ih v, jh w⟩
    · rw [fire p]
      exact split_contract d (disjoint (q := q) u p) (ih v) (jh w)

open Comm in
/-- The two developments agree in either order on every split term. -/
theorem rounds_commute {t : Timed} (h : split t) :
    round true (round false t) = round false (round true t) := by
  induction t with
  | var => rfl
  | lam q t ih => rw [lam, lam, lam, lam, ih h]
  | app d f a ih jh =>
    obtain ⟨u,v,w⟩ := (app_split _ _ _).mp h
    rcases classify true f with l|⟨q,b,rfl,p⟩
    · rcases classify false f with r|⟨q,b,rfl,p⟩
      · rw [wait r, wait (c := true) (quiet_round (c := false) v l),
            wait l, wait (c := false) (quiet_round (c := true) v r), ih v, jh w]
      · exact (at_root d p l (body_commutes q b (ih v)).symm (jh w).symm).symm
    · exact at_root d p (disjoint u p) (body_commutes q b (ih v)) (jh w)

end FrontierResearch.Layers
