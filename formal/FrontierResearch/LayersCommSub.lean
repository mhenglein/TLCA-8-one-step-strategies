import FrontierResearch.LayersAlgebra

/-! A substitution can expose a lambda at a function link. If every
inserted lambda has zero budget on the side being developed, this new
redex waits. The round then commutes with substitution, including under
binders and through a contracting application. -/
namespace FrontierResearch.Layers.Comm

variable {c : Bool} {d q : Mark} {b f a t : Timed}

def zero (c : Bool) (q : Mark) := q.budget c = 0
abbrev quiet (c : Bool) (t : Timed) := t.redex (zero c)

theorem mix_budget (d q : Mark) (c) :
    (d.mix q).budget c = min (d.budget c) (q.budget c) := by
  cases c <;> rfl

theorem next_zero (h : zero c q) : zero c q.next := by
  cases c <;> simp_all [zero, Mark.budget, Mark.next]

theorem mix_zero (d : Mark) (h : zero c q) : zero c (d.mix q) := by
  unfold zero at *
  rw [mix_budget, h, Nat.min_zero]

theorem bump_zero (h : zero c q) (t : Timed) : quiet c (LT.bump Mark.mix q t) := by
  cases t with
  | lam p b =>
    change (q.mix p).budget c = 0
    rw [mix_budget, show q.budget c = 0 from h, Nat.zero_min]
  | _ => trivial

theorem classify (c : Bool) (t : Timed) :
    quiet c t ∨ ∃ q b, t = .lam q b ∧ 0 < q.budget c := by
  cases t with
  | lam q b =>
    by_cases h : q.budget c = 0
    · exact .inl h
    · exact .inr ⟨q,b,rfl, Nat.pos_of_ne_zero h⟩
  | _ => exact .inl trivial

theorem lam (c : Bool) (q : Mark) (b : Timed) :
    round c (.lam q b) = .lam q (round c b) := rfl

theorem wait (h : quiet c f) (d : Mark) (a : Timed) :
    round c (.app d f a) = .app d (round c f) (round c a) := by
  cases f with
  | lam q b =>
    have e : q.budget c = 0 := h
    simp [round, LT.dev, select, e]
  | _ => rfl

theorem fire (h : 0 < q.budget c) (d : Mark) (b a : Timed) :
    round c (.app d (.lam q b) a) =
      LT.contract Mark.mix Mark.next d q (round c b) (round c a) := by
  simp [round, LT.dev, select, h]

theorem round_bump (c : Bool) (p : Mark) (t : Timed) :
    round c (LT.bump Mark.mix p t) = LT.bump Mark.mix p (round c t) := by
  cases t with
  | app d f a =>
    rcases classify c f with h|⟨q,b,rfl,h⟩
    · rw [LT.bump, wait h, wait h, LT.bump]
    · rw [LT.bump, fire h, fire h, LT.contract_bump markLaws]
  | _ => rfl

theorem redex_ren {P : Mark → Prop} (r : Nat → Nat) (h : t.redex P) :
    (LT.ren r t).redex P := by
  cases t <;> exact h

theorem round_ren (c : Bool) (r : Nat → Nat) (t : Timed) :
    round c (LT.ren r t) = LT.ren r (round c t) := by
  induction t generalizing r with
  | var => rfl
  | lam q t ih => rw [LT.ren, lam, ih, lam, LT.ren]
  | app d f a ih jh =>
    rcases classify c f with h|⟨q,b,rfl,h⟩
    · rw [LT.ren, wait (redex_ren r h), wait h, LT.ren, ih, jh]
    · have u := ih r
      rw [LT.ren, lam, lam, LT.ren] at u
      rw [LT.ren, LT.ren, fire h, fire h, LT.ren_contract, (LT.lam.inj u).2, jh]

def guarded (P : Mark → Prop) (σ : LT.Sub Mark) :=
  ∀ i u, σ i = .inr u → u.redex P

theorem guarded_up {P : Mark → Prop} {σ : LT.Sub Mark} (h : guarded P σ) :
    guarded P (LT.up σ) := by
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
      exact redex_ren _ (h _ _ r)

theorem redex_sub {P : Mark → Prop} (p : ∀ d q : Mark, P q → P (d.mix q))
    {σ : LT.Sub Mark} (h : guarded P σ) (r : t.redex P) :
    (LT.sub Mark.mix σ t).redex P := by
  cases t with
  | var d i =>
    rw [LT.sub]
    cases e : σ i with
    | inl => trivial
    | inr u =>
      have g := h _ _ e
      cases u with
      | lam q b => exact p _ _ g
      | _ => trivial
  | _ => exact r

def transformed (c : Bool) (σ : LT.Sub Mark) : LT.Sub Mark :=
  fun i => match σ i with
    | .inl j => .inl j
    | .inr t => .inr (round c t)

theorem transformed_up (c : Bool) (σ : LT.Sub Mark) :
    transformed c (LT.up σ) = LT.up (transformed c σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    cases e : σ j <;> simp only [LT.up, transformed, e, round_ren]

theorem round_sub {σ : LT.Sub Mark} (h : guarded (zero c) σ) (t : Timed) :
    round c (LT.sub Mark.mix σ t) = LT.sub Mark.mix (transformed c σ) (round c t) := by
  induction t generalizing σ with
  | var d i =>
    change round c (LT.sub Mark.mix σ (.var d i)) =
      LT.sub Mark.mix (transformed c σ) (.var d i)
    cases e : σ i <;> simp only [LT.sub, transformed, e, round_bump] <;> rfl
  | lam q t ih =>
    rw [LT.sub, lam, ih (guarded_up h), lam, LT.sub, transformed_up]
  | app d f a ih jh =>
    rcases classify c f with r|⟨q,b,rfl,r⟩
    · have u := redex_sub (fun d _ e => mix_zero d e) h r
      rw [LT.sub, wait u, wait r, LT.sub, ih h, jh h]
    · have u := ih (σ := σ) h
      rw [LT.sub, lam, lam, LT.sub] at u
      rw [LT.sub, LT.sub, fire r, fire r, LT.sub_contract markLaws,
          (LT.lam.inj u).2, jh h]

theorem round_contract (h : zero c q) (d : Mark) (b a : Timed) :
    round c (LT.contract Mark.mix Mark.next d q b a) =
      LT.contract Mark.mix Mark.next d q (round c b) (round c a) := by
  have guard : guarded (zero c) (LT.top (LT.bump Mark.mix q.next a)) := by
    intro i u e
    cases i with
    | zero => cases e; exact bump_zero (next_zero h) a
    | succ => contradiction
  have top : transformed c (LT.top (LT.bump Mark.mix q.next a)) =
      LT.top (LT.bump Mark.mix q.next (round c a)) := by
    funext i
    cases i with
    | zero => exact congrArg Sum.inr (round_bump c q.next a)
    | succ => rfl
  rw [LT.contract, round_bump, round_sub guard, top, LT.contract]

end FrontierResearch.Layers.Comm
