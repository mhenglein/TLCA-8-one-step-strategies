import FrontierResearch.LayersTimeMarks

/-! Newly exposed lambdas can appear in function position through a
substitution or the root returned by a contraction. Both receive a mark
with the new time. -/
namespace FrontierResearch.Layers.Time

variable {k : Counts} {d q : Mark} {t b a : Timed} {σ : LT.Sub Mark}

theorem renRedex (ρ : Nat → Nat) (h : t.redex (Ready k)) :
    (t.ren ρ).redex (Ready k) := by
  cases t <;> exact h

theorem Good.ren (g : Good k t) (ρ : Nat → Nat) : Good k (t.ren ρ) := by
  induction t generalizing ρ with
  | var => exact goodVar g.root
  | lam _ _ ih => exact goodLam g.root (ih g.body _)
  | app _ _ _ ihf iha =>
    exact goodApp g.root (renRedex ρ g.redexes.1) (ihf g.fn ρ) (iha g.arg ρ)

def SubOk (k : Counts) (σ : LT.Sub Mark) :=
  ∀ i t, σ i = .inr t → Insert k t

theorem SubOk.up (h : SubOk k σ) : SubOk k (LT.up σ) := by
  intro i v e
  cases i with
  | zero => cases e
  | succ i =>
    cases s : σ i with
    | inl j => rw [LT.up,s] at e; cases e
    | inr t =>
      rw [LT.up,s] at e
      have eq : t.ren Nat.succ = v := Sum.inr.inj e
      subst v
      have g := h _ _ s
      exact ⟨g.1.ren _,renRedex _ g.2⟩

theorem SubOk.redex (h : SubOk k σ) (p : Limit k t.root) (r : t.redex (Ready k)) :
    (t.sub Mark.mix σ).redex (Ready k) := by
  cases t with
  | var q i =>
    cases s : σ i with
    | inl => rw [LT.sub,s]; exact True.intro
    | inr => rw [LT.sub,s]; exact ((h _ _ s).bump p).2
  | lam => exact r
  | app => exact True.intro

theorem Good.sub (g : Good k t) (h : SubOk k σ) : Good k (t.sub Mark.mix σ) := by
  induction t generalizing σ with
  | var q i =>
    cases s : σ i with
    | inl => rw [LT.sub,s]; exact goodVar g.root
    | inr => rw [LT.sub,s]; exact (h _ _ s).1.bump g.root
  | lam _ _ ih => exact goodLam g.root (ih g.body h.up)
  | app _ _ _ ihf iha =>
    exact goodApp g.root (h.redex g.fn.root g.redexes.1) (ihf g.fn h) (iha g.arg h)

theorem Insert.top (g : Insert k t) : SubOk k (LT.top t) := by
  intro i u e
  cases i with
  | zero =>
    have eq : t = u := Sum.inr.inj e
    exact eq ▸ g
  | succ => cases e

theorem contract (p : Limit k d) (r : Ready k q.next) (body : Good k b) (arg : Good k a) :
    Insert k (LT.contract Mark.mix Mark.next d q b a) :=
  (body.sub (arg.insert r).top).insert (p.mixReady r)

end FrontierResearch.Layers.Time
