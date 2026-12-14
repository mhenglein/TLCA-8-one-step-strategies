import FrontierResearch.LayersBudget

/-! The depth counts budgets at immediate redexes only. Any newly
exposed lambda inherits at most the predecessor of the contracting
budget, both when inserted at a variable and when returned at the root. -/
namespace FrontierResearch.Layers
namespace Depth

variable {n d q : Nat} {t u f a b : Credit} {σ : LT.Sub Nat}

def AtRoot (n : Nat) (t : Credit) := t.redex (· ≤ n)
def Insert (n : Nat) (t : Credit) := depth n t ∧ AtRoot n t

theorem renRoot (r : Nat → Nat) (h : AtRoot n t) : AtRoot n (t.ren r) := by
  cases t <;> exact h

theorem ren (r : Nat → Nat) (h : depth n t) : depth n (t.ren r) := by
  induction t generalizing r with
  | var => exact True.intro
  | lam _ _ ih => exact ih _ h
  | app _ _ _ ihf iha => exact ⟨renRoot r h.1,ihf r h.2.1,iha r h.2.2⟩

theorem bump (q : Nat) (h : depth n t) : depth n (t.bump min q) := by
  cases t <;> exact h

theorem Insert.bump (q : Nat) (h : Insert n t) : Insert n (t.bump min q) := by
  refine ⟨Depth.bump q h.1,?_⟩
  cases t with
  | lam => exact Nat.le_trans (Nat.min_le_right _ _) h.2
  | _ => exact True.intro

theorem insert (p : q ≤ n) (h : depth n t) : Insert n (t.bump min q) := by
  refine ⟨bump q h,?_⟩
  cases t with
  | lam => exact Nat.le_trans (Nat.min_le_left _ _) p
  | _ => exact True.intro

def SubOk (n : Nat) (σ : LT.Sub Nat) :=
  ∀ i t, σ i = .inr t → Insert n t

theorem SubOk.up (h : SubOk n σ) : SubOk n (LT.up σ) := by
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
      exact ⟨ren _ g.1,renRoot _ g.2⟩

theorem Insert.top (h : Insert n t) : SubOk n (LT.top t) := by
  intro i u e
  cases i with
  | zero =>
    have eq : t = u := Sum.inr.inj e
    exact eq ▸ h
  | succ => cases e

theorem SubOk.root (h : SubOk n σ) (r : AtRoot n t) :
    AtRoot n (t.sub min σ) := by
  cases t with
  | var q i =>
    cases s : σ i with
    | inl => rw [LT.sub,s]; exact True.intro
    | inr => rw [LT.sub,s]; exact ((h _ _ s).bump q).2
  | lam => exact r
  | app => exact True.intro

theorem sub (g : depth n t) (h : SubOk n σ) : depth n (t.sub min σ) := by
  induction t generalizing σ with
  | var q i =>
    cases s : σ i with
    | inl => rw [LT.sub,s]; exact True.intro
    | inr => rw [LT.sub,s]; exact bump q (h _ _ s).1
  | lam _ _ ih => exact ih g h.up
  | app _ _ _ ihf iha =>
    exact ⟨h.root g.1,ihf g.2.1 h,iha g.2.2 h⟩

theorem contract (p : q.pred ≤ n) (body : depth n b) (arg : depth n a) :
    Insert n (LT.contract min Nat.pred d q b a) :=
  insert (Nat.le_trans (Nat.min_le_right _ _) p) (sub body (insert p arg).top)

theorem preserve (h : Perm t u) (p : depth n t) :
    depth n u ∧ (AtRoot n t → AtRoot n u) := by
  induction h with
  | var => exact ⟨True.intro,id⟩
  | lam _ ih => exact ⟨(ih p).1,id⟩
  | app _ _ ihf iha =>
    obtain ⟨f,r⟩ := ihf p.2.1
    exact ⟨⟨r p.1,f,(iha p.2.2).1⟩,fun _ => True.intro⟩
  | @beta d q b b' a a' _ _ _ ihb iha =>
    have le : q ≤ n := p.1
    have g := contract (d := d) (Nat.le_trans (Nat.pred_le q) le)
      (b := b') (ihb p.2.1).1 (iha p.2.2).1
    exact ⟨g.1,fun _ => g.2⟩

/-- A full greedy development removes all positive old redexes.
Each new redex has budget at most n. -/
theorem develop (p : depth (n+1) t) :
    depth n (greedy t) ∧ (AtRoot n t → AtRoot n (greedy t)) := by
  induction t with
  | var => exact ⟨True.intro,id⟩
  | lam _ _ ih => exact ⟨(ih p).1,id⟩
  | app d f a ihf iha =>
    obtain ⟨u,r⟩ := ihf p.2.1
    have v := (iha p.2.2).1
    cases f with
    | var | app => exact ⟨⟨r True.intro,u,v⟩,fun _ => True.intro⟩
    | lam q b =>
      cases q with
      | zero => exact ⟨⟨r (Nat.zero_le _),u,v⟩,fun _ => True.intro⟩
      | succ q =>
        have le : q+1 ≤ n+1 := p.1
        have g := contract (d := d) (q := q+1) (b := greedy b) (Nat.le_of_succ_le_succ le) u v
        exact ⟨g.1,fun _ => g.2⟩

theorem incRoot (p : AtRoot n t) : AtRoot (n+1) (inc t) := by
  cases t with
  | lam => exact Nat.succ_le_succ p
  | _ => exact True.intro

theorem increase (p : depth n t) : depth (n+1) (inc t) := by
  induction t with
  | var => exact True.intro
  | lam _ _ ih => exact ih p
  | app _ _ _ ihf iha => exact ⟨incRoot p.1,ihf p.2.1,iha p.2.2⟩

theorem rootZero (p : AtRoot 0 t) : t.redex (· = 0) := by
  cases t with
  | lam => exact Nat.eq_zero_of_le_zero p
  | _ => exact True.intro

theorem zero (p : depth 0 t) : normal t := by
  induction t with
  | var => exact True.intro
  | lam _ _ ih => exact ih p
  | app _ _ _ ihf iha => exact ⟨rootZero p.1,ihf p.2.1,iha p.2.2⟩

theorem iterate (k : Nat) (p : depth (n+k) t) : depth n (LT.rep greedy t k) := by
  induction k generalizing n with
  | zero => exact p
  | succ k ih =>
    rw [show n+k.succ = n+1+k by omega] at p
    exact (develop (ih p)).1

end Depth

variable {t u : Credit} {n : Nat}

theorem perm_depth (h : Perm t u) (p : depth n t) : depth n u :=
  (Depth.preserve h p).1

theorem greedy_depth (p : depth (n+1) t) : depth n (greedy t) :=
  (Depth.develop p).1

theorem advance_depth (p : depth n t) : depth n (advance t) :=
  greedy_depth (Depth.increase p)

theorem greedy_normal (p : depth n t) : normal (LT.rep greedy t n) :=
  Depth.zero (Depth.iterate n (by simpa using p))

end FrontierResearch.Layers
