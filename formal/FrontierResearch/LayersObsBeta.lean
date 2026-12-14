import FrontierResearch.LayersObsSide

/-! A firing at either side erases the record at the other side.
This holds on the argument passed into the body as well as on the
result, so the two side-specific calls implement labelled substitution. -/
namespace FrontierResearch.Layers.Obs

variable {K n m : Nat} {A : Side K true} {B : Side K false}

theorem twice (a : Laws A n 0) (b : Laws B m 0) (d q : Mark) (v : Val A B) :
    Val.bump d (Val.bump q v) = Val.bump (d.mix q) v := by
  simp only [Val.bump, a.twice, b.twice]

theorem bump_lam (a : Laws A n 0) (b : Laws B m 0)
    (d q : Mark) (f : Val A B → Val A B) :
    Val.bump d (Val.lam q f) = Val.lam (d.mix q) f := by
  simp only [Val.bump, Val.lam, a.liftAbs, b.liftAbs]

theorem left_only (b : Laws B m 0) (q : Mark) (v : Val A B) (h : q.active true) :
    Val.bump q.next v = Val.fromL (change (A.raise q.next) v.left) := by
  have e : q.next.budget false = 0 := by
    change q.r - 1 = 0
    have u : q.r = 0 := h.2
    omega
  simp only [Val.bump, Val.fromL, Val.left, change, b.blocked _ _ e]

theorem right_only (a : Laws A n 0) (q : Mark) (v : Val A B) (h : q.active false) :
    Val.bump q.next v = Val.fromR (change (B.raise q.next) v.right) := by
  have e : q.next.budget true = 0 := by
    change q.l - 1 = 0
    have u : q.l = 0 := h.2
    omega
  simp only [Val.bump, Val.fromR, Val.right, change, a.blocked _ _ e]

theorem application (a : Laws A n 0) (b : Laws B m 0)
    (d q : Mark) (f : Val A B → Val A B) (v : Val A B) (h : q.allowed n m) :
    Val.app d (Val.lam q f) v =
      Val.bump (d.mix q.next) (f (Val.bump q.next v)) := by
  rw [← twice a b, Val.app]
  apply congrArg (Val.bump d)
  rcases h with ⟨e,u⟩ | ⟨e,u⟩
  · have y : A.fires (Val.lam q f).l = true :=
      (a.test q _ (Nat.zero_le _)).mpr ⟨e,u⟩
    rw [if_pos y, left_only b q v e, left_only b q _ e]
    simp only [Val.lam, a.applyAbs q _ _ (Nat.zero_le _) u e]
  · have y : B.fires (Val.lam q f).r = true :=
      (b.test q _ (Nat.zero_le _)).mpr ⟨e,u⟩
    have no : A.fires (Val.lam q f).l ≠ true := by
      intro yes
      have p : q.active true := A.active q _ yes
      exact Nat.ne_of_gt p.1 e.2
    rw [if_neg no, if_pos y, right_only a q v e, right_only a q _ e]
    simp only [Val.lam, b.applyAbs q _ _ (Nat.zero_le _) u e]

theorem eval_bump (a : Laws A n 0) (b : Laws B m 0)
    (ρ : Env A B) (q : Mark) (t : Timed) :
    eval ρ (LT.bump Mark.mix q t) = Val.bump q (eval ρ t) := by
  cases t with
  | var p i => exact (twice a b q p (ρ i)).symm
  | lam p t => exact (bump_lam a b q p (fun v => eval (push ρ v) t)).symm
  | app p f v =>
    simp only [LT.bump, eval, Val.app, twice a b]

theorem eval_ren (ρ η : Env A B) (σ : Nat → Nat)
    (e : ∀ i, ρ (σ i) = η i) (t : Timed) :
    eval ρ (LT.ren σ t) = eval η t := by
  induction t generalizing ρ η σ with
  | var p i => simp only [LT.ren, eval, e]
  | app p f v ih jh => simp only [LT.ren, eval, ih ρ η σ e, jh ρ η σ e]
  | lam p t ih =>
    rw [LT.ren, eval, eval]
    apply congrArg (Val.lam p)
    funext v
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ j => exact e j

def entry (ρ : Env A B) : Nat ⊕ Timed → Val A B
  | .inl i => ρ i
  | .inr t => eval ρ t

theorem entry_up (ρ η : Env A B) (σ : LT.Sub Mark)
    (e : ∀ i, entry ρ (σ i) = η i) (v : Val A B) (i : Nat) :
    entry (push ρ v) (LT.up σ i) = push η v i := by
  cases i with
  | zero => rfl
  | succ j =>
    have h := e j
    rw [LT.up]
    cases b : σ j with
    | inl k =>
      rw [b] at h
      exact h
    | inr t =>
      rw [b] at h
      exact (eval_ren (push ρ v) ρ Nat.succ (fun _ => rfl) t).trans h

theorem eval_sub (a : Laws A n 0) (b : Laws B m 0)
    (ρ η : Env A B) (σ : LT.Sub Mark)
    (e : ∀ i, entry ρ (σ i) = η i) (t : Timed) :
    eval ρ (LT.sub Mark.mix σ t) = eval η t := by
  induction t generalizing ρ η σ with
  | var q i =>
    rw [LT.sub, eval, ← e]
    cases σ i with
    | inl j => rfl
    | inr t => exact eval_bump a b ρ q t
  | app p f v ih jh => simp only [LT.sub, eval, ih ρ η σ e, jh ρ η σ e]
  | lam p t ih =>
    rw [LT.sub, eval, eval]
    apply congrArg (Val.lam p)
    funext v
    exact ih _ _ _ (entry_up ρ η σ e v)

theorem top_entry (ρ : Env A B) (u : Timed) (i : Nat) :
    entry ρ (LT.top u i) = push ρ (eval ρ u) i := by
  cases i <;> rfl

theorem preserve (a : Laws A n 0) (b : Laws B m 0) (ρ : Env A B)
    {t u : Timed} (h : Fire n m t u) : eval ρ t = eval ρ u := by
  induction h generalizing ρ with
  | @root d q t v e =>
    rw [LT.contract, eval_bump a b, eval_sub a b _ _ _ (top_entry _ _),
      eval_bump a b, eval, eval]
    exact application a b d q _ _ e
  | @lam d t u _ ih =>
    rw [eval, eval]
    exact congrArg (Val.lam d) (funext fun v => ih (push ρ v))
  | left _ ih => rw [eval, eval, ih]
  | right _ ih => rw [eval, eval, ih]

theorem sequence (a : Laws A n 0) (b : Laws B m 0) (ρ : Env A B)
    {t u : Timed} (h : Cofinal.Path (Fire n m) t u) : eval ρ t = eval ρ u := by
  induction h with
  | nil => rfl
  | cons e _ ih => exact (preserve a b ρ e).trans ih

end FrontierResearch.Layers.Obs
