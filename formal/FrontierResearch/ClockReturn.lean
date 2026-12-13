import FrontierResearch.ClockTerms

/-! All descendants of the initial clock have a fast way back.
The bound counts applications. Replacing a variable by I adds none. -/
namespace FrontierResearch.Clock
open Beta Tm Strategy Diagonal
local infixl:70 " ⬝ " => Tm.app

def apps : Tm → Nat
  | var _ => 0
  | lam t => apps t
  | app t u => apps t + apps u + 1

/-- The parameter is either the outer I or index zero under a binder. -/
inductive Form : Tm → Tm → Prop
  | base (a) : Form a (D ⬝ a)
  | layer (a) {t} : Form (var 0) t → Form a (lam (var 0 ⬝ t) ⬝ a)
  | more {a t} : Form a t → Form a (a ⬝ t)

variable {a t u : Tm}

theorem scope (h : Form a t) (p : ClosedAt 1 a) : ClosedAt 1 t := by
  induction h with
  | base => exact ⟨by simp [D,R,ClosedAt],p⟩
  | @layer _ w _ ih =>
    have c : Closed (lam (var 0 ⬝ w)) := ⟨Nat.zero_lt_succ _,ih (Nat.zero_lt_succ _)⟩
    exact ⟨weaken c,p⟩
  | more _ ih => exact ⟨p,ih p⟩

theorem insert (h : Form (var 0) t) (z : apps a = 0) :
    Form a (beta t a) ∧ apps (beta t a) = apps t := by
  generalize eq : var 0 = x at h
  induction h with
  | base =>
    subst_vars
    have d : Closed D := by simp [D,R,Closed,ClosedAt]
    have k : beta (D ⬝ var 0) a = D ⬝ a :=
      congrArg (fun x => x ⬝ a) (substClosed d (betaSub a) (by intros; omega))
    rw [k]
    exact ⟨.base _,by simp [apps,z]⟩
  | @layer _ w e _ =>
    subst_vars
    have d : Closed (lam (var 0 ⬝ w)) := ⟨Nat.zero_lt_succ _,scope e (Nat.zero_lt_succ _)⟩
    have k : beta (lam (var 0 ⬝ w) ⬝ var 0) a = lam (var 0 ⬝ w) ⬝ a :=
      congrArg (fun x => x ⬝ a) (substClosed d (betaSub a) (by intros; omega))
    rw [k]
    exact ⟨.layer a e,by simp [apps,z]⟩
  | more _ ih =>
    subst_vars
    have k := ih rfl
    exact ⟨.more k.1,by change apps (a ⬝ beta _ a) = _; rw [apps,z,k.2]; rfl⟩

theorem stable (h : Form a t) (v : a = var 0 ∨ a = I) (e : Step t u) :
    Form a u := by
  have no {t y} (s : t = var 0 ∨ t = I) (p : Step t y) : False := by
    have m := (mem_steps_iff_step _ _).mpr p
    rcases s with rfl|rfl <;> exact List.not_mem_nil m
  induction h generalizing u with
  | base a =>
    cases e with
    | appLeft r =>
      have eq := List.mem_singleton.mp (show _ ∈ [lam (var 0 ⬝ (D ⬝ var 0))] from
        (mem_steps_iff_step _ _).mpr r)
      subst_vars
      exact .layer _ (.base _)
    | appRight r => exact (no v r).elim
  | layer a k ih =>
    cases e with
    | root =>
      have z : apps a = 0 := by rcases v with rfl|rfl <;> rfl
      exact .more (insert k z).1
    | appLeft r =>
      cases r with
      | lam b =>
        cases b with
        | appRight p => exact .layer _ (ih (.inl rfl) p)
        | appLeft p => cases p
    | appRight r => exact (no v r).elim
  | more k ih =>
    cases e with
    | appLeft r => exact (no v r).elim
    | appRight r => exact .more (ih v r)
    | root =>
      rcases v with p|p
      · cases p
      cases p
      exact k

theorem form (r : Multi G t) : Form I t := by
  induction r with
  | refl => exact .base _
  | tail _ k ih => exact stable ih (.inr rfl) k

end FrontierResearch.Clock
