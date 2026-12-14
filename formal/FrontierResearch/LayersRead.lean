import FrontierResearch.LayersMap

/-! Changing labels before a round and reading one coordinate afterwards. -/
namespace FrontierResearch.Layers.LT
open Beta
variable {α β γ : Type}

theorem every_fn (P : β → Prop) (g : α → β) (t : LT α) :
    (t.fn g).every P ↔ t.every (fun a => P (g a)) := by
  induction t with
  | var => rfl
  | lam _ _ ih => exact ih
  | app _ f a ih jh =>
    simp only [fn,every,ih,jh]
    cases f <;> rfl

theorem every_true (t : LT α) (P : α → Prop) (h : ∀ q, P q) : t.every P := by
  induction t with
  | var => trivial
  | lam _ _ ih => exact ih
  | app _ f _ ih jh =>
    refine ⟨?_,ih,jh⟩
    cases f <;> simp [redex,h]

theorem rep_succ (f : LT α → LT α) (t : LT α) (n : Nat) :
    rep f t (n+1) = rep f (f t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,ih]; rfl

theorem rep_map (f : LT α → LT α) (g : LT β → LT β) (h : LT α → LT β)
    (e : ∀ t, h (f t) = g (h t)) (t : LT α) (n : Nat) :
    h (rep f t n) = rep g (h t) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,e,ih]; rfl

theorem dev_beta (μ : α → α → α) (ν : α → α) (test : α → Bool)
    (d q : α) (b a : LT α) :
    dev μ ν test (.app d (.lam q b) a) =
      if test q then contract μ ν d q (dev μ ν test b) (dev μ ν test a)
      else .app d (.lam q (dev μ ν test b)) (dev μ ν test a) := by
  rfl

theorem dev_par (μ : α → α → α) (ν : α → α) (test : α → Bool)
    (t : LT α) : Par t.erase (dev μ ν test t).erase := by
  induction t with
  | var => exact .var _
  | lam _ _ ih => exact .lam ih
  | app d f a ih jh =>
    cases f with
    | var | app => exact .app ih jh
    | lam q b =>
      rw [dev_beta]
      split
      · rw [erase_contract]
        simp only [erase,dev] at ih
        cases ih with
        | lam h => exact .beta h jh
      · exact .app ih jh

theorem fn_dev {μ : α → α → α} {ν : α → α} {η : β → β → β} {ω : β → β}
    {test : α → Bool} {check : β → Bool} {g : α → β}
    (h : Hom μ η g) (z : ∀ q, test q = check (g q))
    (e : ∀ q, test q = true → g (ν q) = ω (g q)) (t : LT α) :
    (dev μ ν test t).fn g = dev η ω check (t.fn g) := by
  induction t with
  | var => rfl
  | lam _ _ ih => simp only [dev,fn,ih]
  | app d f a ih jh =>
    cases f with
    | var | app => exact congr (congrArg (app (g d)) ih) jh
    | lam q b =>
      have i : fn g (dev μ ν test b) = dev η ω check (fn g b) := by
        simpa only [fn,dev,lam.injEq,true_and] using ih
      rw [dev_beta,fn,fn,dev_beta,← z]
      split
      · next w => rw [fn_contract h (e q w),i,jh]
      · rw [fn,fn,i,jh]

end FrontierResearch.Layers.LT
