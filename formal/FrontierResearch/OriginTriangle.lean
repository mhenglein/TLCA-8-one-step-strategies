import FrontierResearch.OriginTerm

/-! Takahashi's triangle with constructor identities. In a parallel
derivation, its complement goes from the target to the full marked
development of its source. -/
namespace FrontierResearch.Origin
open Term
variable {a b u v x y z : Term}

theorem rr (r s : Nat → Nat) (t : Term) : ren r (ren s t) = ren (fun i => r (s i)) t := by
  induction t generalizing r s with
  | var => rfl
  | app _ f a ih jh => simp [ren,ih,jh]
  | lam _ b ih =>
    simp only [ren,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sr (σ : Nat → Term) (r : Nat → Nat) (t : Term) :
    subst σ (ren r t) = subst (fun i => σ (r i)) t := by
  induction t generalizing σ r with
  | var => rfl
  | app _ f a ih jh => simp [ren,subst,ih,jh]
  | lam _ b ih =>
    simp only [ren,subst,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem rs (r : Nat → Nat) (σ : Nat → Term) (t : Term) :
    ren r (subst σ t) = subst (fun i => ren r (σ i)) t := by
  induction t generalizing r σ with
  | var => rfl
  | app _ f a ih jh => simp [ren,subst,ih,jh]
  | lam _ b ih =>
    simp only [ren,subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => simp only [up,rr]; rfl

theorem ss (σ τ : Nat → Term) (t : Term) :
    subst σ (subst τ t) = subst (fun i => subst σ (τ i)) t := by
  induction t generalizing σ τ with
  | var => rfl
  | app _ f a ih jh => simp [subst,ih,jh]
  | lam _ b ih =>
    simp only [subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => simp only [up,sr,rs]

theorem sid (t : Term) : subst Term.var t = t := by
  induction t with
  | var => rfl
  | app _ f a ih jh => simp [subst,ih,jh]
  | lam _ b ih =>
    have h : up Term.var = Term.var := by funext i; cases i <;> rfl
    simp only [subst,h,ih]

theorem renBeta (r : Nat → Nat) (b a : Term) :
    ren r (beta b a) = beta (ren (Beta.under r) b) (ren r a) := by
  rw [beta,beta,rs,sr]
  congr 1
  funext i
  cases i <;> rfl

theorem subBeta (σ : Nat → Term) (b a : Term) :
    subst σ (beta b a) = beta (subst (up σ) b) (subst σ a) := by
  rw [beta,beta,ss,ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [up,arg,subst,sr]
    exact (sid (σ i)).symm

theorem Parallel.rename {x y} (h : Parallel x y) (r : Nat → Nat) : Parallel (ren r x) (ren r y) := by
  induction h generalizing r with
  | var => exact .var _
  | app _ _ ih jh => exact .app (ih r) (jh r)
  | lam _ ih => exact .lam (ih (Beta.under r))
  | beta _ _ ih jh =>
    rw [renBeta]
    exact .beta (ih (Beta.under r)) (jh r)

theorem upPar {σ τ} (p : ∀ i, Parallel (σ i) (τ i)) : ∀ i, Parallel (up σ i) (up τ i)
  | 0 => .var _
  | i+1 => by simp only [up]; exact (p i).rename _

theorem Parallel.sub {x y} (h : Parallel x y) {σ τ} (p : ∀ i, Parallel (σ i) (τ i)) :
    Parallel (subst σ x) (subst τ y) := by
  induction h generalizing σ τ with
  | var i => exact p i
  | app _ _ ih jh => exact .app (ih p) (jh p)
  | lam _ ih => exact .lam (ih (upPar p))
  | beta _ _ ih jh =>
    rw [subBeta]
    exact .beta (ih (upPar p)) (jh p)

theorem triangle {x y : Term} (h : Parallel x y) : Parallel y (dev x) := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | @app _ f f' a a' hf _ ih jh =>
    cases f with
    | var => exact .app ih jh
    | app => exact .app ih jh
    | lam _ b =>
      cases hf with
      | lam hb =>
        cases ih with
        | lam h => exact .beta h jh
  | @beta _ _ b b' a a' _ _ ih jh =>
    change Parallel (subst (arg a') b') (subst (arg (dev a)) (dev b))
    apply ih.sub
    intro i
    cases i with
    | zero => exact jh
    | succ => exact .var _


end FrontierResearch.Origin
