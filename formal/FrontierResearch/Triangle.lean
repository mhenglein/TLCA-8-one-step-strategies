import FrontierResearch.Beta

/-! Substitution compatibility and Takahashi's triangle for parallel beta. -/
namespace FrontierResearch.Beta
open Tm

def under (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => r i + 1

def ren (r : Nat → Nat) : Tm → Tm
  | .var i => .var (r i)
  | .lam b => .lam (ren (under r) b)
  | .app f a => .app (ren r f) (ren r a)

theorem shift_eq (t : Tm) : shift 1 t = ren Nat.succ t := by
  suffices ∀ k, shiftAt 1 k t = ren (fun i => if k ≤ i then i+1 else i) t by
    simpa [shift] using this 0
  intro k
  induction t generalizing k with
  | var i => simp [shiftAt,ren]; split <;> rfl
  | app f a ih jh => simp [shiftAt,ren,ih,jh]
  | lam b ih =>
    simp only [shiftAt,ren,ih]
    congr 2
    funext i
    cases i <;> simp [under]
    split <;> rfl

theorem rr (r s : Nat → Nat) (t : Tm) : ren r (ren s t) = ren (fun i => r (s i)) t := by
  induction t generalizing r s with
  | var => rfl
  | app f a ih jh => simp [ren,ih,jh]
  | lam b ih =>
    simp only [ren,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sr (σ : Nat → Tm) (r : Nat → Nat) (t : Tm) :
    subst σ (ren r t) = subst (fun i => σ (r i)) t := by
  induction t generalizing σ r with
  | var => rfl
  | app f a ih jh => simp [ren,subst,ih,jh]
  | lam b ih =>
    simp only [ren,subst,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem rs (r : Nat → Nat) (σ : Nat → Tm) (t : Tm) :
    ren r (subst σ t) = subst (fun i => ren r (σ i)) t := by
  induction t generalizing r σ with
  | var => rfl
  | app f a ih jh => simp [ren,subst,ih,jh]
  | lam b ih =>
    simp only [ren,subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => simp only [up,shift_eq,rr]; rfl

theorem ss (σ τ : Nat → Tm) (t : Tm) :
    subst σ (subst τ t) = subst (fun i => subst σ (τ i)) t := by
  induction t generalizing σ τ with
  | var => rfl
  | app f a ih jh => simp [subst,ih,jh]
  | lam b ih =>
    simp only [subst,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ => simp only [up,shift_eq,sr,rs]

theorem sid (t : Tm) : subst Tm.var t = t := by
  induction t with
  | var => rfl
  | app f a ih jh => simp [subst,ih,jh]
  | lam b ih =>
    have h : up Tm.var = Tm.var := by funext i; cases i <;> rfl
    simp only [subst,h,ih]

theorem renBeta (r : Nat → Nat) (b a : Tm) :
    ren r (beta b a) = beta (ren (under r) b) (ren r a) := by
  rw [beta,beta,rs,sr]
  congr 1
  funext i
  cases i <;> rfl

theorem subBeta (σ : Nat → Tm) (b a : Tm) :
    subst σ (beta b a) = beta (subst (up σ) b) (subst σ a) := by
  rw [beta,beta,ss,ss]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [up,betaSub,subst,shift_eq,sr]
    exact (sid (σ i)).symm

theorem Par.rename {x y} (h : Par x y) (r : Nat → Nat) : Par (ren r x) (ren r y) := by
  induction h generalizing r with
  | var => exact .var _
  | app _ _ ih jh => exact .app (ih r) (jh r)
  | lam _ ih => exact .lam (ih (under r))
  | beta _ _ ih jh =>
    rw [renBeta]
    exact .beta (ih (under r)) (jh r)

theorem upPar {σ τ} (p : ∀ i, Par (σ i) (τ i)) : ∀ i, Par (up σ i) (up τ i)
  | 0 => .var _
  | i+1 => by simp only [up,shift_eq]; exact (p i).rename _

theorem Par.sub {x y} (h : Par x y) {σ τ} (p : ∀ i, Par (σ i) (τ i)) :
    Par (subst σ x) (subst τ y) := by
  induction h generalizing σ τ with
  | var i => exact p i
  | app _ _ ih jh => exact .app (ih p) (jh p)
  | lam _ ih => exact .lam (ih (upPar p))
  | beta _ _ ih jh =>
    rw [subBeta]
    exact .beta (ih (upPar p)) (jh p)

theorem par_star {x y : Tm} (h : Par x y) : Par y (star x) := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | @app f f' a a' hf _ ih jh =>
    cases f with
    | var => exact .app ih jh
    | app => exact .app ih jh
    | lam b =>
      cases hf with
      | lam hb =>
        cases ih with
        | lam h => exact .beta h jh
  | @beta b b' a a' _ _ ih jh =>
    change Par (subst (betaSub a') b') (subst (betaSub (star a)) (star b))
    apply ih.sub
    intro i
    cases i with
    | zero => exact jh
    | succ => exact .var _

end FrontierResearch.Beta
