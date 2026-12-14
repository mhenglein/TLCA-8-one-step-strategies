import FrontierResearch.LayersBudget

/-! Erasure and change of labels commute with substitution. -/
namespace FrontierResearch.Layers.LT
open Beta
variable {α β : Type}

theorem erase_fn (g : α → β) (t : LT α) : (t.fn g).erase = t.erase := by
  induction t <;> simp_all [fn,erase]

theorem fn_fn {γ : Type} (g : β → γ) (f : α → β) (t : LT α) :
    (t.fn f).fn g = t.fn (fun i => g (f i)) := by
  induction t <;> simp_all [fn]

theorem erase_mark (q : α) (t : Tm) : (mark q t).erase = t := by
  induction t <;> simp_all [erase,mark]

theorem erase_bump (μ : α → α → α) (d : α) (t : LT α) :
    (t.bump μ d).erase = t.erase := by
  cases t <;> rfl

theorem erase_ren (r : Nat → Nat) (t : LT α) :
    (t.ren r).erase = Beta.ren r t.erase := by
  have e : under = Beta.under := by funext f i; cases i <;> rfl
  induction t generalizing r <;> simp_all [erase,ren,Beta.ren]

def plainSub (σ : Sub α) (i : Nat) : Tm :=
  match σ i with
  | .inl j => .var j
  | .inr t => t.erase

theorem erase_sub (μ : α → α → α) (σ : Sub α) (t : LT α) :
    (t.sub μ σ).erase = Tm.subst (plainSub σ) t.erase := by
  induction t generalizing σ with
  | var q i => cases h : σ i <;> simp [erase,sub,plainSub,h,erase_bump,Tm.subst]
  | app _ _ _ ih jh => simp [erase,sub,ih,jh,Tm.subst]
  | lam d b ih =>
    have e : plainSub (up σ) = Tm.up (plainSub σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        cases h : σ i <;> simp [plainSub,up,h,Tm.up,shift_eq,erase_ren,Beta.ren]
    simp only [erase,sub,ih,Tm.subst,e]

theorem erase_contract (μ : α → α → α) (ν : α → α) (d q : α) (b a : LT α) :
    (LT.contract μ ν d q b a).erase = Beta.Tm.beta b.erase a.erase := by
  rw [contract,erase_bump,erase_sub,Tm.beta]
  congr 1
  funext i
  cases i with
  | zero => simp [top,plainSub,erase_bump,Tm.betaSub]
  | succ => rfl

theorem fn_ren (g : α → β) (r : Nat → Nat) (t : LT α) :
    (t.ren r).fn g = (t.fn g).ren r := by
  induction t generalizing r <;> simp_all [fn,ren]

variable {μ : α → α → α} {η : β → β → β} {g : α → β}

def Hom (μ : α → α → α) (η : β → β → β) (g : α → β) :=
  ∀ a b, g (μ a b) = η (g a) (g b)

theorem fn_bump (h : Hom μ η g) (d : α) (t : LT α) :
    (t.bump μ d).fn g = (t.fn g).bump η (g d) := by
  cases t <;> simp [fn,bump,h _ _]

def mapSub (g : α → β) (σ : Sub α) (i : Nat) : Sum Nat (LT β) :=
  match σ i with
  | .inl j => .inl j
  | .inr t => .inr (t.fn g)

theorem fn_sub (h : Hom μ η g) (σ : Sub α) (t : LT α) :
    (t.sub μ σ).fn g = (t.fn g).sub η (mapSub g σ) := by
  induction t generalizing σ with
  | var q i => cases e : σ i <;> simp [fn,sub,mapSub,e,fn_bump h]
  | app _ _ _ ih jh => simp [fn,sub,ih,jh]
  | lam d b ih =>
    have e : mapSub g (up σ) = up (mapSub g σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => cases h : σ i <;> simp [mapSub,up,h,fn_ren]
    simp only [fn,sub,ih,e]

theorem fn_contract (h : Hom μ η g) {ν : α → α} {ω : β → β} {q : α}
    (eq : g (ν q) = ω (g q)) (d : α) (b a : LT α) :
    (contract μ ν d q b a).fn g = contract η ω (g d) (g q) (b.fn g) (a.fn g) := by
  have e : mapSub g (top (bump μ (ν q) a)) = top (bump η (ω (g q)) (a.fn g)) := by
    funext i
    cases i with
    | zero => simp [mapSub,top,fn_bump h,eq]
    | succ => rfl
  simp only [contract,fn_bump h,h _ _,fn_sub h,e,eq]

end FrontierResearch.Layers.LT
