import FrontierResearch.LayersRounds

/-! Capture-avoiding substitution for labels combined by a commutative
associative operation. No distribution law for the successor is used. -/
namespace FrontierResearch.Layers
namespace LT

variable {α : Type} {μ : α → α → α}

structure JoinLaws (μ : α → α → α) : Prop where
  assoc : ∀ a b c, μ (μ a b) c = μ a (μ b c)
  comm : ∀ a b, μ a b = μ b a

theorem bump_bump (h : JoinLaws μ) (d q : α) (t : LT α) :
    bump μ d (bump μ q t) = bump μ (μ d q) t := by
  cases t <;> simp [bump,h.assoc]

theorem ren_bump (r : Nat → Nat) (d : α) (t : LT α) :
    ren r (bump μ d t) = bump μ d (ren r t) := by
  cases t <;> rfl

theorem sub_bump (h : JoinLaws μ) (σ : Sub α) (d : α) (t : LT α) :
    sub μ σ (bump μ d t) = bump μ d (sub μ σ t) := by
  cases t with
  | var q i => rw [bump,sub,sub]; cases σ i with
    | inl => rfl
    | inr => exact (bump_bump h _ _ _).symm
  | _ => rfl

theorem ren_ren (r s : Nat → Nat) (t : LT α) :
    ren r (ren s t) = ren (fun i => r (s i)) t := by
  induction t generalizing r s with
  | var => rfl
  | app _ _ _ ih jh => simp [ren,ih,jh]
  | lam _ _ ih =>
    simp only [ren,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sub_ren (σ : Sub α) (r : Nat → Nat) (t : LT α) :
    sub μ σ (ren r t) = sub μ (fun i => σ (r i)) t := by
  induction t generalizing σ r with
  | var => rfl
  | app _ _ _ ih jh => simp [ren,sub,ih,jh]
  | lam _ _ ih =>
    simp only [ren,sub,ih]
    congr 2
    funext i
    cases i <;> rfl

def afterRen (r : Nat → Nat) (v : Sum Nat (LT α)) : Sum Nat (LT α) :=
  match v with
  | .inl j => .inl (r j)
  | .inr u => .inr (ren r u)

theorem ren_sub (r : Nat → Nat) (σ : Sub α) (t : LT α) :
    ren r (sub μ σ t) = sub μ (fun i => afterRen r (σ i)) t := by
  induction t generalizing r σ with
  | var q i => cases h : σ i <;> simp [sub,h,afterRen,ren_bump,ren]
  | app _ _ _ ih jh => simp [ren,sub,ih,jh]
  | lam _ _ ih =>
    simp only [ren,sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => cases h : σ i <;> simp only [up,h,afterRen,ren_ren] <;> rfl

def afterSub (μ : α → α → α) (σ : Sub α) (v : Sum Nat (LT α)) : Sum Nat (LT α) :=
  match v with
  | .inl j => σ j
  | .inr u => .inr (sub μ σ u)

theorem sub_sub (h : JoinLaws μ) (σ τ : Sub α) (t : LT α) :
    sub μ σ (sub μ τ t) = sub μ (fun i => afterSub μ σ (τ i)) t := by
  induction t generalizing σ τ with
  | var q i => cases g : τ i <;> simp [sub,g,afterSub,sub_bump h]
  | app _ _ _ ih jh => simp [sub,ih,jh]
  | lam _ _ ih =>
    simp only [sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      cases g : τ i with
      | inl j => simp [up,g,afterSub]
      | inr u =>
        simp only [up,g,afterSub,sub_ren,ren_sub]
        rfl

theorem sub_id (t : LT α) : sub μ Sum.inl t = t := by
  have e : up (α := α) Sum.inl = Sum.inl := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

theorem ren_contract (r : Nat → Nat) (next : α → α) (d q : α) (b a : LT α) :
    ren r (contract μ next d q b a) =
      contract μ next d q (ren (under r) b) (ren r a) := by
  rw [contract,contract,ren_bump,ren_sub,sub_ren]
  congr 2
  funext i
  cases i with
  | zero => simp [afterRen,under,top,ren_bump]
  | succ => rfl

theorem sub_contract (h : JoinLaws μ) (σ : Sub α) (next : α → α)
    (d q : α) (b a : LT α) :
    sub μ σ (contract μ next d q b a) =
      contract μ next d q (sub μ (up σ) b) (sub μ σ a) := by
  rw [contract,contract,sub_bump h,sub_sub h,sub_sub h]
  congr 2
  funext i
  cases i with
  | zero => simp [top,afterSub,up,sub_bump h]
  | succ i =>
    cases g : σ i with
    | inl j => simp [top,up,afterSub,g]
    | inr u =>
      simp only [top,afterSub,up,g,sub_ren]
      exact congrArg Sum.inr (sub_id (μ := μ) u).symm

theorem contract_bump (h : JoinLaws μ) (next : α → α)
    (p d q : α) (b a : LT α) :
    contract μ next (μ p d) q b a = bump μ p (contract μ next d q b a) := by
  simp only [contract,bump_bump h,h.assoc]

end LT

theorem minLaws : LT.JoinLaws (α := Nat) min := ⟨Nat.min_assoc,Nat.min_comm⟩

theorem markLaws : LT.JoinLaws Mark.mix := by
  constructor
  · intros; simp [Mark.mix,Nat.min_assoc,Nat.max_assoc]
  · intros; simp [Mark.mix,Nat.min_comm,Nat.max_comm]

end FrontierResearch.Layers
