import FrontierResearch.LayersBudget

/-! The parallel triangle with positive budgets. Bumping any incoming
root budget can change its use as a function in a larger term, but does
not change the lambda link of a redex already inside the term. -/
namespace FrontierResearch.Layers
open FrontierResearch.Layers.LT (up under)

variable {x y z u v : Credit}

namespace Perm

theorem refl (x : Credit) : Perm x x := by
  induction x with
  | var => exact .var _ _
  | lam _ _ ih => exact .lam ih
  | app _ _ _ ih jh => exact .app ih jh

theorem bump (e : Perm x y) (p : Nat) : Perm (x.bump min p) (y.bump min p) := by
  cases e with
  | var => exact .var _ _
  | lam h => exact .lam h
  | app h k => exact .app h k
  | beta a h k =>
    rw [← LT.contract_bump minLaws]
    exact .beta a h k

theorem rename (e : Perm x y) (r : Nat → Nat) : Perm (x.ren r) (y.ren r) := by
  induction e generalizing r with
  | var => exact .var _ _
  | lam _ ih => exact .lam (ih (under r))
  | app _ _ ih jh => exact .app (ih r) (jh r)
  | beta p _ _ ih jh =>
    rw [LT.ren_contract]
    exact .beta p (ih (under r)) (jh r)

/-- Both substitutions retain an index or both insert related terms. -/
inductive Pair : Sum Nat Credit → Sum Nat Credit → Prop where
  | keep (i : Nat) : Pair (.inl i) (.inl i)
  | put {x y : Credit} : Perm x y → Pair (.inr x) (.inr y)

variable {σ τ : LT.Sub Nat}

theorem lift (p : ∀ i, Pair (σ i) (τ i)) : ∀ i, Pair (up σ i) (up τ i)
  | 0 => .keep 0
  | i+1 => by
    simp only [up]
    have h := p i
    generalize σ i = s, τ i = t at h ⊢
    cases h with
    | keep => exact .keep _
    | put h => exact .put (h.rename Nat.succ)

theorem sub (e : Perm x y) (p : ∀ i, Pair (σ i) (τ i)) :
    Perm (x.sub min σ) (y.sub min τ) := by
  induction e generalizing σ τ with
  | var q i =>
    simp only [LT.sub]
    have h := p i
    generalize σ i = s, τ i = t at h ⊢
    cases h with
    | keep => exact .var _ _
    | put h => exact h.bump q
  | lam _ ih => exact .lam (ih (lift p))
  | app _ _ ih jh => exact .app (ih p) (jh p)
  | beta a _ _ ih jh =>
    rw [LT.sub_contract minLaws]
    exact .beta a (ih (lift p)) (jh p)

theorem contract (e : Perm x y) (h : Perm u v) (d q : Nat) :
    Perm (LT.contract min Nat.pred d q x u) (LT.contract min Nat.pred d q y v) := by
  unfold LT.contract
  apply Perm.bump
  apply e.sub
  intro i
  cases i with
  | zero => exact .put (h.bump _)
  | succ => exact .keep _

theorem root (d q : Nat) (b a : Credit) :
    greedy (.app d (.lam q b) a) =
      if 0 < q then LT.contract min Nat.pred d q (greedy b) (greedy a)
      else .app d (.lam q (greedy b)) (greedy a) := by
  simp [greedy,LT.dev,positive]

theorem triangle (e : Perm x y) : Perm y (greedy x) := by
  induction e with
  | var => exact .var _ _
  | lam _ ih => exact .lam ih
  | @app d f f' a a' hf _ ih jh =>
    cases f with
    | var => exact .app ih jh
    | app => exact .app ih jh
    | lam q b =>
      cases hf with
      | lam =>
        rw [root]
        split
        · rename_i p
          change Perm _ (.lam q (greedy b)) at ih
          cases ih with
          | lam h => exact .beta p h jh
        · exact .app ih jh
  | beta p _ _ ih jh =>
    rw [root,if_pos p]
    exact ih.contract jh _ _

theorem strip (e : Perm x y) (p : Perms x z) : ∃ t, Perms y t ∧ Perm z t := by
  induction p generalizing y with
  | nil => exact ⟨_,.nil _,e⟩
  | cons a _ ih =>
    obtain ⟨_,r,f⟩ := ih a.triangle
    exact ⟨_,.cons e.triangle r,f⟩

theorem join (a : Perms x y) (b : Perms x z) : ∃ t, Perms y t ∧ Perms z t := by
  induction a generalizing z with
  | nil => exact ⟨_,b,.nil _⟩
  | cons e _ ih =>
    obtain ⟨_,r,f⟩ := e.strip b
    obtain ⟨_,s,t⟩ := ih r
    exact ⟨_,s,.cons f t⟩

theorem stop (e : Perm x y) (p : normal x) : x = y := by
  induction e with
  | var => rfl
  | lam _ ih => rw [ih p]
  | app _ _ ih jh => rw [ih p.2.1,jh p.2.2]
  | beta h => exact (Nat.ne_of_gt h p.1).elim

theorem stuck (e : Perms x y) (p : normal x) : x = y := by
  induction e with
  | nil => rfl
  | cons h _ ih =>
    cases h.stop p
    exact ih p

end Perm

theorem greedy_perm (t : Credit) : Perm t (greedy t) := (Perm.refl t).triangle

theorem perm_unique (a : Perms x y) (b : Perms x z) (p : normal y) (q : normal z) : y = z := by
  obtain ⟨_,h,k⟩ := Perm.join a b
  exact (Perm.stuck h p).trans (Perm.stuck k q).symm

end FrontierResearch.Layers
