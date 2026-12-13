import FrontierResearch.ProperRule

/-! The least closing prefix can shrink under erasure. It stays
constant on a recurrent component. Adding lambdas is fully faithful
for forward beta paths, even when they go under these binders. -/
namespace FrontierResearch.Proper
open Beta Tm Strategy Enumeration Cofinal Strict DirectedBeta Diagonal Eff
open RedirectCore (iterate_add)

def need : Tm → Nat
  | var i => i+1
  | lam t => (need t).pred
  | app t u => max (need t) (need u)

def body : Tm → Tm
  | lam t => t
  | t => t

abbrev closeN (x : Tm) (n : Nat) := System.iterate lam x n
abbrev dropN (x : Tm) (n : Nat) := System.iterate body x n
variable {x y z : Tm} {k : Nat}

theorem least (x : Tm) (n : Nat) : ClosedAt n x ↔ need x ≤ n := by
  induction x generalizing n with
  | var i => exact Iff.rfl
  | lam x ih =>
    rw [ClosedAt,ih,need,Nat.pred_eq_sub_one]
    omega
  | app x y ih jh => rw [ClosedAt,ih,jh,need,Nat.max_le]

theorem cheaper (r : Multi x y) : need y ≤ need x := by
  apply (least _ _).mp
  have h := (least x (need x)).mpr (Nat.le_refl _)
  induction r with
  | refl => exact h
  | tail _ s ih => exact ClosedVariants.scopeStep s ih

theorem sameNeed (r : RecurrentTerm x) (p : Multi x y) : need y = need x :=
  Nat.le_antisymm (cheaper p) (cheaper (r _ p))

theorem closed (x : Tm) : Closed (closeN x (need x)) := by
  have h (i j) : ClosedAt j (closeN x i) ↔ ClosedAt (j+i) x := by
    induction i generalizing j with
    | zero => exact Iff.rfl
    | succ i ih =>
      change ClosedAt (j+1) (closeN x i) ↔ _
      rw [ih,show j+1+i=j+(i+1) by omega]
  exact (h _ _).mpr ((least _ _).mpr (by omega))

theorem peel (x : Tm) (n : Nat) : dropN (closeN x n) n = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change System.iterate body (lam (closeN x n)) (n+1) = x
    rw [Nat.add_comm n 1,iterate_add]
    exact ih

theorem inject {n} (e : closeN x n = closeN y n) : x = y := by
  have h := congrArg (fun t => dropN t n) e
  exact (peel x n).symm.trans (h.trans (peel y n))

theorem liftStep (n : Nat) (p : Step x y) : Step (closeN x n) (closeN y n) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact .lam ih

theorem lowerStep (p : Step (closeN x k) z) : ∃ y, z = closeN y k ∧ Step x y := by
  induction k generalizing z with
  | zero => exact ⟨z,rfl,p⟩
  | succ n ih =>
    change Step (lam (closeN x n)) z at p
    cases p with
    | lam s =>
      obtain ⟨y,rfl,h⟩ := ih s
      exact ⟨y,rfl,h⟩

theorem liftPath (n : Nat) (p : Multi x y) : Multi (closeN x n) (closeN y n) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact ih.lam

theorem lowerPath (p : Multi (closeN x k) z) : ∃ y, z = closeN y k ∧ Multi x y := by
  induction p with
  | refl => exact ⟨x,rfl,.refl _⟩
  | tail _ s ih =>
    obtain ⟨y,rfl,r⟩ := ih
    obtain ⟨w,rfl,d⟩ := lowerStep s
    exact ⟨w,rfl,.tail r d⟩

theorem lower (p : Multi (closeN x k) (closeN y k)) : Multi x y := by
  obtain ⟨_,e,h⟩ := lowerPath p
  exact (inject e).symm ▸ h

theorem liftReturn (n) (h : RecurrentTerm x) : RecurrentTerm (closeN x n) := by
  intro z p
  obtain ⟨y,rfl,q⟩ := lowerPath p
  exact liftPath n (h _ q)

theorem liftFork (n) (h : Fork x) : Fork (closeN x n) := by
  obtain ⟨u,v,⟨s,a⟩,⟨t,b⟩,e⟩ := h
  exact ⟨_,_,⟨liftStep n s,fun r => a (inject r)⟩,⟨liftStep n t,fun r => b (inject r)⟩,
    fun r => e (inject r)⟩

theorem needCode : C code need := by
  refine C.binder (fun _ _ => need) ?_ ?_ ?_ (C.const _ 0) (C.id Tm)
  · intro δ b r k j _ _ w
    exact w.succ
  · intro δ b r k t _ _ _ ih
    exact ih.pred
  · intro δ b r k t w _ _ _ _ ih jh
    exact ((ih.le jh).cond jh ih).congr fun i => by
      simp only [need]
      split <;> simp_all <;> omega

theorem bodyCode : C code body := by
  apply (C.id Tm).casesTm
  · intro δ r i h e
    exact h.tmVar.congr fun j => by rw [e j]; rfl
  · intro δ r u h e
    exact h.congr fun j => by rw [e j]; rfl
  · intro δ r u v h g e
    exact (h.tmApp g).congr fun j => by rw [e j]; rfl

end FrontierResearch.Proper
