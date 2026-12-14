import FrontierResearch.MarkerRead

/-! If the smaller test exposes its variable, the old marker has exactly the depth inside the chosen argument. -/
namespace FrontierResearch.Marker
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem Depth.unique (d : Depth k x i) (e : Depth k x n) : i = n := by
  induction d generalizing n with
  | mark => cases e; rfl
  | lam _ ih => cases e with | lam b => exact congrArg Nat.succ (ih b)
  | left _ c ih =>
    cases e with
    | left t _ => exact ih t
    | right _ t => exact (t.fresh c).elim
  | right c _ ih =>
    cases e with
    | left t _ => exact (t.fresh c).elim
    | right _ t => exact congrArg Nat.succ (ih t)

theorem recover (d : Depth k a i) (b : ClosedAt (k+1) x) (g : Depth k (fill k a x) n) :
    Once k x ∧ (Tip k x → n = i) := by
  induction x generalizing k a n with
  | var j =>
    by_cases h : j = k
    · subst j
      rw [fill,subst,put,if_pos rfl] at g
      exact ⟨⟨_,One.start _⟩,fun _ => g.unique d⟩
    have l : ClosedAt k (var j) := by simp only [ClosedAt] at b ⊢; omega
    exact (g.fresh (by rw [unchanged l]; exact l)).elim
  | lam x ih =>
    rw [under] at g
    cases g with
    | lam p =>
      obtain ⟨_,h⟩ := (ih d.shift b p).1
      exact ⟨⟨_,.lam h⟩,False.elim⟩
  | app x y ih jh =>
    change Depth k (fill k a x ⬝ fill k a y) n at g
    cases g with
    | left p c =>
      obtain ⟨⟨_,h⟩,q⟩ := ih d b.1 p
      exact ⟨⟨_,.left h (clear d b.2 (.inl c))⟩,q⟩
    | right c p =>
      have e := clear d b.1 (.inl c)
      obtain ⟨_,h⟩ := (jh d b.2 p).1
      exact ⟨⟨_,.right e h⟩,fun r => ((show Tip k x from r).fresh e).elim⟩

theorem pull (e : Head (fill k a x) y) (h : ¬ Tip k x) :
    ∃ z, Head x z ∧ fill k a z = y := by
  induction x generalizing y with
  | var i =>
    have g : i ≠ k := h
    rw [fill,subst,put,if_neg g] at e
    cases e
  | lam => cases e
  | app f b ih _ =>
    change Head (fill k a f ⬝ fill k a b) y at e
    generalize t : fill k a f = w at e
    cases e with
    | root =>
      obtain ⟨b,rfl,rfl⟩ := fillLam (fun e => h (by rw [e]; rfl)) t
      exact ⟨_,.root _ _,subBeta _ _ _⟩
    | left e =>
      obtain ⟨w,r,rfl⟩ := ih (t.symm ▸ e) h
      exact ⟨_,.left r,rfl⟩

end FrontierResearch.Marker
