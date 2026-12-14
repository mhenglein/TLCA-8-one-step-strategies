import FrontierResearch.PassGuard

/-! Substitution for parallel reductions with protected arguments. A protected variable in the range must already have been protected at any index mapping to it. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal
variable {S T : Nat → Prop} {σ τ : Nat → Tm}

theorem subVar (e : subst σ x = var j) : ∃ i, x = var i ∧ σ i = var j := by
  cases x with
  | var i => exact ⟨i,rfl,e⟩
  | _ => cases e

theorem Pull.upward (p : Pull S T σ) (h : Prop) :
    Pull (add h S) (add h T) (up σ) := by
  intro i j e g
  cases i with
  | zero =>
    change var 0 = var j at e
    cases e
    exact g
  | succ i =>
    rw [up,shift_eq] at e
    obtain ⟨l,a,rfl⟩ := renVar e
    exact p _ _ a g

theorem underBinder (s : ∀ i, Sweep T (σ i) (τ i)) (h : Prop) :
    ∀ i, Sweep (add h T) (up σ i) (up τ i)
  | 0 => .var _
  | i+1 => by
    rw [up,up,shift_eq,shift_eq]
    exact (s i).rename _ (fun _ => id)

theorem Sweep.sub (p : Sweep S x y) (e : Pull S T σ)
    (s : ∀ i, Sweep T (σ i) (τ i)) : Sweep T (subst σ x) (subst τ y) := by
  induction p generalizing σ τ T with
  | var i => exact s i
  | app _ _ a b => exact .app (a e s) (b e s)
  | lam _ a => exact .lam (a (e.upward _) (underBinder s _))
  | fire d _ _ a b =>
    rw [subBeta]
    refine .fire ?_ (a (e.upward _) (underBinder s _)) (b e s)
    intro j q g
    obtain ⟨i,rfl,k⟩ := subVar q
    exact d i rfl (e i j k g)

theorem Sweep.change (p : Sweep S x y)
    (g : ∀ i, T i → S i) : Sweep T x y := by
  have h : Pull S T Tm.var := by
    intro i j e
    cases e
    exact g i
  simpa only [sid] using p.sub (τ := Tm.var) h (fun i => .var _)

theorem moveScope (g : ∀ i, i < k → T i → S i) (b : Prop) :
    ∀ i, i < k+1 → add b T i → add b S i
  | 0, _ => id
  | _+1, a => g _ (Nat.lt_of_succ_lt_succ a)

theorem Sweep.scoped (p : Sweep S x y) (c : ClosedAt k x)
    (g : ∀ i, i < k → T i → S i) : Sweep T x y := by
  induction p generalizing k T with
  | var => exact .var _
  | app _ _ a b => exact .app (a c.1 g) (b c.2 g)
  | lam _ a => exact .lam (a c (moveScope g _))
  | fire d _ _ a b =>
    refine .fire ?_ (a c.1 (moveScope g _)) (b c.2 g)
    intro i q t
    subst_vars
    exact d i rfl (g i c.2 t)

end FrontierResearch.Passage
