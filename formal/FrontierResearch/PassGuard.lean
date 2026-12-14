import FrontierResearch.SyncControls

/-! Residuals of one contraction. A protected index cannot be the whole argument of a contracted redex. Each contracted binder protects its own variable in the body. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Diagonal
variable {S T : Nat → Prop} {σ τ : Nat → Tm}

def add (h : Prop) (S : Nat → Prop) : Nat → Prop
  | 0 => h
  | i+1 => S i

def Free : Nat → Prop := fun _ => False

inductive Sweep : (Nat → Prop) → Tm → Tm → Prop where
  | var {S : Nat → Prop} (i) : Sweep S (.var i) (.var i)
  | app {S : Nat → Prop} {f g a b : Tm} : Sweep S f g → Sweep S a b → Sweep S (.app f a) (.app g b)
  | lam {S : Nat → Prop} {b c : Tm} : Sweep (add False S) b c → Sweep S (.lam b) (.lam c)
  | fire {S : Nat → Prop} {b c a d : Tm} : (∀ i, a = .var i → ¬ S i) →
      Sweep (add True S) b c → Sweep S a d →
      Sweep S (.app (.lam b) a) (beta c d)

theorem Sweep.par (p : Sweep S x y) : Par x y := by
  induction p with
  | var => exact .var _
  | app _ _ a b => exact .app a b
  | lam _ a => exact .lam a
  | fire _ _ _ a b => exact .beta a b

theorem same (S : Nat → Prop) (x) : Sweep S x x := by
  induction x generalizing S with
  | var => exact .var _
  | app _ _ a b => exact .app (a S) (b S)
  | lam _ a => exact .lam (a _)

theorem single (p : Step x y) : Sweep Free x y := by
  have h : add False Free = Free := by funext i; cases i <;> rfl
  induction p with
  | root => exact .fire (fun _ _ => id) (same _ _) (same _ _)
  | appLeft _ ih => exact .app ih (same _ _)
  | appRight _ ih => exact .app (same _ _) ih
  | lam _ ih => exact .lam (by rw [h]; exact ih)

def Pull (S T : Nat → Prop) (σ : Nat → Tm) :=
  ∀ i j, σ i = var j → T j → S i

theorem pullRen {r : Nat → Nat} (e : ∀ i, T (r i) → S i) (h : Prop) :
    ∀ i, add h T (under r i) → add h S i := by
  intro i
  cases i with
  | zero => exact id
  | succ i => exact e i

theorem renVar {r : Nat → Nat} (e : ren r x = var j) :
    ∃ i, x = var i ∧ r i = j := by
  cases x with
  | var i => exact ⟨i,rfl,Tm.var.inj e⟩
  | _ => cases e

theorem Sweep.rename (p : Sweep S x y) (r : Nat → Nat)
    (e : ∀ i, T (r i) → S i) : Sweep T (ren r x) (ren r y) := by
  induction p generalizing r T with
  | var => exact .var _
  | app _ _ a b => exact .app (a _ e) (b _ e)
  | lam _ a => exact .lam (a _ (pullRen e _))
  | fire h _ _ a b =>
    rw [renBeta]
    refine .fire ?_ (a _ (pullRen e _)) (b _ e)
    intro j q g
    obtain ⟨i,k,rfl⟩ := renVar q
    exact h i k (e i g)

end FrontierResearch.Passage
