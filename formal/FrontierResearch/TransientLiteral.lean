import FrontierResearch.TransientProgram

/-! A fixed point can contain the marker even though every marked copy disappears. -/
namespace FrontierResearch.Transient
open Beta Tm Strategy Cofinal Protect Block Eff Ends Ends.Seal
open Diagonal (ClosedAt Closed size)
open Ends.Root (Member)
open Tail (G)
open Ray (stage develops)
open Proper (need least)

variable {x y z u v t w m : Tm} {k n i j r : Nat}

open Controls (omega)
local infixl:70 " ⬝ " => Tm.app

def bare (m x : Tm) : Bool :=
  decide (x ≠ m) && match x with
    | var _ => true
    | lam b => bare m b
    | app f a => bare m f && bare m a

theorem literal (h : Inert m) (e : fill k m w = x) (b : bare m x = true) : w = x := by
  subst x
  induction w generalizing k with
  | var i =>
    by_cases v : i = k
    · subst i
      rw [fill,subst,put,if_pos rfl,bare.eq_def] at b
      simp at b
    exact (if_neg v).symm
  | lam t ih =>
    rw [binds h] at b ⊢
    rw [bare] at b
    exact congrArg lam (ih (Bool.and_eq_true_iff.mp b).2)
  | app f a ih jh =>
    rw [bare.eq_def] at b
    have q := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).2
    change app f a = app (fill k m f) (fill k m a)
    exact congr (congrArg app (ih q.1)) (jh q.2)

def body := var 2 ⬝ var 2 ⬝ var 1 ⬝ (var 1 ⬝ var 1)
def D := lam (lam (lam body))
def L := lam (lam (D ⬝ D ⬝ var 1 ⬝ (var 1 ⬝ var 1)))
def K := L ⬝ omega
def V := lam (K ⬝ tag 0) ⬝ tag 0

theorem split (e : fill k m w = app x y) (q : app x y ≠ m) :
    ∃ u v, w = app u v ∧ fill k m u = x ∧ fill k m v = y := by
  cases w with
  | var i =>
    by_cases d : i = k
    · rw [fill,subst,put,if_pos d] at e
      exact (q e.symm).elim
    rw [fill,subst,put,if_neg d] at e
    cases e
  | lam => cases e
  | app a b => exact ⟨a,b,rfl,Tm.app.inj e⟩

theorem loses (u : Tm) : G.Red (K ⬝ u) (D ⬝ D ⬝ omega ⬝ tag 0) := by
  have e : Step K (lam (D ⬝ D ⬝ omega ⬝ tag 0)) := .root _ _
  have g : Step (lam (D ⬝ D ⬝ omega ⬝ tag 0) ⬝ u) (D ⬝ D ⬝ omega ⬝ tag 0) :=
    .root _ _
  exact .cons (Ray.edge (.appLeft e)) (.one (Ray.edge g))

theorem generated : Period V 0 ∧ Vacant V 0 (tag 0) ∧ bare (tag 0) V = false := by
  refine ⟨rfl,?_,by decide⟩
  intro w e
  obtain ⟨f,v,rfl,j,_⟩ := split e (by decide)
  obtain ⟨a,rfl,_⟩ := exposes (inert 0).1 j
  rw [binds (inert 0).1] at j
  obtain ⟨g,u,rfl,b,_⟩ := split (Tm.lam.inj j) (by decide)
  cases literal (inert 0).1 b (by decide)
  refine ⟨_,.cons (Ray.edge (.root _ _)) (loses (beta u v)),?_⟩
  exact (least _ _).mpr (by decide)

end FrontierResearch.Transient
