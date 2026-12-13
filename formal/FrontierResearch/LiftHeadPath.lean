import FrontierResearch.LiftHeadSplit

/-! Lift a path through a parallel step. Every edge source on the
lift can still reach some point of the old path in parallel. When
lifting through complete development, the length strictly increases. -/
namespace FrontierResearch.LiftHead
open Count
open Beta Tm Cofinal Strategy
variable {x y z u v w a b t : Tm}
open Protect Block Ends
open Tail (G)
open Ray (stage develops targets)
variable {l : List Tm}

variable {n m : Nat}

inductive Walk : Nat → Tm → Tm → Prop where
  | nil (x : Tm) : Walk 0 x x
  | cons {a b c : Tm} {n : Nat} : Head a b → Walk n b c → Walk (n+1) a c

theorem Walk.path (h : Walk n x y) : Path Head x y := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

def Shadow (z b : Tm) := ∃ t, Par b t ∧ Path Head t z

abbrev Watched (z : Tm) := Path (fun a b => Head a b ∧ Shadow z a)

theorem prepend (p : Path (fun a b => Head a b ∧ Par a y) x u)
    (r : Path Head y z) (w : Walk n u v) (a : Watched z u v) :
    ∃ m, n ≤ m ∧ Walk m x v ∧ Watched z x v := by
  induction p with
  | nil => exact ⟨_,Nat.le_refl _,w,a⟩
  | cons e _ ih =>
    obtain ⟨_,k,b,d⟩ := ih w a
    exact ⟨_,Nat.le.step k,.cons e.1 b,.cons ⟨e.1,_,e.2,r⟩ d⟩

theorem pass (p : Par x y) (r : Walk n y z) :
    ∃ v m, n ≤ m ∧ Walk m x v ∧ Watched z x v ∧ Inside v z := by
  induction r generalizing x with
  | nil =>
    obtain ⟨u,k,d⟩ := splitTo p
    obtain ⟨m,b,g,h⟩ := prepend k (.nil _) (.nil _) (.nil _)
    exact ⟨_,m,b,g,h,d⟩
  | cons e w ih =>
    obtain ⟨u,k,d⟩ := splitTo p
    obtain ⟨t,j,q⟩ := commute d e
    obtain ⟨v,m,b,g,f,i⟩ := ih q
    have path := Path.cons e w.path
    obtain ⟨_,l,s,y⟩ := prepend k path (.cons j g) (.cons ⟨j,_,d.par,path⟩ f)
    exact ⟨_,_,Nat.le_trans (Nat.succ_le_succ b) l,s,y,i⟩

theorem first (e : Head x y) : Par y (star x) := by
  induction e with
  | root b a =>
    apply Par.sub (σ := betaSub a) (τ := betaSub (star a)) (par_star (par_refl _))
    intro i
    cases i with
    | zero => exact par_star (par_refl _)
    | succ => exact .var _
  | @left x y a e ih =>
    cases x with
    | var | lam => cases e
    | app => exact .app ih (par_star (par_refl _))

theorem longer (e : Head x u) (r : Walk n (star x) z) :
    ∃ v m, n < m ∧ Walk m x v ∧ Watched z x v ∧ Path Inner v z := by
  obtain ⟨v,m,b,g,f,i⟩ := pass (first e) r
  exact ⟨v,m+1,Nat.succ_le_succ b,.cons e g,
    .cons ⟨e,_,par_star (par_refl _),r.path⟩ f,serialize i⟩

end FrontierResearch.LiftHead
