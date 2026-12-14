import FrontierResearch.OriginsBound

/-! Carry the length and avoidance of the very same prefix. Two paths
with the same endpoints can differ in length on a repeating trajectory. -/
namespace FrontierResearch.Origins
open Beta Tm Cofinal Strategy Protect Block Ends Count
open Tail (G)
open Ray (stage develops targets)
open Root (Member)
open LiftHead (Walk Shadow Watched)
open Context (ClearCycle)
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def Seen (l : List Tm) (z : Tm) := ∃ u ∈ l, Shadow z u

theorem outside (p : ¬ Seen l z) (e : Par x y) (r : Path Head y z) : x ∉ l :=
  fun m => p ⟨_,m,_,e,r⟩

theorem prepend (p : Path (fun a b => Head a b ∧ Par a y) x u)
    (h : ¬ Seen l z) (r : Path Head y z) (w : Walk n u v) (a : Safe l n u) :
    ∃ m, n ≤ m ∧ Walk m x v ∧ Safe l m x := by
  induction p with
  | nil => exact ⟨_,Nat.le_refl _,w,a⟩
  | cons e _ ih =>
    obtain ⟨_,k,b,d⟩ := ih w a
    exact ⟨_,Nat.le.step k,.cons e.1 b,before e.1 (outside h e.2 r) d⟩

theorem pass (p : Par x y) (w : Walk n y z) (h : ¬ Seen l z) :
    ∃ v m, n ≤ m ∧ Walk m x v ∧ Safe l m x ∧ Inside v z := by
  induction w generalizing x with
  | nil =>
    obtain ⟨u,k,d⟩ := LiftHead.splitTo p
    obtain ⟨m,b,g,q⟩ := prepend k h (.nil _) (.nil _) (start (outside h d.par (.nil _)))
    exact ⟨_,m,b,g,q,d⟩
  | cons e w ih =>
    obtain ⟨u,k,d⟩ := LiftHead.splitTo p
    obtain ⟨t,j,q⟩ := commute d e
    obtain ⟨v,m,b,g,f,i⟩ := ih q h
    have r := Path.cons e w.path
    obtain ⟨_,c,s,a⟩ := prepend k h r (.cons j g) (before j (outside h d.par r) f)
    exact ⟨_,_,Nat.le_trans (Nat.succ_le_succ b) c,s,a,i⟩

theorem longer (e : Head x u) (w : Walk n (star x) z) (h : ¬ Seen l z) :
    ∃ v m, n < m ∧ Walk m x v ∧ Safe l m x ∧ Inside v z := by
  obtain ⟨v,m,b,g,f,i⟩ := pass (LiftHead.first e) w h
  exact ⟨v,m+1,Nat.succ_le_succ b,.cons e g,before e (outside h (par_star (par_refl _)) w.path) f,i⟩

end FrontierResearch.Origins
