import FrontierResearch.PassOften

/-! A variable that has acquired an argument can never be passed bare again. Hide the applied occurrence by the same comparison used for the substitution lemma. -/
namespace FrontierResearch.Passage
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j o : Nat}
open Diagonal
open Sync (Match Blocked)

def Mask (k : Nat) (x : Tm) := ∃ y, Match k var x y ∧ ClosedAt k y

theorem matching (k) (x : Tm) : Match k var x x := by
  simpa only [sid] using Match.fill x k var

theorem hidden (k : Nat) (p : Blocked k x) : Mask k x :=
  ⟨lam (var 0),.hide p,Nat.zero_lt_succ _⟩

theorem Mask.step (h : Mask o x) (e : Head x u) : Mask o u := by
  induction e with
  | root =>
    obtain ⟨y,p,c⟩ := h
    cases p with
    | hide b => cases b with | next b => cases b
    | app f a =>
      cases f with
      | hide b => cases b
      | lam b => exact ⟨_,b.contract a,Seal.within c (.one (Ray.edge (.root _ _)))⟩
  | left e ih =>
    obtain ⟨y,p,c⟩ := h
    cases p with
    | hide b =>
      cases b with
      | first => cases e
      | next b =>
        have aux {a t} (j : Head a t) (q : Blocked o a) : False := by
          induction j with
          | root => cases q with | next v => cases v
          | left r i => cases q with
            | first => cases r
            | next f => exact i f
        exact (aux e b).elim
    | app f a =>
      obtain ⟨z,b,d⟩ := ih ⟨_,f,c.1⟩
      exact ⟨_,.app b a,d,c.2⟩

theorem Mask.visit (h : Mask o x) (e : Visit o x) : False := by
  induction e with
  | root =>
    obtain ⟨y,p,c⟩ := h
    cases p with
    | hide b => cases b with | next b => cases b
    | app f a =>
      cases a with
      | var => exact Nat.lt_irrefl o c.2
      | hide b => cases b
  | left e ih =>
    obtain ⟨y,p,c⟩ := h
    cases p with
    | app f a => exact ih ⟨_,f,c.1⟩
    | hide b => cases b with
      | first => cases e
      | next b => exact ih (hidden o b)

theorem Often.visible (p : Often o x) (h : Mask o x) : False := by
  obtain ⟨_,r,e⟩ := p _ (.nil _)
  exact (r.snocInd (motive := Mask o) h (fun _ _ _ a g => a.step g)).visit e

end FrontierResearch.Passage
