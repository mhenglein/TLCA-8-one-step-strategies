import FrontierResearch.SeparatorEntry
import FrontierResearch.SeparatorFinite

/-! Both forms of the final approach occur in the forced example.
Also check erasure in an argument duplicated by the restored step. -/
namespace FrontierResearch.Separator
open Beta Tm Cofinal Strategy Protect Block Ends
open Diagonal (size)
open Tail (G)
variable {x y z u v a b s t : Tm}
local infixl:70 " ⬝ " => Tm.app

namespace Example
open Forced (U B E K R Q last Stack Form)

theorem reveal : Exposes (U 0 1 ⬝ K 0) start finish :=
  .left (.root (E 0 (Forced.V 1 3)) (R 0) (R 0))

theorem stackStep (p : Stack 0 u) (e : Step u (U 0 0)) : u = U 0 1 := by
  cases p with
  | @bare i h =>
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl
    · cases (Forced.final 0).only e
    · rfl
    · exact False.elim ((show U 0 0 ≠ U 0 1 by decide) ((Forced.earlier 0 1).only e))
  | more => cases e

theorem lastStep (p : Form 0 u) (e : Step u start) :
    u = U 0 1 ⬝ K 0 ∨ u = last 0 ⬝ U 0 0 := by
  generalize eq : start = a at e
  cases p with
  | outer g =>
    cases e with
    | appLeft h =>
      have j := (app.inj eq).1
      rw [← j] at h
      exact .inl (congrArg (· ⬝ K 0) (stackStep g h))
    | appRight h => exact ((Forced.normalK 0).no h).elim
    | root =>
      cases g with
      | more r =>
        have j := (Forced.peelE 0 r.closed).unique (.root _ _)
        cases (app.inj (eq.trans j.symm)).1
  | @queue x i h _ =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    cases e with
    | appLeft j => cases (app.inj eq).1.trans ((Forced.lastQ 0).only j)
    | appRight => cases (app.inj eq).1
  | @ready x _ =>
    cases e with
    | appLeft j => cases j with
      | lam g => cases g with
        | appLeft f => cases f
        | appRight f => exact ((Forced.normalK _).no f).elim
    | appRight => cases (app.inj eq).1
    | root =>
      have j := (Forced.endQ 0 x).unique (.root _ _)
      exact .inr (congrArg (last 0 ⬝ ·) (app.inj (eq.trans j.symm)).1.symm)

theorem approaches : Entry 35 cut (stack 1) start finish := by
  intro u r e
  have p := Forced.shape ((reaches G (live 1).2.1.recurs
    (Forced.member (m := 0) (Nat.le_refl 2) 1).1).trans (red r))
  rcases lastStep p e with rfl|rfl
  · exact .inr reveal
  · refine .inl ⟨by decide,?_⟩
    intro q
    generalize e1 : last 0 ⬝ U 0 0 = x at q
    generalize e2 : start = y at q
    cases q with
    | root =>
      subst y
      cases (app.inj e1).1
    | left f =>
      have a := (app.inj e1).1
      have b := (app.inj e2).1
      rw [← a,← b] at f
      cases f
    | right => cases (app.inj e2).1.trans (app.inj e1).1.symm
    | body => cases e2

abbrev arg := U 0 0
abbrev wrapped := hide arg (lam (var 0))
abbrev double (u : Tm) := lam (var 0 ⬝ var 0) ⬝ u

theorem twoCopies :
    Erase (double wrapped) (double arg) ∧
    Step (double arg) (arg ⬝ arg) ∧ Step (double wrapped) (wrapped ⬝ wrapped) ∧
    Erase (wrapped ⬝ wrapped) (arg ⬝ wrapped) ∧ Erase (arg ⬝ wrapped) (arg ⬝ arg) ∧
    Context.High 35 (double wrapped) (arg ⬝ arg) := by
  have g : Erase wrapped arg := .root _ _
  have e : Step (double wrapped) (wrapped ⬝ wrapped) := .root (var 0 ⬝ var 0) wrapped
  exact ⟨.right g,.root (var 0 ⬝ var 0) arg,e,.left g,.right g,
    .cons ⟨Ray.edge e,by decide⟩
      (downhill (.cons (.left g) (.one (.right g))) (n := 34) (by decide)).2⟩

end Example

theorem Finite.approach : Entry 70 Finite.cut (Finite.phase 5) (Finite.phase 0)
    (Finite.phase 1) := by
  have g := Finite.control.1
  exact entry g (g _ (.head _)) fun h =>
    Finite.disjoint ⟨Finite.phase 5,⟨5,rfl⟩,.nil _,h⟩

end FrontierResearch.Separator
