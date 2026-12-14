import FrontierResearch.BallsControl
import FrontierResearch.BallsLarge

/-! Every recurrent term of the example has a short path to the deletion.
Thus even changing both families within the same class cannot give Split. -/
namespace FrontierResearch.Balls
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open DirectedReturn (Recurrent hereditary)
open Sides (Works Joint Confined catchUp common changeLeft changeRight)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Component (Family Divided Enclosed First Second Both Hit)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

namespace Tower

def Q (i : Bool) (u) := lam (D (!i) ⬝ u ⬝ var 0 ⬝ D (!i)) ⬝ D i
def H (i : Bool) := Q i (D (!i) ⬝ I i ⬝ var 0 ⬝ D (!i))
def R (i : Bool) := lam (E (!i) ⬝ var 0 ⬝ D (!i)) ⬝ D i
def V (i : Bool) :=
  lam (lam (var 1 ⬝ (var 1 ⬝ I (!i) ⬝ var 0 ⬝ var 1) ⬝ var 0 ⬝ var 1) ⬝ D (!i)) ⬝ D i
def W (i : Bool) :=
  lam (var 0 ⬝ (var 0 ⬝ I (!i) ⬝ D (!i) ⬝ var 0) ⬝ D (!i) ⬝ var 0) ⬝ D i

inductive Form : Tm → Prop where
  | p (i : Bool) : Form (P i)
  | s (i : Bool) (u : Tm) : Form (S i u)
  | q (i : Bool) (u : Tm) : Form (Q i u)
  | r (i : Bool) : Form (R i)
  | v (i : Bool) : Form (V i)
  | w (i : Bool) : Form (W i)

theorem Form.nextQ (i u) (e : Step (Q i u) y) : Form y := by
  cases e with
  | root =>
    cases i
    · exact .s true (beta u (D false))
    · exact .s false (beta u (D true))
  | appRight e => exact ((normal i).no e).elim
  | appLeft e =>
    cases e with
    | lam e =>
      cases e with
      | appRight e => exact ((normal (!i)).no e).elim
      | appLeft e =>
        cases e with
        | appRight e => cases e
        | appLeft e =>
          cases e with
          | root =>
            cases i
            · exact .r false
            · exact .r true
          | appLeft e => exact ((normal (!i)).no e).elim
          | appRight e => exact .q _ _

theorem Form.advance (h : Form x) (e : Step x y) : Form y := by
  cases h with
  | s i u =>
    rcases next i u e with rfl|⟨v,rfl⟩
    · exact .p _
    · exact .s _ _
  | q i u => exact nextQ i u e
  | p i =>
    have eq : steps (P i) = [H i] := by cases i <;> rfl
    rw [← mem_steps_iff_step,eq,List.mem_singleton] at e
    exact e.symm ▸ Form.q i _
  | r i =>
    have eq : steps (R i) = [P (!i), V i] := by cases i <;> rfl
    rw [← mem_steps_iff_step,eq,List.mem_cons,List.mem_singleton] at e
    rcases e with rfl|rfl
    · exact .p _
    · exact .v _
  | v i =>
    have eq : steps (V i) = [H (!i), W i] := by cases i <;> rfl
    rw [← mem_steps_iff_step,eq,List.mem_cons,List.mem_singleton] at e
    rcases e with rfl|rfl
    · exact .q (!i) _
    · exact .w _
  | w i =>
    have eq : steps (W i) = [S i (A i)] := by cases i <;> rfl
    rw [← mem_steps_iff_step,eq,List.mem_singleton] at e
    exact e.symm ▸ Form.s i (A i)

theorem Form.reduct (h : Form x) (d : G.Red x y) : Form y := by
  induction d with
  | nil => exact h
  | cons e _ ih => exact ih (h.advance (Ray.single e))

/-- One or two complete developments hit the deletion. The arbitrary
payload in either open form is discarded, even under the binder of Q. -/
theorem Form.close (h : Form x) : star x ∈ cut ∨ star (star x) ∈ cut := by
  cases h with
  | p i =>
    right
    change stage (P i) 2 ∈ cut
    rw [twice]
    exact inside _
  | s i u =>
    have d : star (S i u) = P i := by cases i <;> rfl
    exact .inl (d.symm ▸ inside i)
  | q i u =>
    have d : star (Q i u) = P (!i) := by cases i <;> rfl
    exact .inl (d.symm ▸ inside (!i))
  | r i =>
    have d : star (star (R i)) = P i := by cases i <;> rfl
    exact .inr (d.symm ▸ inside i)
  | v i =>
    have d : star (star (V i)) = P i := by cases i <;> rfl
    exact .inr (d.symm ▸ inside i)
  | w i =>
    have d : star (star (W i)) = P i := by cases i <;> rfl
    exact .inr (d.symm ▸ inside i)

theorem bounded (e : Same G x (P false)) (r : Recurrent G x) :
    star x ∈ cut ∨ star (star x) ∈ cut :=
  ((Form.p false).reduct (reaches G r (sym G e))).close

theorem noSplit : ¬ Split cut (P false) := by
  rintro ⟨A,_,f,_,l,_⟩
  obtain ⟨u,_,a,b⟩ := l 2 []
  obtain ⟨e,r,_⟩ := f.1 u a
  have d := par_star (par_refl u)
  rcases bounded e r with h|h
  · exact (f.1 _ (b _ (.cons d (.cons (par_refl _) (.nil _))))).2.2 h
  · exact (f.1 _ (b _ (.cons d (.cons (par_star (par_refl _)) (.nil _))))).2.2 h

theorem strict : Divided cut (P false) ∧ ¬ Split cut (P false) :=
  ⟨divided,noSplit⟩

end Tower

end FrontierResearch.Balls
