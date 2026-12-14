import FrontierResearch.ComponentExample

/-! An erasing contraction connects two infinite families of recurrent terms.
Deleting the two intermediate applications will prevent every crossing. -/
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

def I : Bool → Tm
  | false => lam (var 0)
  | true => lam (lam (var 1))

def E (i) := lam (lam (var 1 ⬝ (var 1 ⬝ I i ⬝ var 0 ⬝ var 1) ⬝ var 0 ⬝ var 1))
def D (i) := lam (E i)
def S (i) (u) := D i ⬝ u ⬝ D (!i) ⬝ D i
def P (i) := E i ⬝ D (!i) ⬝ D i
def A (i) := S i (I (!i))
def cut := [P false, P true]

theorem normal (i) : Forced.Normal (D i) := by cases i <;> exact ⟨rfl,rfl⟩

theorem erase (i x) : Step (S i x) (P i) := by
  cases i <;> exact .appLeft (.appLeft (.root _ _))

theorem twice (i) : stage (P i) 2 = P (!i) := by cases i <;> rfl

theorem periodic (i) : Periodic (P i) := by
  refine ⟨3,?_⟩
  change stage (P i) (2+2) = _
  rw [Ray.add,twice,twice,Bool.not_not]

theorem emit (i) : G.Red (P i) (S (!i) (A (!i))) := by
  cases i <;>
    exact .cons (Ray.edge (.appLeft (.root _ _))) (.one (Ray.edge (.root _ _)))

theorem lift (i) (p : G.Red x y) : G.Red (S i x) (S i y) := by
  induction p with
  | nil => exact .nil _
  | cons e _ ih =>
    exact .cons (Ray.edge (.appLeft (.appLeft (.appRight (Ray.single e))))) ih

def payload (i : Bool) : Nat → Tm
  | 0 => A i
  | n+1 => S (!i) (payload (!i) n)

def stack (i n) := S i (payload i n)

theorem build (i n) : G.Red (A i) (payload i n) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    exact .cons (Ray.edge (erase i _)) ((emit i).trans (lift (!i) (ih (!i))))

theorem base (i n) : G.Red (P false) (stack i n) := by
  have p : G.Red (P false) (P (!i)) := by
    cases i
    · exact (twice false) ▸ develops (P false) 2
    · exact .nil _
  have q := p.trans (emit (!i))
  rw [Bool.not_not] at q
  exact q.trans (lift i (build i n))

end Tower

end FrontierResearch.Balls
