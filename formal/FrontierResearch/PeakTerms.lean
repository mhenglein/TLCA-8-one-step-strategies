import FrontierResearch.PeakList

/-! Two independent copies of a finite cycle. One parallel step
may advance either copy, both, or neither. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}
open Clock (I tag)
local infixl:70 " ⬝ " => Tm.app

def y₆ := lam (lam (lam (var 0 ⬝ var 1 ⬝ var 1 ⬝ var 2)))
def x₆ := lam (lam (lam (var 0 ⬝ y₆ ⬝ var 2 ⬝ var 2)))
def six := x₆ ⬝ x₆ ⬝ x₆ ⬝ y₆

def y₈ := lam (lam (lam (lam (lam (var 0 ⬝ var 3 ⬝ var 3 ⬝ var 4)))))
def x₈ := lam (lam (lam (var 0 ⬝ y₈ ⬝ var 2 ⬝ I ⬝ I ⬝ var 2)))
def eight := x₈ ⬝ x₈ ⬝ x₈ ⬝ y₈

def pair (x : Tm) (i j : Nat) := tag (stage x i) (stage x j)

theorem connected (x i j k l) : Converts (pair x i j) (pair x k l) := by
  have h (i j) : Converts (tag x x) (pair x i j) :=
    Enumeration.converted (Clock.both (ofPath (develops _ i)) (ofPath (develops _ j)))
  exact (Enumeration.graph.reverse (h i j)).trans (h k l)

theorem fixedSix (i j) : Period (pair six i j) 5 := by
  have h : Period six 5 := rfl
  have a := Phase.shift h i
  have b := Phase.shift h j
  have e := congr (congrArg tag a) b
  exact e

theorem fixedEight (i j) : Period (pair eight i j) 7 := by
  have h : Period eight 7 := rfl
  have a := Phase.shift h i
  have b := Phase.shift h j
  have e := congr (congrArg tag a) b
  exact e

theorem sixList : outcomes (pair six 0 1) =
    [pair six 0 1,pair six 0 2,pair six 1 1,pair six 1 2] := rfl

theorem eightList : outcomes (pair eight 0 4) =
    [pair eight 0 4,pair eight 0 5,pair eight 1 4,pair eight 1 5] := rfl

end FrontierResearch.Peak
