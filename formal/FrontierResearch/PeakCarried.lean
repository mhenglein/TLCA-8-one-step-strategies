import FrontierResearch.PeakWeight
import FrontierResearch.PeakResult

/-! One live copy is duplicated into the next cycle. A temporary
extra copy changes the sum of sizes according to the relative phase. -/
namespace FrontierResearch.Peak
open Beta Tm Strategy Cofinal Protect Tail Block Phase
open Ray (stage develops)
open Diagonal (size)
variable {t u v x y z : Tm} {k n : Nat}
open Clock (I)
local infixl:70 " ⬝ " => Tm.app

def U := lam (lam (lam (lam (lam (lam (var 0 ⬝ var 5 ⬝ var 5 ⬝ I ⬝ I ⬝ I ⬝ var 0))))))
def carry (t : Tm) := U ⬝ t ⬝ t ⬝ I ⬝ I ⬝ I ⬝ U
def atPhase (i : Nat) := carry (stage six i)

theorem connect (i j : Nat) : Converts (atPhase i) (atPhase j) := by
  have h (a) : Converts (carry six) (atPhase a) := by
    have step := ofPath (develops six a)
    have start := ((Multi.refl U).app step).app step
    exact Enumeration.converted ((((start.app (.refl I)).app (.refl I)).app (.refl I)).app
      (.refl U))
  exact (Enumeration.graph.reverse (h i)).trans (h j)

theorem leastSix (p : Period t 5)
    (h : ∀ j ∈ List.range 5, size (stage t (j+1)) ≠ size t) : Least t 5 :=
  ⟨p,fun j m e => h j m (congrArg size e)⟩

theorem leastZero : Least (atPhase 0) 5 := leastSix rfl (by decide)
theorem leastThree : Least (atPhase 3) 5 := leastSix rfl (by decide)
theorem leastFour : Least (atPhase 4) 5 := leastSix rfl (by decide)
theorem leastFive : Least (atPhase 5) 5 := leastSix rfl (by decide)

def pending (a : Tm) := a ⬝ I ⬝ I ⬝ I ⬝ U

def waiting (t : Tm) := beta (lam (lam (lam (lam (lam
  (var 0 ⬝ var 5 ⬝ var 5 ⬝ I ⬝ I ⬝ I ⬝ var 0)))))) t

def stay (p q : Tm) := pending (U ⬝ p ⬝ q)
def move (p q : Tm) := pending (waiting p ⬝ q)

theorem allEight : outcomes (atPhase 5) =
    let a := stage six 5
    let b := star a
    [stay a a,stay a b,stay b a,stay b b,move a a,move a b,move b a,move b b] := rfl

abbrev A := stage six 5
abbrev D := star A

open Diagonal (Closed ClosedAt substClosed)

theorem closedStar (h : Closed t) : Closed (star t) := by
  have preserve {x y} (p : Multi x y) (f : Closed x) : Closed y := by
    induction p with
    | refl => exact f
    | tail _ e ih => exact ClosedVariants.scopeStep e ih
  exact preserve (ofPath (G.develops _)) h

theorem closeA : Closed A := by
  have h : Closed six := by simp [Closed,ClosedAt,six,x₆,y₆]
  exact closedStar (closedStar (closedStar (closedStar (closedStar h))))

theorem advance (p q) : star (stay p q) = move (star p) (star q) := rfl

theorem discard (p q r) (h : Closed p) : star (move p q) = star (move p r) := by
  have w : waiting p = lam (lam (lam (lam (lam (var 0 ⬝ p ⬝ p ⬝ I ⬝ I ⬝ I ⬝ var 0))))) := by
    simp only [waiting,beta,subst,up,betaSub,Numerals.shift_closed h,I]
  rw [move,move,w]
  have c (σ) : subst σ (star p) = star p := substClosed (closedStar h) _ (by intros; omega)
  simp only [pending,star,beta,subst,up,c,I]

theorem stayStep (p q) (h : Closed p) : stage (stay p q) 2 = stage (carry p) 2 := by
  change star (star (stay p q)) = star (star (stay p p))
  rw [advance,advance,discard _ _ (star p) (closedStar h)]

theorem moveA (q) : star (move A q) = stage (atPhase 4) 2 := by
  rw [discard _ _ A closeA]
  rfl

theorem moveD (q) : star (move D q) = stage (atPhase 5) 2 := by
  rw [discard _ _ D (closedStar closeA)]
  rfl

theorem sums : total (atPhase 0) 6 = 1191 ∧ total (atPhase 3) 6 = 1164 ∧
    total (atPhase 4) 6 = 1179 ∧ total (atPhase 5) 6 = 1176 := by decide

end FrontierResearch.Peak
