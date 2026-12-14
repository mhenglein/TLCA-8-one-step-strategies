import FrontierResearch.ForcedBase

/-! Iterating development on a stack advances its innermost phase. -/
namespace FrontierResearch.Forced
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
open Ray (stage)
open Root (Member)
open Diagonal (size Closed ClosedAt)
open Delay (constSub anyScope)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g : Tm} {n m k i j : Nat} {l d : List Tm}

def layers (m : Nat) : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => E m (layers m n x)

theorem closedLayers (c : Closed x) (m n) : Closed (layers m n x) := by
  induction n with
  | zero => exact c
  | succ n ih => exact closedE ih

theorem bounds (m n x) : n ≤ size (layers m n x) ∧ size x ≤ size (layers m n x) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | succ n ih => rw [layers,E,size,size]; omega

theorem next (m n x) : layers m n (E m x) = layers m (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (E m) ih

theorem developE (m x) : star (E m x) = E m (star x) := by
  unfold E
  rw [star,star,(normalV _ _).2]
  exact neutral _ _

theorem first (x n) : stage x (n+1) = stage (star x) n := by
  rw [Nat.add_comm,Ray.add]
  rfl

theorem growU (m i) : stage (U m i) (i+1) = E m (B m) := by
  induction i with
  | zero => exact (final _).dev
  | succ i ih => rw [first,(earlier _ _).dev,ih]

theorem devLayers (m n x i) : stage (layers m n x) i = layers m n (stage x i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [layers,layers,← ih]
    clear ih
    generalize layers m n x = y
    induction i with
    | zero => rfl
    | succ i g =>
      change star (stage _ i) = E m (star (stage _ i))
      rw [g,developE]

theorem growPhase (p : i ≤ m+2) : stage (U m i) (m+3) = E m (U m i) := by
  generalize e : m+2-i = j
  induction j generalizing i with
  | zero =>
    rw [show i = m+2 by omega]
    exact growU _ _
  | succ j ih =>
    have g := ih (i := i+1) (by omega) (by omega)
    rw [first,(earlier _ _).dev] at g
    change star (stage _ (m+2)) = _
    rw [g,developE,(earlier _ _).dev]

theorem reachesLayer (p : i ≤ m+2) (n) :
    stage (layers m n (U m i)) (m+3) = E m (layers m n (U m i)) := by
  rw [devLayers,growPhase p,next]
  rfl

end FrontierResearch.Forced
