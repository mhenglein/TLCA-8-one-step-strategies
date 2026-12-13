import FrontierResearch.SyncDistance

/-! A closed recurrent component with unbounded head delays. Its fixed points are built by storing successive identity chains. -/
namespace FrontierResearch.Sync
open Beta Tm Strategy Cofinal Protect Block Ends
open Tail (G)
open Ray (stage)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b t f g : Tm} {n m k i j : Nat} {l : List Tm}

open Clock (I)
open Ray (chain shrink count)
open Count Diagonal DirectedReturn

def V := lam (lam (var 0 ⬝ (var 1 ⬝ var 1 ⬝ (var 0 ⬝ I))))
def K := lam (var 0 ⬝ (V ⬝ V ⬝ (var 0 ⬝ I)))
def base (n : Nat) := K ⬝ chain (n+1)

def stack : Nat → Tm → Tm
  | 0, x => x
  | n+1, x => stack n (chain n ⬝ x)

def peak (n) := stack (n+1) (base n)

theorem baseStep (n) : star (base n) = chain n ⬝ base n := by
  change star (chain (n+1)) ⬝ (K ⬝ (star (chain (n+1)) ⬝ I)) = _
  rw [shrink]
  rfl

theorem peel (n x) : star (stack (n+1) x) = stack n (star x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [stack,ih]
    change stack n (star (chain (n+1)) ⬝ star x) = _
    rw [shrink]
    rfl

theorem stable (n) : star (peak n) = peak n := by
  rw [peak,peel,baseStep]
  rfl

theorem eat (n x) : Path Head (chain n ⬝ x) x := by
  induction n generalizing x with
  | zero => exact .one (.root _ _)
  | succ n ih =>
    have a := ih I
    have b : Path Head (chain (n+1) ⬝ x) (I ⬝ x) :=
      Context.followPath (F := fun y => y ⬝ x) (fun e => .left e) a
    exact b.trans (.one (.root _ _))

theorem drop (n x) : Path Head (stack n x) x := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih => exact (ih _).trans (eat _ _)

theorem progress (n) : Path Head (base n) (base (n+1)) := by
  have a : Head (base n) (chain (n+1) ⬝ (V ⬝ V ⬝ chain (n+2))) := .root _ _
  have b : Head (V ⬝ V ⬝ chain (n+2)) (base (n+1)) := .left (.root _ _)
  exact .cons a ((eat _ _).trans (.one b))

end FrontierResearch.Sync
