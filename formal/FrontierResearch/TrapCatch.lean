import FrontierResearch.TrapStack

/-! An entire pair of stacks has a deterministic route to B B. This conclusion includes all ordinary reducts of all periodic starts. -/
namespace FrontierResearch.Trap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context Passage
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops targets)
open Delay (E layers closedE closedLayers layerBound swap)
variable {l : List Tm} {F J : Tm → Tm} {r h : Nat} {s : Tm}
open Seal (fill put binder unchanged)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b f g t : Tm} {k i j n m o : Nat}

theorem reset (x) : Path Head (B ⬝ x) (x ⬝ B) :=
  .cons (.left headB) (.cons (.left headC) (.one (swap closedB x)))

theorem finalPair (p : Stack x) : Path Head (x ⬝ B) (B ⬝ B) := by
  induction p with
  | base => exact .nil _
  | middle => exact .cons (.left headC) (.one (swap closedB _))
  | more p ih => exact .cons (swap p.closed _) ((reset _).trans ih)

theorem catchPair (p : Stack x) (q : Stack y) : Path Head (x ⬝ y) (B ⬝ B) := by
  induction p generalizing y with
  | base => exact (reset _).trans (finalPair q)
  | middle => exact .cons (.left headC) (.cons (swap closedB _) (finalPair q))
  | more p ih =>
    refine .cons (swap p.closed _) ?_
    cases q with
    | base => exact (reset _).trans (finalPair p)
    | middle => exact .cons (.left headC) (.cons (swap closedB _) (finalPair p))
    | more q => exact .cons (swap q.closed _) (ih q)

/-- The detour need not avoid the pair for this statement. -/
theorem allPaths (s : Member (point 0) x) (a : G.Red x y) : Path Head y (B ⬝ B) := by
  obtain ⟨_,_,rfl,p,q⟩ := shape ((reaches G s.2.recurs s.1).trans a)
  exact catchPair p q

theorem singleTrap : Traps (point 0) [B ⬝ B] :=
  fun _ h _ g => ⟨_,.head _,allPaths h (g.map fun _ _ e => e.1)⟩

theorem grow (p : Stack x) : G.Red B x := by
  induction p with
  | base => exact .nil _
  | middle => exact headRed (.one headB)
  | more _ ih => exact (headRed (.cons headB (.one headC))).trans (Delay.inside ih)

theorem expand (p : Stack x) (n) : Stack (layers n x) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact .more ih

end FrontierResearch.Trap
