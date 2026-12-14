import FrontierResearch.DelayRange

/-! The bounded distance criterion is sufficient but is not necessary, even for a class with a nonrepeating weak head path. -/
namespace FrontierResearch.Delay
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Tail (G)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v a b c f g t : Tm} {n m k i j : Nat}
open Clock (I)
open Diagonal (Closed ClosedAt size substClosed)
open Ray (stage chain shrink count)
open Root (Member)
open DirectedReturn
variable {l : List Tm}

/-- Even closeness at the endpoint alone is too strong as a necessary condition. -/
theorem distant (c : Same G (point 0) x) (m : Nat) :
    Almost (fun t => Periodic t → ∀ y, Path Head x y → ¬ Sync.Near m t y) := by
  obtain ⟨n,b⟩ := range c
  refine (Sync.far centers (m+n)).imp ?_
  intro t h p y r e
  obtain ⟨v,i,j⟩ := b y r
  exact h p v i (e.trans j)

theorem noTouch (c : Same G (point 0) x) (m : Nat) :
    Almost (fun t => Member (point 0) t → ¬ Sync.Touch m x t) := by
  refine (distant c m).imp ?_
  rintro t h p ⟨y,r,e⟩
  exact h p.2 y r e.2

/-- Fix the trajectory and the radius before choosing the finite exceptions. -/
theorem exampleClass :
    Closed (point 0) ∧ star (point 0) = point 0 ∧ Recurrent G (point 0) ∧ Drifts (point 0) ∧
    Infinite (point 0) ∧ ReturnHead.Many (point 0) ∧ EscapeAt (point 0) ∧
    ∀ x, Same G (point 0) x → ∀ m,
      ¬ (∀ l : List Tm, ∃ t, Member (point 0) t ∧ Sync.Touch m x t ∧ t ∉ l) := by
  refine ⟨⟨closedLayers (closedC _) _,closedLayers (closedB _) _⟩,fixed 0,
    (member 0).2.recurs,drifts,infinite,many,escape,fun x c m h => ?_⟩
  obtain ⟨l,b⟩ := noTouch c m
  obtain ⟨t,p,e,o⟩ := h l
  exact b t o p e

end FrontierResearch.Delay
