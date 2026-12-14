import FrontierResearch.DelayForm

/-! All fixed points of this conversion class pass through a single position. The classification concerns period one only. -/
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

def alternate (n) := layers (n+1) (B 0) ⬝ layers n (C 0)

theorem next (n) : Head (point n) (alternate n) :=
  swap (closedLayers (closedC _) n) _

theorem nextBack (n) : Head (alternate (n+1)) (point n) :=
  swap (closedLayers (closedB _) (n+1)) _

theorem fixedAlt (n) : star (alternate n) = alternate n := by
  have b : star (layers n (B 0)) = layers n (C 0) := by
    rw [starLayers]
    rfl
  change star (E (layers n (B 0)) ⬝ layers n (C 0)) = _
  rw [develop (by rw [b]; exact closedLayers (closedC _) _),b,starLayers,starC,nextLayer]
  rfl

theorem classify (t) : Same G (point 0) t ∧ star t = t ↔
    ∃ n, t = point n ∨ t = alternate n := by
  constructor
  · rintro ⟨h,m⟩
    have d : Periodic t := ⟨0,m⟩
    obtain ⟨x,y,rfl,p,_⟩ := shape (reaches G d.recurs h)
    obtain ⟨u,q,rfl,rfl,e⟩ := components p m
    obtain ⟨n,rfl|rfl⟩ := normalShape q e
    · rw [starLayers]
      exact ⟨n,.inr rfl⟩
    rw [starLayers,starC,nextLayer]
    exact ⟨n,.inl rfl⟩
  rintro ⟨n,rfl|rfl⟩
  · exact ⟨(member n).1,fixed n⟩
  exact ⟨tr G (member n).1 (down G (headRed (.one (next n)))),fixedAlt n⟩

theorem common (h : Same G (point 0) t) (f : star t = t) : Path Head t (C 0 ⬝ B 0) := by
  have g := drop (closedC 0) (closedB 0) 1
  obtain ⟨n,rfl|rfl⟩ := (classify t).mp ⟨h,f⟩
  · exact (earlier n).trans g
  cases n with
  | zero => exact .one (swap (closedB _) _)
  | succ n => exact .cons (nextBack n) ((earlier n).trans g)

end FrontierResearch.Delay
