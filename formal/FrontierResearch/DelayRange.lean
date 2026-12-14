import FrontierResearch.DelayOrbits

/-! A finite list meets the development orbit of every position on the designated weak head path. For another convertible starting term the parallel radius may increase. -/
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

inductive On : Tm → Prop where
  | start : On (point 0)
  | second : On (P 0 0)
  | first (i j : Nat) : On (B i ⬝ B j)
  | middle (i j : Nat) : On (C i ⬝ B j)
  | last (i j : Nat) : On (E (B i) ⬝ B j)

theorem On.step (h : On x) (e : Head x y) : On y := by
  cases h with
  | start =>
    cases e.unique (swap (closedC 0) (E (B 0)))
    exact .second
  | second =>
    cases e.unique (swap (closedB 0) (C 0))
    exact .middle _ _
  | first i j =>
    cases e.unique (.left (headB i))
    exact .middle _ _
  | middle i j =>
    cases e.unique (.left (headC i))
    exact .last _ _
  | last i j =>
    cases e.unique (swap (closedB i) (B j))
    exact .first _ _

theorem On.enters (h : On x) : Enters x := by
  cases h with
  | start => exact ⟨0,.head _⟩
  | second => exact admitsP 0 0
  | first i j =>
    apply before
    change Enters (star (B i) ⬝ star (B j))
    rw [starAny,starAny]
    apply before
    rw [stepC]
    exact admitsQ _ _
  | middle i j =>
    apply before
    change Enters (star (C i) ⬝ star (B j))
    rw [starC,starAny]
    exact admitsP _ _
  | last i j =>
    apply before
    rw [cross,starAny]
    apply before
    rw [stepC]
    exact admitsQ _ _

theorem meetList (h : Path Head (point 0) x) : Enters x :=
  (h.snocInd (motive := On) On.start fun _ _ _ a e => a.step e).enters

theorem project (r : Span n x y) (h : Path Head x u) :
    ∃ v, Path Head y v ∧ Span n u v := by
  induction r generalizing u with
  | nil => exact ⟨_,h,.nil _⟩
  | cons e _ ih =>
    obtain ⟨w,q,d⟩ := projectHead h e
    obtain ⟨_,i,j⟩ := ih q
    exact ⟨_,i,.cons d j⟩

theorem range (c : Same G (point 0) x) :
    ∃ n, ∀ y, Path Head x y → ∃ v ∈ centers, Sync.Near n y v := by
  obtain ⟨n,h⟩ := span (reaches G (member 0).2.recurs (sym G c))
  refine ⟨n,fun y r => ?_⟩
  obtain ⟨z,i,j⟩ := project h r
  obtain ⟨k,m⟩ := meetList i
  exact ⟨_,m,k,0,Sync.shift j k⟩

end FrontierResearch.Delay
