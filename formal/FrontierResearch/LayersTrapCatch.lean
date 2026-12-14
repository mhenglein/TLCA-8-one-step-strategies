import FrontierResearch.LayersTrapEscape

/-! The invariant excludes U applied to a D term before the first hit.
It includes transient terms and allows a hit at the endpoint. -/
namespace FrontierResearch.LayersTrap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Delay (E layers closedE closedLayers layerBound swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n : Nat}

def cut := [U ⬝ B, U ⬝ U]

inductive Safe : Tm → Prop where
  | pair {x y : Tm} : Stack x → Stack y → Safe (x ⬝ y)
  | left {x y : Tm} : Stack y → Safe (D x ⬝ y)
  | right {x y : Tm} : Stack x → Safe (E x ⬝ D y)

theorem Safe.step (p : Safe x) (o : x ∉ cut) (e : Step x y) : Safe y := by
  cases p with
  | pair a b =>
    cases e with
    | appLeft r => exact .pair (a.step r) b
    | appRight r => exact .pair a (b.step r)
    | root =>
      cases a with
      | turn =>
        cases b with
        | base => exact (o (.head _)).elim
        | turn => exact (o (.tail _ (.head _))).elim
        | more c => exact .right c
      | more c =>
        rw [Head.unique (.root _ _) (swap c.closed _)]
        exact .pair b c
  | left a =>
    cases e with
    | appLeft r =>
      rcases stepD r with rfl | ⟨_,rfl⟩
      · exact .pair .base a
      exact .left a
    | appRight r => exact .left (a.step r)
  | right a =>
    cases e with
    | appLeft r =>
      obtain ⟨_,k,rfl⟩ := Delay.takeE r
      exact .right (a.step k)
    | appRight r =>
      rcases stepD r with rfl | ⟨_,rfl⟩
      · exact .pair (.more a) .base
      exact .right a
    | root =>
      rw [Head.unique (.root _ _) (swap a.closed _)]
      exact .left a

def Hit (x : Tm) := ∃ t ∈ cut, Path Head x t

theorem Hit.before (a : Head x y) (b : Hit y) : Hit x := by
  obtain ⟨t,m,h⟩ := b
  exact ⟨t,m,.cons a h⟩

theorem catchU (p : Stack x) : Hit (U ⬝ x) := by
  induction p with
  | base => exact ⟨_,.head _,.nil _⟩
  | turn => exact ⟨_,.tail _ (.head _),.nil _⟩
  | more a ih =>
    exact Hit.before (headU _) (Hit.before (swap a.closed _)
      (Hit.before (.left (headD _)) (Hit.before (.left headB) ih)))

theorem catchPair (p : Stack x) (q : Stack y) : Hit (x ⬝ y) := by
  induction p generalizing y with
  | base => exact Hit.before (.left headB) (catchU q)
  | turn => exact catchU q
  | more a ih =>
    refine Hit.before (swap a.closed _) ?_
    cases q with
    | base => exact Hit.before (.left headB) (catchU a)
    | turn => exact catchU a
    | more b => exact Hit.before (swap b.closed _) (ih b)

theorem Safe.hit (p : Safe x) : Hit x := by
  cases p with
  | pair a b => exact catchPair a b
  | left b => exact Hit.before (.left (headD _)) (catchPair .base b)
  | right a =>
    exact Hit.before (swap a.closed _) (Hit.before (.left (headD _)) (catchPair .base a))

theorem traps : Traps (point 0) cut := by
  intro s a u r
  obtain ⟨x,y,rfl,p,q⟩ := stackPair a
  exact (r.snocInd (motive := Safe) (.pair p q) fun _ _ _ b e =>
    b.step e.2 (Ray.single e.1)).hit

end FrontierResearch.LayersTrap
