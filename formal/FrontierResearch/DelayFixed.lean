import FrontierResearch.DelayCore

/-! Each pair of exterior layers contributes two head steps. Complete development replenishes both layers in one round. -/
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

def point (n) := layers (n+1) (C 0) ⬝ layers (n+1) (B 0)

theorem starE (x) : star (E x) = E (star x) := rfl

theorem starLayers (n x) : star (layers n x) = layers n (star x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers,starE,ih,layers]

theorem develop (p : Closed (star x)) (y) : star (E x ⬝ y) = star y ⬝ star x := by
  change star y ⬝ subst (betaSub (star y)) (star x) = _
  rw [constSub p]

theorem nextLayer (n x) : layers n (E x) = layers (n+1) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [layers,ih]; rfl

theorem fixed (n) : star (point n) = point n := by
  have g : star (layers n (C 0)) = layers (n+1) (B 0) := by
    rw [starLayers,starC,nextLayer]
  change star (E (layers n (C 0)) ⬝ layers (n+1) (B 0)) = _
  rw [develop (by rw [g]; exact closedLayers (closedB _) _),g,starLayers]
  rfl

theorem twice (p : Closed x) (h : Closed y) :
    ∃ u, Head (E x ⬝ E y) u ∧ Head u (x ⬝ y) :=
  ⟨_,swap p _,swap h _⟩

theorem drop (p : Closed x) (h : Closed y) (n) :
    Path Head (layers n x ⬝ layers n y) (x ⬝ y) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    obtain ⟨_,a,b⟩ := twice (closedLayers p n) (closedLayers h n)
    exact .cons a (.cons b ih)

theorem earlier (n) : Path Head (point n) (point 0) := by
  unfold point
  rw [← nextLayer,← nextLayer]
  exact drop (closedE (closedC _)) (closedE (closedB _)) _

theorem layersSize (n x) : size (layers n x) = size x + 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [layers,E,size,ih]; omega

theorem weight (n) : n ≤ size (point n) := by
  rw [point,size,layersSize]
  omega

theorem many : ReturnHead.Many (point 0) := by
  intro l
  obtain ⟨n,h⟩ := limit l
  exact ⟨_,⟨0,fixed n⟩,earlier n,fun i => Nat.not_lt_of_le (weight n) (h _ i)⟩

theorem member (n) : Member (point 0) (point n) :=
  ⟨sym G (down G (headRed (earlier n))),0,fixed n⟩

theorem infinite : Infinite (point 0) := by
  intro l
  obtain ⟨n,h⟩ := limit l
  exact ⟨_,(member n).1,(member n).2,fun i => Nat.not_lt_of_le (weight n) (h _ i)⟩

end FrontierResearch.Delay
