import FrontierResearch.DelayAvoid

/-! Although the weak head trajectory grows without bound, its complete development orbits all hit one finite set. -/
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

def P (i j) := E (B i) ⬝ C j
def Q (i j) := E (B i) ⬝ E (B j)

theorem starAny (i) : star (B i) = C i.pred := by
  cases i with
  | zero => rfl
  | succ i => exact starB i

theorem cross (i y) : star (E (B i) ⬝ y) = star y ⬝ C i.pred := by
  rw [develop (by rw [starAny]; exact closedC _),starAny]

theorem stepP (i j) : star (P i j) = P j i.pred := by
  rw [P,cross,starC]; rfl

theorem twoP (i j) : star (star (P i j)) = P i.pred j.pred := by
  rw [stepP,stepP]

theorem stepC (i j) : star (C i ⬝ C j) = Q i j := by
  change star (C i) ⬝ star (C j) = _
  rw [starC,starC]; rfl

theorem twoQ (i j) : star (star (Q i j)) = Q i.pred j.pred := by
  rw [Q,cross,starE,starAny]
  change star (E (C j.pred) ⬝ C i.pred) = _
  rw [develop (by rw [starC]; exact closedE (closedB _)),starC,starC]; rfl

def centers := [point 0,P 0 0,Q 0 0]
def Enters (x : Tm) := ∃ n, stage x n ∈ centers

theorem before (h : Enters (star x)) : Enters x := by
  obtain ⟨n,g⟩ := h
  exact ⟨1+n,by rw [Ray.add]; exact g⟩

theorem shrinkBoth (F : Nat → Nat → Tm) (c : F 0 0 ∈ centers)
    (s : ∀ i j, star (star (F i j)) = F i.pred j.pred) (i j) : Enters (F i j) := by
  suffices ∀ n i j, i+j ≤ n → Enters (F i j) from this _ i j (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i j h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨0,c⟩
  | succ n ih =>
    intro i j h
    apply before
    apply before
    rw [s]
    exact ih _ _ (by simp only [Nat.pred_eq_sub_one]; omega)

theorem admitsP (i j) : Enters (P i j) :=
  shrinkBoth P (.tail _ (.head _)) twoP i j

theorem admitsQ (i j) : Enters (Q i j) :=
  shrinkBoth Q (.tail _ (.tail _ (.head _))) twoQ i j

end FrontierResearch.Delay
