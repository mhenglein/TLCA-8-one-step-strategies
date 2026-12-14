import FrontierResearch.DelayDrift

/-! Detour from a fixed point. Grow both inner arguments before removing the exterior layers. Every sufficiently large member of the family can use this route. -/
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

theorem inside (q : G.Red x y) : G.Red (E x) (E y) :=
  toPath (.lam (.app (.refl _) (ofPath q)))

theorem under (q : G.Red x y) (n) : G.Red (layers n x) (layers n y) := by
  induction n with
  | zero => exact q
  | succ _ ih => exact inside ih

theorem grow (i n) : G.Red (B i) (layers n (B (i+n))) := by
  induction n generalizing i with
  | zero => exact .nil _
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm i n 1]
    exact (headRed (.cons (headB i) (.one (headC i)))).trans (inside (ih _))

theorem growC (i) : G.Red (C 0) (layers (i+1) (B (i+1))) := by
  have g := grow 1 i
  rw [Nat.add_comm 1] at g
  exact (headRed (.one (headC 0))).trans (inside g)

theorem layerBound (n x) : n ≤ size (layers n x) ∧ size x ≤ size (layers n x) := by
  rw [layersSize]
  omega

theorem peelHigh (p : Closed x) (b : k ≤ size x) (n) :
    High k (layers n x ⬝ layers n x) (x ⬝ x) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have g := Nat.le_trans b (layerBound n x).2
    refine .cons ⟨Ray.edge (swap (closedLayers p n) (E (layers n x))).step,?_⟩
      (.cons ⟨Ray.edge (swap (closedLayers p n) (layers n x)).step,?_⟩ ih)
    · change k ≤ size (E (layers n x) ⬝ E (layers n x))
      simp only [E,size]
      omega
    rw [size]
    omega

theorem joinLayers (i j x) : layers i (layers j x) = layers (j+i) x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [layers,ih]; rfl

theorem detour (g : k ≤ n) (h : k ≤ i+1) : High k (point n) (pair (i+1)) := by
  let v := layers (i+1) (B (i+1))
  have a := under (growC i) (n+1)
  have b : G.Red (layers (n+1) (B 0)) (layers (n+1) v) := by
    have r := grow 0 (i+1)
    rw [Nat.zero_add] at r
    exact under r _
  refine (byRight a (Nat.le_trans (Nat.le.step g) (layerBound _ _).1)).trans ?_
  refine (byLeft b (Nat.le_trans (Nat.le.step g) (layerBound _ _).1)).trans ?_
  unfold v
  rw [joinLayers]
  exact peelHigh (closedB _) (Nat.le_trans h (big _)) _

theorem escape : EscapeAt (point 0) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  obtain ⟨i,h,a⟩ := pairExit l n
  have r := High.avoid (detour (Nat.le_refl n) h) g
  exact ⟨_,(member n).1,(member n).2,fun j => Nat.not_lt_of_le (weight n) (g _ j),
    a.2.imp fun _ b e t => r.trans (b e t)⟩

end FrontierResearch.Delay
