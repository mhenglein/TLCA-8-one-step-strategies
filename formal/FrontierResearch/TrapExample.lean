import FrontierResearch.TrapCatch

/-! Ordinary contractions avoid arbitrary finite deletions in the trapped example. The converse to the necessary obstruction therefore fails. -/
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

theorem peel (c : Closed x) (d : Closed y) (h : k ≤ size (x ⬝ y)) (n) :
    High k (layers n x ⬝ layers n y) (x ⬝ y) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    obtain ⟨u,p,q⟩ := Delay.twice (closedLayers c n) (closedLayers d n)
    have e := p.unique (swap (closedLayers c n) _)
    refine .cons ⟨Ray.edge p.step,?_⟩ (.cons ⟨Ray.edge q.step,?_⟩ ih)
    · rw [size,Delay.layersSize,Delay.layersSize]
      rw [size] at h
      omega
    rw [e,size,Delay.layersSize,E,size,size,Delay.layersSize]
    rw [size] at h
    omega

theorem detour (p : Stack x) (q : Stack y) (h : n ≤ size (x ⬝ y)) :
    High n (point n) (x ⬝ y) := by
  have a := Delay.under ((headRed (.one headC)).trans (Delay.inside (grow p))) (n+1)
  have b := Delay.under (grow (Stack.more q)) (n+1)
  rw [Delay.nextLayer] at a b
  refine (byRight a ?_).trans ((byLeft b ?_).trans (peel p.closed q.closed h _))
  · exact Nat.le_trans (Nat.le_succ _) (layerBound _ _).1
  exact Nat.le_trans (Nat.le.step (Nat.le_succ _)) (layerBound _ _).1

theorem escape : EscapeAt (point 0) := by
  intro l
  obtain ⟨n,t⟩ := limit l
  refine ⟨_,(member n).1,(member n).2,?_,terms 0 n,fun v w c e => ?_⟩
  · intro i
    have h := t _ i
    rw [point,size,Delay.layersSize] at h
    omega
  obtain ⟨x,y,rfl,p,q⟩ := shape (reaches G e.recurs c)
  exact (detour p q (Nat.le_of_not_gt (fun j =>
    w (bounded ⟨p.closed,q.closed⟩ (Nat.le_of_lt j))))).avoid t

theorem exampleClass :
    Closed (point 0) ∧ Marker.Rooted (point 0) ∧ star (point 0) = point 0 ∧
    Infinite (point 0) ∧ Traps (point 0) [B ⬝ B] ∧ EscapeAt (point 0) :=
  ⟨⟨closedE closedC,closedE closedB⟩,⟨_,_,rfl⟩,fixed _,infinite,singleTrap,escape⟩

end FrontierResearch.Trap
