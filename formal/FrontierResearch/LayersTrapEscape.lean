import FrontierResearch.LayersTrapStack
import FrontierResearch.SphereCheck

/-! The class is infinite. Complete development exchanges the two
stack indices up to a shift. Grow both stacks before peeling them. -/
namespace FrontierResearch.LayersTrap
open Beta Tm Cofinal Strategy Protect Block Ends Count Context
open Diagonal (size ClosedAt Closed)
open Tail (G)
open Ray (stage develops)
open Delay (E layers closedE closedLayers layerBound swap)
open Root (Member)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v t s : Tm} {i j n : Nat}

theorem fixed (n) : star (point n) = point n := by
  have g : star (layers n U) = layers (n+1) B := by
    rw [Delay.starLayers,show star U = E B from rfl,Delay.nextLayer]
  change star (E (layers n U) ⬝ layers (n+1) B) = _
  rw [Delay.develop (by rw [g]; exact closedLayers closedB _),g,Delay.starLayers]
  rfl

theorem member (n) : Member (point 0) (point n) := by
  have p : Path Head (point n) (point 0) := by
    unfold point
    rw [← Delay.nextLayer,← Delay.nextLayer]
    exact Delay.drop (closedE closedU) (closedE closedB) _
  exact ⟨sym G (down G (headRed p)),0,fixed n⟩

theorem infinite : Infinite (point 0) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  refine ⟨_,(member n).1,(member n).2,fun i => ?_⟩
  have a := g _ i
  rw [point,size,Delay.layersSize] at a
  omega

theorem grow (p : Stack x) : G.Red B x := by
  induction p with
  | base => exact .nil _
  | turn => exact headRed (.one headB)
  | more _ ih =>
    exact .cons (Ray.edge headB.step) (.cons (Ray.edge body) (Delay.inside ih))

theorem detour (p : Stack x) (q : Stack y) (h : n ≤ size (x ⬝ y)) :
    High n (point n) (x ⬝ y) := by
  have a := Delay.under (Path.cons (Ray.edge body) (Delay.inside (grow p))) (n+1)
  have b := Delay.under (grow (Stack.more q)) (n+1)
  rw [Delay.nextLayer] at a b
  refine (byRight a ?_).trans ((byLeft b ?_).trans (Trap.peel p.closed q.closed h _))
  · exact Nat.le_trans (Nat.le_succ _) (layerBound _ _).1
  exact Nat.le_trans (Nat.le.step (Nat.le_succ _)) (layerBound _ _).1

theorem both (p : Stack x) (q : Stack y) : Member (point 0) (star x ⬝ y) := by
  refine ⟨down G ((detour p.next q (Nat.zero_le _)).map fun _ _ e => e.1),1,?_⟩
  change star (star (star x ⬝ y)) = _
  rw [flip p, flip q]

theorem exactClass : Member (point 0) t ↔ ∃ x y, t = star x ⬝ y ∧ Stack x ∧ Stack y := by
  constructor
  · intro m
    obtain ⟨k,p⟩ := m.2
    obtain ⟨x,y,e,a,b⟩ := stackPair (Seal.phaseMember m k)
    have h : star (stage t k) = t := p
    rw [e] at h
    rw [← h]
    cases a with
    | base => exact ⟨B,_,rfl,.base,b.next⟩
    | turn => exact ⟨_,B,rfl,b,.base⟩
    | more c => exact ⟨_,_,Delay.develop c.next.closed _,b,c.next⟩
  rintro ⟨x,y,rfl,p,q⟩
  exact both p q

theorem escape : EscapeAt (point 0) := by
  intro l
  obtain ⟨n,t⟩ := limit l
  refine ⟨_,(member n).1,(member n).2,?_,terms 0 n,fun v w c e => ?_⟩
  · intro i
    have h := t _ i
    rw [point,size,Delay.layersSize] at h
    omega
  obtain ⟨x,y,rfl,p,q⟩ := stackPair ⟨c,e⟩
  exact (detour p q (Nat.le_of_not_gt (fun j =>
    w (bounded ⟨p.closed,q.closed⟩ (Nat.le_of_lt j))))).avoid t

/-- Every centre, every supplied return k+1, and every inner radius. -/
theorem accepts (a : Same G (point 0) x) (p : Period x i) (n : Nat) :
    ∃ b, ∀ h, b ≤ h → Sphere.check x i n h = true := by
  apply Sphere.full p
  apply Sphere.forward p _ n
  intro _ l
  obtain ⟨s,c,d,e,f,g⟩ := escape l
  exact ⟨s,tr G (sym G a) c,d,e,f,fun t o r => g t o (tr G a r)⟩

end FrontierResearch.LayersTrap
