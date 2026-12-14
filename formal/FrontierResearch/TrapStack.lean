import FrontierResearch.TrapCriterion
import FrontierResearch.DelayShape

/-! An example with a singleton trap. Removing the identity chain makes all recurrent weak head paths return to the same pair. -/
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

def R := lam (lam (E (var 1 ⬝ var 1 ⬝ var 1)))
def B := R ⬝ R ⬝ R
def C := lam (E (var 1 ⬝ var 1 ⬝ var 1)) ⬝ R
def point (n) := layers (n+1) C ⬝ layers (n+1) B

theorem headB : Head B C := .left (.root _ _)
theorem headC : Head C (E B) := .root _ _
theorem closedB : Closed B := by simp [Closed,ClosedAt,B,R,E]
theorem closedC : Closed C := by simp [Closed,ClosedAt,C,R,E]

theorem fixed (n) : star (point n) = point n := by
  have g : star (layers n C) = layers (n+1) B := by
    rw [Delay.starLayers,show star C = E B from rfl,Delay.nextLayer]
  change star (E (layers n C) ⬝ layers (n+1) B) = _
  rw [Delay.develop (by rw [g]; exact closedLayers closedB _),g,Delay.starLayers]
  rfl

theorem member (n) : Member (point 0) (point n) := by
  have p : Path Head (point n) (point 0) := by
    unfold point
    rw [← Delay.nextLayer,← Delay.nextLayer]
    exact Delay.drop (closedE closedC) (closedE closedB) _
  exact ⟨sym G (down G (headRed p)),0,fixed n⟩

theorem infinite : Infinite (point 0) := by
  intro l
  obtain ⟨n,g⟩ := limit l
  refine ⟨_,(member n).1,(member n).2,fun i => ?_⟩
  have a := g _ i
  rw [point,size,Delay.layersSize] at a
  omega

inductive Stack : Tm → Prop where
  | base : Stack B
  | middle : Stack C
  | more {v : Tm} : Stack v → Stack (E v)

theorem Stack.closed (h : Stack x) : Closed x := by
  induction h with
  | base => exact closedB
  | middle => exact closedC
  | more _ ih => exact closedE ih

theorem Stack.step (p : Stack x) (e : Step x y) : Stack y := by
  induction p generalizing y with
  | base =>
    have v := List.mem_singleton.mp (show y ∈ [C] from (mem_steps_iff_step _ _).mpr e)
    exact v.symm ▸ Stack.middle
  | middle =>
    have v := List.mem_singleton.mp (show y ∈ [E B] from (mem_steps_iff_step _ _).mpr e)
    exact v.symm ▸ Stack.more .base
  | more _ ih =>
    obtain ⟨_,g,rfl⟩ := Delay.takeE e
    exact .more (ih g)

theorem shape (r : G.Red (point 0) t) : ∃ x y, t = x ⬝ y ∧ Stack x ∧ Stack y := by
  apply r.snocInd (motive := fun t => ∃ x y, t = x ⬝ y ∧ Stack x ∧ Stack y)
    ⟨_,_,rfl,.more .middle,.more .base⟩
  rintro _ _ _ ⟨x,y,rfl,p,q⟩ e
  cases Ray.single e with
  | appLeft g => exact ⟨_,_,rfl,p.step g,q⟩
  | appRight g => exact ⟨_,_,rfl,p,q.step g⟩
  | root =>
    cases p with
    | more j =>
      rw [Head.unique (.root _ _) (swap j.closed _)]
      exact ⟨_,_,rfl,q,j⟩

end FrontierResearch.Trap
