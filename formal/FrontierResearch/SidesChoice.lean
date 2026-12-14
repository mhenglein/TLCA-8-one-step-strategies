import FrontierResearch.SidesProject

/-! An active origin has one choice of side that works for all
applications with matching components. No periodicity is required of
the source or either component. -/
namespace FrontierResearch.Sides
open Beta Tm Cofinal Strategy Protect Block Ends Count Diagonal
open Tail (G)
open Ray (stage develops targets)
open Ends.Root (Member left right Box)
open Context (Span ClearCycle spread)
open Origins (Active Round)
local infixl:70 " ⬝ " => Tm.app
variable {x y z u v w a b t f g r s : Tm} {n m i j : Nat} {l : List Tm}

def Works (l : List Tm) (f a : Tm) (side : Tm → Tm) :=
  ∀ u v, Same G u f → Same G v a →
    side (u ⬝ v) ∉ l.map side → Avoid l (u ⬝ v) (f ⬝ a)

theorem changeLeft (q : a ∉ l.map right) (p : G.Red f g) : Avoid l (f ⬝ a) (g ⬝ a) :=
  Root.lift (app · a) Step.appLeft (fun _ _ => Root.awayR q _)
    (show Avoid [] f g from p.map fun _ _ e => ⟨e,List.not_mem_nil⟩)

theorem changeRight (q : f ∉ l.map left) (p : G.Red a b) : Avoid l (f ⬝ a) (f ⬝ b) :=
  Root.lift (app f) Step.appRight (fun _ _ => Root.awayL q _)
    (show Avoid [] a b from p.map fun _ _ e => ⟨e,List.not_mem_nil⟩)

/-- Develop both children of a served term n times. One of the children
then lies outside its respective projection. Both return paths are safe. -/
def Available (l : List Tm) (f a : Tm) (n : Nat) (side : Tm → Tm) :=
  ∃ g b, G.Red f g ∧ G.Red a b ∧
    let y := stage g n ⬝ stage b n
    side y ∉ l.map side ∧ Avoid l (f ⬝ a) y ∧ Avoid l y (f ⬝ a)

theorem every (h : Active x l (f ⬝ a)) (n : Nat) :
    Available l f a n left ∨ Available l f a n right := by
  obtain ⟨m,z⟩ := Context.clearMost (excluded l n)
  obtain ⟨t,y,o,tg⟩ := h m
  obtain ⟨g,b,rfl,hf,ha⟩ := Context.parts (tg.2.2.1.map fun _ _ k => k.1)
  obtain ⟨start,back,free⟩ := finish y.2 (z _ o y.2) (together g b n)
  have s := tg.toTarget.trans start
  have r := back.trans tg.toOrigin
  exact free.imp (fun i => ⟨g,b,hf,ha,i,s,r⟩) (fun j => ⟨g,b,hf,ha,j,s,r⟩)

def Often (l : List Tm) (f a : Tm) (side : Tm → Tm) :=
  ∀ k, ∃ n ≥ k, Available l f a n side

theorem frequent (h : Active x l (f ⬝ a)) : Often l f a left ∨ Often l f a right := by
  by_cases d : ∃ k, ∀ n ≥ k, ¬ Available l f a n left
  · obtain ⟨k,u⟩ := d
    exact .inr fun i => ⟨k+i,Nat.le_add_left _ _,
      (every h _).resolve_left (u _ (Nat.le_add_right _ _))⟩
  exact .inl fun k => Classical.byContradiction fun w =>
    d ⟨k,fun n e b => w ⟨n,e,b⟩⟩

theorem fromLeft (p : Often l f a right) : Works l f a left := by
  intro u v e d i
  obtain ⟨j,r⟩ := catchUp e
  obtain ⟨k,s⟩ := catchUp d
  obtain ⟨n,h,g,b,m,t,q,_,back⟩ := p (j+k)
  exact ((changeRight i (s n (by omega) _ t)).trans
    (changeLeft q (r n (by omega) _ m))).trans back

theorem fromRight (p : Often l f a left) : Works l f a right := by
  intro u v e d i
  obtain ⟨j,r⟩ := catchUp e
  obtain ⟨k,s⟩ := catchUp d
  obtain ⟨n,h,g,b,m,t,q,_,back⟩ := p (j+k)
  exact ((changeLeft i (r n (by omega) _ m)).trans
    (changeRight q (s n (by omega) _ t))).trans back

theorem oneSide (h : Active x l (f ⬝ a)) : Works l f a left ∨ Works l f a right :=
  (frequent h).symm.imp fromLeft fromRight

end FrontierResearch.Sides
